import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1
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
private def s36869 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3342667) (lf 7231817308207136849932) (lf 90117)) (node (lf 8117288054694580748428) (lf 7084324429206577840156) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 34638576050203) (lf 9150548930943806783542) (lf 34638576050203) (lf 34638576050203)) (node (lf 1843421) (lf 134702523645972) (lf 1843421) (lf 1843421))) (node (node (lf 1122437) (lf 981870489734168604) (lf 891813891221798932) (lf 1122437)) (node (lf 10773348927599370608644) (lf 9150539909450900865052) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 55531042086981) (lf 8265060184905422045248) (lf 55531042086981) (lf 55531042086981)) (node (lf 876645) (lf 1130500274499485732) (lf 876645) (lf 876645))) (node (node (lf 9731940489) (lf 981884783653765174) (lf 7305766425083811184672) (lf 9731940489)) (node (lf 26941055131685) (lf 9150485875051465343020) (lf 26941055131685) (lf 26941055131685)) (node (lf 99739700883462732043010058) (lf 8265123241897275113548) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 17249018041) (lf 1103512763743715396) (lf 17249018041) (lf 17249018041))) (node (node (lf 7896026205551422750854) (lf 963886877550231636) (lf 891817186803892286) (lf 7896026205551422750854)) (node (lf 3557187603) (lf 8486403092794760036404) (lf 3557187603) (lf 3557187603)) (node (lf 186922681647124) (lf 15301689444) (lf 186922681647124) (lf 186922681647124)) (node (lf 3375389) (lf 6493992579054663139336) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1597573) (lf 3440993) (lf 7305658327697637818380) (lf 1597573)) (node (lf 10805829787) (lf 7084369465202851627036) (lf 10805829787) (lf 10805829787)) (node (lf 11732417495893667069982) (lf 1008911876090232890) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1035953273856082082) (lf 1130496975025029142) (lf 1035953273856082082) (lf 1035953273856082082))) (node (node (lf 81000833945388945089052676) (lf 864785695783780396) (lf 720658410730946582) (lf 81000833945388945089052676)) (node (lf 8412526040113556504708) (lf 126454307012636) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8412634141899923931268) (lf 117660629778496) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 2105521) (lf 1130514568285077542) (lf 2105521) (lf 2105521))) (node (node (lf 10134659219) (lf 117656804573242) (lf 8781415882289246978086) (lf 10134659219)) (node (lf 103915460010125) (lf 9150539918246993887276) (lf 103915460010125) (lf 103915460010125)) (node (lf 5167947789) (lf 117661971955796) (lf 5167947789) (lf 5167947789)) (node (lf 2105537) (lf 6493884492663606050824) (lf 2105537) (lf 2105537))) (node (node (lf 12416458889) (lf 1117010363385823243) (lf 12416458889) (lf 12416458889)) (node (lf 103915996995733) (lf 8412679166894570913844) (lf 103915996995733) (lf 103915996995733)) (node (lf 1108003719927611542) (lf 1130494775062216712) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3260711) (lf 7305676339897124077576) (lf 3260711) (lf 3260711)))) (node (node (node (lf 4630585349) (lf 3473779) (lf 855760901994168332) (lf 4630585349)) (node (lf 10805829789) (lf 1035913683047759900) (lf 10805829789) (lf 10805829789)) (node (lf 106115691389105) (lf 1035944469373550650) (lf 106115691389105) (lf 106115691389105)) (node (lf 57731273482311) (lf 1130493676758532122) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 385041) (lf 11543830572) (lf 7231844337501482516506) (lf 385041)) (node (lf 11879637157) (lf 7379517379178834346028) (lf 11879637157) (lf 11879637157)) (node (lf 118211393151171) (lf 12885770304) (lf 118211393151171) (lf 118211393151171)) (node (lf 2023635) (lf 1130507971886301232) (lf 2023635) (lf 2023635))) (node (node (lf 10182981046450943836164) (lf 954868679756480523) (lf 8781559997477323096102) (lf 10182981046450943836164)) (node (lf 7449600047) (lf 1116987273641803820) (lf 7449600047) (lf 7449600047)) (node (lf 1695947) (lf 136353669906516) (lf 1695947) (lf 1695947)) (node (lf 3383707) (lf 5682272789415183171592) (lf 3383707) (lf 3383707))) (node (node (lf 120407194837147) (lf 14630871130) (lf 120407194837147) (lf 120407194837147)) (node (lf 135802505339063) (lf 864791188308705334) (lf 135802505339063) (lf 135802505339063)) (node (lf 2040009) (lf 1103463281961631756) (lf 2040009) (lf 2040009)) (node (lf 3522869) (lf 7305793433487435923464) (lf 3522869) (lf 3522869)))) (node (node (node (lf 7231862348606289805445) (lf 112159246352395) (lf 7305604288900155785236) (lf 7231862348606289805445)) (node (lf 3422871587) (lf 8486403079600620503068) (lf 3422871587) (lf 3422871587)) (node (lf 13356277955) (lf 15033172026) (lf 13356277955) (lf 13356277955)) (node (lf 1108012517094375590) (lf 1130500274231050272) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1433739) (lf 98965375500340) (lf 7305793443383040573466) (lf 1433739)) (node (lf 1400875) (lf 94565114003500) (lf 1400875) (lf 1400875)) (node (lf 1477237857281671176) (lf 9150611991234194735176) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 8121147447) (lf 16845832296) (lf 8121147447) (lf 8121147447))) (node (node (lf 117110136283269) (lf 963880280480464968) (lf 855780693203468336) (lf 117110136283269)) (node (lf 1369129474381430800) (lf 1008905279020417076) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 1728595) (lf 9150612001129799385178) (lf 1728595) (lf 1728595)) (node (lf 3293455) (lf 6493947543058389352456) (lf 3293455) (lf 3293455))) (node (node (lf 1279039888305586188) (lf 15301959780) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 12953526455) (lf 7822320307239519846454) (lf 12953526455) (lf 12953526455)) (node (lf 15101305045) (lf 1130507969470382092) (lf 15101305045) (lf 15101305045)) (node (lf 3522881) (lf 828743704692031500) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 286727) (lf 3473749) (lf 6272613637970259607564) (lf 286727)) (node (lf 8117414157133615890572) (lf 7895981168451274506268) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1414162721943142426) (lf 123157516910646) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 17248821409) (lf 1103490770289606676) (lf 17248821409) (lf 17248821409))) (node (node (lf 106507) (lf 1026906486276390940) (lf 882786897804951572) (lf 106507)) (node (lf 125905692565667) (lf 9150548916650155622428) (lf 125905692565667) (lf 125905692565667)) (node (lf 117111747289283) (lf 7896161332227578953792) (lf 117111747289283) (lf 117111747289283)) (node (lf 827437) (lf 1130511269615927332) (lf 827437) (lf 827437))) (node (node (lf 11879456905) (lf 100064887128118) (lf 891800694129475616) (lf 11879456905)) (node (lf 3020251173) (lf 8043699245025388494892) (lf 3020251173) (lf 3020251173)) (node (lf 113813212455107) (lf 8486511192379956658252) (lf 113813212455107) (lf 113813212455107)) (node (lf 2056413) (lf 138001997692998) (lf 2056413) (lf 2056413))) (node (node (lf 1237141) (lf 116557561544788) (lf 7453376426261984362564) (lf 1237141)) (node (lf 3959840787) (lf 7822338320538517733428) (lf 3959840787) (lf 3959840787)) (node (lf 14295916693) (lf 16643981418) (lf 14295916693) (lf 14295916693)) (node (lf 3522845) (lf 738665112659066888) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1597575) (lf 3359079) (lf 7305676342096147333132) (lf 1597575)) (node (lf 12819095707) (lf 8264961085922410414108) (lf 12819095707) (lf 12819095707)) (node (lf 105565935550638) (lf 954873077803057210) (lf 105565935550638) (lf 105565935550638)) (node (lf 6778806309) (lf 138001058545686) (lf 6778806309) (lf 6778806309))) (node (node (lf 112710479126669) (lf 954857688331354156) (lf 828759098526138390) (lf 112710479126669)) (node (lf 10847144907794593103878) (lf 6715425585324827770924) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1630279) (lf 9150566950839874437184) (lf 1630279) (lf 1630279)) (node (lf 974899) (lf 1103478677137915946) (lf 974899) (lf 974899))) (node (node (lf 10403111059) (lf 125353654517818) (lf 891813892429758502) (lf 10403111059)) (node (lf 846771849111306380) (lf 117659287601196) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 112713566560397) (lf 1008922871877861460) (lf 112713566560397) (lf 112713566560397)) (node (lf 3195139) (lf 7453115184498247565320) (lf 3195139) (lf 3195139))) (node (node (lf 828750302433935496) (lf 14362435670) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 9002839869819446395028) (lf 8412697181293080428596) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 15101255881) (lf 1130500272620437512) (lf 15101255881) (lf 15101255881)) (node (lf 3195179) (lf 7305703361494888349704) (lf 3195179) (lf 3195179)))) (node (node (node (lf 2483200005) (lf 3375481) (lf 891789699013197836) (lf 2483200005)) (node (lf 10805813393) (lf 7527136358968959959068) (lf 10805813393) (lf 10805813393)) (node (lf 141300197744801) (lf 1008923970718318650) (lf 141300197744801) (lf 141300197744801)) (node (lf 61029808136231) (lf 138001058578458) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 647179) (lf 98959939239947) (lf 7305649328194964455450) (lf 647179)) (node (lf 11879637129) (lf 8264961094718503436332) (lf 11879637129) (lf 11879637129)) (node (lf 8486466154191170060422) (lf 112163608428616) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 2056371) (lf 1130514568956166192) (lf 2056371) (lf 2056371))) (node (node (lf 14295408787) (lf 1035933476740448320) (lf 891813892698193962) (lf 14295408787)) (node (lf 16040468655) (lf 7084369478396991160372) (lf 16040468655) (lf 16040468655)) (node (lf 16040714443) (lf 8412724221582542372950) (lf 16040714443) (lf 16040714443)) (node (lf 3260681) (lf 6272568599774962565128) (lf 3260681) (lf 3260681))) (node (node (lf 8043492070650799079562) (lf 1117015860944044043) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 105015642742935) (lf 1008906378532044854) (lf 105015642742935) (lf 105015642742935)) (node (lf 1558295504352788506) (lf 1130488178260787212) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3522871) (lf 7453376393276635529224) (lf 3522871) (lf 3522871)))) (node (node (node (lf 319495) (lf 774704907143184412) (lf 7010483405318030360596) (lf 319495)) (node (lf 11476983971) (lf 7896125283639350624284) (lf 11476983971) (lf 11476983971)) (node (lf 13624729795) (lf 15301640250) (lf 13624729795) (lf 13624729795)) (node (lf 57731273498697) (lf 1103489671583268896) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1695879) (lf 12080021511) (lf 738678306798600224) (lf 1695879)) (node (lf 32438747488291) (lf 7822284272944942678060) (lf 32438747488291) (lf 32438747488291)) (node (lf 13490512009) (lf 1117002666804592712) (lf 13490512009) (lf 13490512009)) (node (lf 16712130791) (lf 1103490773108179006) (lf 16712130791) (lf 16712130791))) (node (node (lf 10256777031044682629126) (lf 109960491778120) (lf 891817192172601406) (lf 10256777031044682629126)) (node (lf 12953460909) (lf 7527136372163099492404) (lf 12953460909) (lf 12953460909)) (node (lf 5839151171) (lf 1117012562409242714) (lf 5839151171) (lf 5839151171)) (node (lf 3227925) (lf 7305604282303086018568) (lf 3227925) (lf 3227925))) (node (node (lf 86322065875085) (lf 15436144742) (lf 86322065875085) (lf 86322065875085)) (node (lf 16711622839) (lf 109963377180726) (lf 16711622839) (lf 16711622839)) (node (lf 14832803997) (lf 1130512367516958732) (lf 14832803997) (lf 14832803997)) (node (lf 3211591) (lf 7453151215494289850380) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 286739) (lf 3359067) (lf 7231844329804901122060) (lf 286739)) (node (lf 4228128799) (lf 774704904928591900) (lf 4228128799) (lf 4228128799)) (node (lf 12685058221) (lf 1035927976967716918) (lf 12685058221) (lf 12685058221)) (node (lf 7181492323) (lf 1130534358286712852) (lf 7181492323) (lf 7181492323))) (node (node (lf 1155211) (lf 1116978477548142603) (lf 909808495569223700) (lf 1155211)) (node (lf 15369347237) (lf 119857237147676) (lf 15369347237) (lf 15369347237)) (node (lf 125908377215173) (lf 8486457142587358347328) (lf 125908377215173) (lf 125908377215173)) (node (lf 13503516619794991923246) (lf 1130496976098770982) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1450129) (lf 12214255627) (lf 828755800930730020) (lf 1450129)) (node (lf 97318390292645) (lf 918828889097732140) (lf 97318390292645) (lf 97318390292645)) (node (lf 927853687049044106) (lf 1026932872340865100) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2105533) (lf 138004682096744) (lf 2105533) (lf 2105533))) (node (node (lf 12416376969) (lf 14227767307) (lf 1071965570348154950) (lf 12416376969)) (node (lf 12282388643) (lf 918833287144243252) (lf 12282388643) (lf 12282388643)) (node (lf 9003002017000365523092) (lf 1103464381204840456) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3277089) (lf 7010510420318724866056) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1335443) (lf 3244399) (lf 7010555458514021908492) (lf 1335443)) (node (lf 35736342732817) (lf 9150404801462079504412) (lf 35736342732817) (lf 35736342732817)) (node (lf 105015575691422) (lf 981896874993221690) (lf 105015575691422) (lf 105015575691422)) (node (lf 6778560549) (lf 1130511268676403222) (lf 6778560549) (lf 6778560549))) (node (node (lf 112711552835717) (lf 1026915282369413164) (lf 7305793441184017317910) (lf 112711552835717)) (node (lf 12282290339) (lf 8264952087519248678956) (lf 12282290339) (lf 12282290339)) (node (lf 56630151028807) (lf 1008911876761583680) (lf 56630151028807) (lf 56630151028807)) (node (lf 1666396739890462770) (lf 1130507971483648042) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1220629) (lf 136347495383051) (lf 7231979452087373643814) (lf 1220629)) (node (lf 3288719399) (lf 8412724198492798189612) (lf 3288719399) (lf 3288719399)) (node (lf 990904631520952460) (lf 1026937270387376212) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 3260675) (lf 5682263782215928414216) (lf 3260675) (lf 3260675))) (node (node (lf 50031738724379) (lf 1035947770391609434) (lf 50031738724379) (lf 50031738724379)) (node (lf 30239992635415) (lf 8412724202890844700724) (lf 30239992635415) (lf 30239992635415)) (node (lf 2040023) (lf 1103489669972656136) (lf 2040023) (lf 2040023)) (node (lf 3211569) (lf 891813890416492552) (lf 3211569) (lf 3211569)))) (node (node (node (lf 11074084997) (lf 3473785) (lf 5682272796012252938260) (lf 11074084997)) (node (lf 123708011454621) (lf 8265006121918684200988) (lf 123708011454621) (lf 123708011454621)) (node (lf 9445602264933595545760) (lf 1035947767908483130) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 131407143526567) (lf 1103490770692259866) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 647215) (lf 918833289358835764) (lf 828755800259641370) (lf 647215)) (node (lf 12416491657) (lf 100067101294636) (lf 12416491657) (lf 12416491657)) (node (lf 57729259987013) (lf 9150539933640156676168) (lf 57729259987013) (lf 57729259987013)) (node (lf 9224480056518695862450) (lf 134702926594110) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 12147990677) (lf 1116998269764829248) (lf 7453340383171314171946) (lf 12147990677)) (node (lf 12819226791) (lf 8264961099116549947444) (lf 12819226791) (lf 12819226791)) (node (lf 1843407) (lf 125358687682646) (lf 1843407) (lf 1843407)) (node (lf 3195149) (lf 7231799291609604079624) (lf 3195149) (lf 3195149))) (node (node (lf 1286173) (lf 1035953267681312868) (lf 1286173) (lf 1286173)) (node (lf 9076653869361651925142) (lf 7379562420672666271798) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1126020867820241050) (lf 1130493675819008012) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 3506491) (lf 1071931485487693832) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1368199) (lf 85771235573788) (lf 828753600833699860) (lf 1368199)) (node (lf 15235113123) (lf 918820093004709916) (lf 15235113123) (lf 15235113123)) (node (lf 15235375299) (lf 7527172407557188288576) (lf 15235375299) (lf 15235375299)) (node (lf 1621361843598311496) (lf 1130514567882424352) (lf 1621361843598311496) (lf 1621361843598311496))) (node (node (lf 7600842271574581133446) (lf 864791193073483830) (lf 828755800662294560) (lf 7600842271574581133446)) (node (lf 90068884532267570048622602) (lf 8486367059599694495788) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 13490495625) (lf 8412670172889455689804) (lf 13490495625) (lf 13490495625)) (node (lf 16577781943) (lf 138001460822078) (lf 16577781943) (lf 16577781943))) (node (node (lf 10671546515) (lf 954875280248963148) (lf 107764488405060) (lf 10671546515)) (node (lf 12953460909) (lf 8265006135112823734324) (lf 12953460909) (lf 12953460909)) (node (lf 14698602707) (lf 1026943867457142880) (lf 14698602707) (lf 14698602707)) (node (lf 3277079) (lf 828750301493461000) (lf 3277079) (lf 3277079))) (node (node (lf 88521223348365) (lf 136348770959466) (lf 88521223348365) (lf 88521223348365)) (node (lf 1515701) (lf 8486421108292781178934) (lf 1515701) (lf 1515701)) (node (lf 6510305311) (lf 1130485979774369812) (lf 6510305311) (lf 6510305311)) (node (lf 3342663) (lf 828744804203675660) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1106053) (lf 3277151) (lf 828752500785184780) (lf 1106053)) (node (lf 253979) (lf 7527082315773431414812) (lf 253979) (lf 253979)) (node (lf 1564735) (lf 136351656640566) (lf 1564735) (lf 1564735)) (node (lf 15369789635) (lf 1130493676490096662) (lf 15369789635) (lf 15369789635))) (node (node (lf 1155085) (lf 10470121500) (lf 7010456384819777716246) (lf 1155085)) (node (lf 99517413499013) (lf 8486529180390187106332) (lf 99517413499013) (lf 99517413499013)) (node (lf 125907840311429) (lf 8043744292016778559552) (lf 125907840311429) (lf 125907840311429)) (node (lf 16040911023) (lf 1130507971215212582) (lf 16040911023) (lf 16040911023))) (node (node (lf 1812127763) (lf 109960223064122) (lf 101166076461092) (lf 1812127763)) (node (lf 95119232770189) (lf 8265096202707324796972) (lf 95119232770189) (lf 95119232770189)) (node (lf 1679437) (lf 126457528238156) (lf 1679437) (lf 1679437)) (node (lf 1153058959936684220) (lf 5903588682303826657288) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 12416458901) (lf 1026938372113596502) (lf 12416458901) (lf 12416458901)) (node (lf 169328347856932) (lf 8412670159695316156468) (lf 169328347856932) (lf 169328347856932)) (node (lf 5839052823) (lf 1130491476527284232) (lf 5839052823) (lf 5839052823)) (node (lf 3309861) (lf 747672311913824264) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1089541) (lf 3482023) (lf 909828289194442764) (lf 1089541)) (node (lf 10625612834976808796176) (lf 954848888547131420) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 175926223028256) (lf 112157300195386) (lf 175926223028256) (lf 175926223028256)) (node (lf 134155788370084) (lf 134700241584150) (lf 134155788370084) (lf 134155788370084))) (node (node (lf 7527046280383705464964) (lf 1116987274648551468) (lf 6125039693076896153626) (lf 7527046280383705464964)) (node (lf 15503646887) (lf 9150395803058917769260) (lf 15503646887) (lf 15503646887)) (node (lf 98531217821735768226848774) (lf 1026926275271098432) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 2007251) (lf 138000118644778) (lf 2007251) (lf 2007251))) (node (node (lf 46731190509573) (lf 1138746) (lf 7453376409769309945894) (lf 46731190509573)) (node (lf 4228243499) (lf 1026915280154820652) (lf 4228243499) (lf 4228243499)) (node (lf 7449731147) (lf 9150621005030519259220) (lf 7449731147) (lf 7449731147)) (node (lf 3350935) (lf 7231790284410349322248) (lf 3350935) (lf 3350935))) (node (node (lf 85232590831888008332066826) (lf 1117012562409111563) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105015777091763) (lf 1026919678201331764) (lf 105015777091763) (lf 105015777091763)) (node (lf 1745097) (lf 1130514566271811592) (lf 1745097) (lf 1745097)) (node (lf 3375413) (lf 7305766411889671651336) (lf 3375413) (lf 3375413)))) (node (node (node (lf 13221601413) (lf 3219847) (lf 6272586620770541846548) (lf 13221601413)) (node (lf 1335331) (lf 9150449837458353291292) (lf 1335331) (lf 1335331)) (node (lf 1597507) (lf 1026943867054456890) (lf 1597507) (lf 1597507)) (node (lf 135805189808295) (lf 1130534358689366042) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1302673) (lf 981883683873701940) (lf 909828290133966874) (lf 1302673)) (node (lf 96768164659336) (lf 954857684640153644) (lf 96768164659336) (lf 96768164659336)) (node (lf 1477237857281687620) (lf 9150566955237920948296) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 2007221) (lf 138001998348358) (lf 2007221) (lf 2007221))) (node (node (lf 14295670933) (lf 12885426187) (lf 909820590197129258) (lf 14295670933)) (node (lf 1450033) (lf 864790088797077556) (lf 1450033) (lf 1450033)) (node (lf 1843401) (lf 14362165334) (lf 1843401) (lf 1843401)) (node (lf 3162383) (lf 8781325793804024987656) (lf 3162383) (lf 3162383))) (node (node (lf 18143888187405) (lf 1117018059967332363) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115288719541) (lf 8486367065097252634678) (lf 106115288719541) (lf 106115288719541)) (node (lf 15101305051) (lf 1103478675124649996) (lf 15101305051) (lf 15101305051)) (node (lf 3350935) (lf 6051198665889813790732) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9740205138888510980100) (lf 954848891969896476) (lf 765693307493105684) (lf 9740205138888510980100)) (node (lf 55528894341157) (lf 8265096193911231774748) (lf 55528894341157) (lf 55528894341157)) (node (lf 46734412161093) (lf 8412616123096857378880) (lf 46734412161093) (lf 46734412161093)) (node (lf 7181459499) (lf 1130494776941264932) (lf 7181459499) (lf 7181459499))) (node (node (lf 3288473613) (lf 900819990360948790) (lf 855785095008075808) (lf 3288473613)) (node (lf 95669055742090) (lf 7822320301741961707564) (lf 95669055742090) (lf 95669055742090)) (node (lf 58829979623499) (lf 116561923440716) (lf 58829979623499) (lf 58829979623499)) (node (lf 206716307161192) (lf 1103492972534120516) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 14429708439) (lf 1117004865827602443) (lf 111063023288394) (lf 14429708439)) (node (lf 1466419) (lf 9150449850652492824628) (lf 1466419) (lf 1466419)) (node (lf 14698569875) (lf 136354475212896) (lf 14698569875) (lf 14698569875)) (node (lf 3195163) (lf 7453205256490795139080) (lf 3195163) (lf 3195163))) (node (node (lf 121506840682637) (lf 16644104312) (lf 121506840682637) (lf 121506840682637)) (node (lf 16711688377) (lf 8412670160794827784246) (lf 16711688377) (lf 16711688377)) (node (lf 1576312652178243614) (lf 1130494775867523092) (lf 1576312652178243614) (lf 1576312652178243614)) (node (lf 3195211) (lf 6125012663782550487052) (lf 3195211) (lf 3195211)))))) (node (node (node (node (node (lf 155653) (lf 3375445) (lf 7305604284502109274124) (lf 155653)) (node (lf 8117414157133615939732) (lf 7379472334386467536924) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1414164371814629418) (lf 117659958689846) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 15101304993) (lf 138001058529300) (lf 15101304993) (lf 15101304993))) (node (node (lf 1187977) (lf 981870490002604060) (lf 101165002719252) (lf 1187977)) (node (lf 11611185315) (lf 116558702215196) (lf 11611185315) (lf 11611185315)) (node (lf 97926090784102505085681668) (lf 8412634137495366893632) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 876621) (lf 134702523777060) (lf 876621) (lf 876621))) (node (node (lf 10805715085) (lf 1026920779927552054) (lf 855771897110446112) (lf 10805715085)) (node (lf 26941055131661) (lf 109962706092076) (lf 26941055131661) (lf 26941055131661)) (node (lf 99740291179273090748661770) (lf 981896876067078220) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1153058410315284664) (lf 1130534361507938372) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10805764245) (lf 963886874261880843) (lf 8781541996272953114686) (lf 10805764245)) (node (lf 3959873587) (lf 900818888634728500) (lf 3959873587) (lf 3959873587)) (node (lf 1531270608053633044) (lf 136354743648356) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3391773) (lf 828752500516749320) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1138823) (lf 3490145) (lf 7453232280287582666764) (lf 1138823)) (node (lf 10805829783) (lf 7379517370382741323804) (lf 10805829783) (lf 10805829783)) (node (lf 106115691372719) (lf 105560230330426) (lf 106115691372719) (lf 106115691372719)) (node (lf 1876069) (lf 1103478675795738646) (lf 1876069) (lf 1876069))) (node (node (lf 81000834017446539126980612) (lf 900814492534374444) (lf 828753600967917590) (lf 81000834017446539126980612)) (node (lf 1368103) (lf 1116978477548781596) (lf 1368103) (lf 1368103)) (node (lf 8412670170696942895236) (lf 8265123235300205346880) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 17181819056) (lf 134701315325990) (lf 17181819056) (lf 17181819056))) (node (node (lf 10403094675) (lf 117653516009483) (lf 828759099599880230) (lf 10403094675)) (node (lf 846773498580123812) (lf 116559775957036) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 13758980293) (lf 9150566961834990714964) (lf 13758980293) (lf 13758980293)) (node (lf 17248821441) (lf 828739306377019400) (lf 17248821441) (lf 17248821441))) (node (node (lf 1319049) (lf 1117010364661170262) (lf 1319049) (lf 1319049)) (node (lf 103915996881045) (lf 9150548929844295155764) (lf 103915996881045) (lf 103915996881045)) (node (lf 15101255893) (lf 1103475376321282056) (lf 15101255893) (lf 15101255893)) (node (lf 3309863) (lf 7453250292487068925960) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1409392645) (lf 3506547) (lf 8781505939988143390732) (lf 1409392645)) (node (lf 106113677910173) (lf 85769020981276) (lf 106113677910173) (lf 106113677910173)) (node (lf 106115691389089) (lf 116555346772026) (lf 106115691389089) (lf 106115691389089)) (node (lf 61029942616135) (lf 1130494776270176282) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 647185) (lf 11543085067) (lf 7305631313796454940698) (lf 647185)) (node (lf 12416508069) (lf 7527091331768779194412) (lf 12416508069) (lf 12416508069)) (node (lf 127008023044291) (lf 136352327729216) (lf 127008023044291) (lf 127008023044291)) (node (lf 2023603) (lf 1103489672657010736) (lf 2023603) (lf 2023603))) (node (node (lf 10182981059645083369476) (lf 981890281211904064) (lf 828759099868315690) (lf 10182981059645083369476)) (node (lf 11879702699) (lf 11543593004) (lf 11879702699) (lf 11879702699)) (node (lf 1695943) (lf 981902373625217110) (lf 1695943) (lf 1695943)) (node (lf 3178761) (lf 5903633718300100444168) (lf 3178761) (lf 3178761))) (node (node (lf 120407060603027) (lf 1026943869671735392) (lf 120407060603027) (lf 120407060603027)) (node (lf 101717107859607) (lf 918834384642457654) (lf 101717107859607) (lf 101717107859607)) (node (lf 1117015867253227720) (lf 1130484879725854732) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 3359031) (lf 7453367386077380771848) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1105927) (lf 116557292929035) (lf 7453178241490100633620) (lf 1105927)) (node (lf 6644097059) (lf 900805694495195164) (lf 6644097059) (lf 6644097059)) (node (lf 13624713411) (lf 1035953265466703930) (lf 13624713411) (lf 13624713411)) (node (lf 1108016365720617126) (lf 134702523744288) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1695883) (lf 1116991672695062580) (lf 7453376403172240179226) (lf 1695883)) (node (lf 32438747504683) (lf 11543199788) (lf 32438747504683) (lf 32438747504683)) (node (lf 13490512069) (lf 125357748158536) (lf 13490512069) (lf 13490512069)) (node (lf 7986798679) (lf 138004682702958) (lf 7986798679) (lf 7986798679))) (node (node (lf 7822230220957683957892) (lf 1026930675263766600) (lf 7305793455477668479024) (lf 7822230220957683957892)) (node (lf 11879702701) (lf 1026919677798334516) (lf 11879702701) (lf 11879702701)) (node (lf 5839167571) (lf 125358956118106) (lf 5839167571) (lf 5839167571)) (node (lf 3326223) (lf 828747002958528520) (lf 3326223) (lf 3326223))) (node (node (lf 88521223397525) (lf 126453166194790) (lf 88521223397525) (lf 88521223397525)) (node (lf 12953526455) (lf 8412616117599299239990) (lf 12953526455) (lf 12953526455)) (node (lf 15101305037) (lf 1103489670241091596) (lf 15101305037) (lf 15101305037)) (node (lf 3547567) (lf 7010429357724455305228) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 155659) (lf 3490133) (lf 6493974566855176880140) (lf 155659)) (node (lf 1302559) (lf 8043555121041219354652) (lf 1302559) (lf 1302559)) (node (lf 12953559221) (lf 8486529194683838267446) (lf 12953559221) (lf 12953559221)) (node (lf 1859683) (lf 1130514567077117972) (lf 1859683) (lf 1859683))) (node (node (lf 221195) (lf 1035913685262712860) (lf 7453376399873705295892) (lf 221195)) (node (lf 125906229436579) (lf 117658213859356) (lf 125906229436579) (lf 125906229436579)) (node (lf 125907840311491) (lf 8043735284817523802176) (lf 125907840311491) (lf 125907840311491)) (node (lf 630829) (lf 1130512369127571492) (lf 630829) (lf 630829))) (node (node (lf 1187977) (lf 1116992772206690358) (lf 828753601907441700) (lf 1187977)) (node (lf 26941055082509) (lf 8265060173910305767468) (lf 26941055082509) (lf 26941055082509)) (node (lf 120410416455883) (lf 1008918473831350348) (lf 120410416455883) (lf 120410416455883)) (node (lf 2056381) (lf 1130534361642156102) (lf 2056381) (lf 2056381))) (node (node (lf 10805764233) (lf 1117009264881107028) (lf 8781541999571487998020) (lf 10805764233)) (node (lf 12282405043) (lf 7896125296833490157620) (lf 12282405043) (lf 12282405043)) (node (lf 14832804037) (lf 1130480481410842632) (lf 14832804037) (lf 14832804037)) (node (lf 3178785) (lf 6272640657369000624136) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1204363) (lf 3457383) (lf 7453250294686092181516) (lf 1204363)) (node (lf 12819095703) (lf 8412535038512355262492) (lf 12819095703) (lf 12819095703)) (node (lf 105565935550622) (lf 1008916274136809530) (lf 105565935550622) (lf 105565935550622)) (node (lf 7047258181) (lf 1103486372377247766) (lf 7047258181) (lf 7047258181))) (node (node (lf 112711552868493) (lf 963864887586111532) (lf 855785094336987158) (lf 112711552868493)) (node (lf 10847144912192639614982) (lf 7084360466799689891884) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 47833655337027) (lf 119859653066816) (lf 47833655337027) (lf 47833655337027)) (node (lf 811091) (lf 1130500274902138922) (lf 811091) (lf 811091))) (node (node (lf 12013756563) (lf 126453166161978) (lf 909828290939273254) (lf 12013756563)) (node (lf 846773498580074636) (lf 8486484153190006341676) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14832738501) (lf 9150593983432754987092) (lf 14832738501) (lf 14832738501)) (node (lf 3219847) (lf 630578721601978376) (lf 3219847) (lf 3219847))) (node (node (lf 1269787) (lf 1008926169741606923) (lf 1269787) (lf 1269787)) (node (lf 9002857884217955877012) (lf 8486484157588052852788) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1843415) (lf 134702523547656) (lf 1843415) (lf 1843415)) (node (lf 3244331) (lf 7453277314084833198088) (lf 3244331) (lf 3244331)))) (node (node (node (lf 4630683653) (lf 3408249) (lf 8781541968785162420236) (lf 4630683653)) (node (lf 12953329821) (lf 7822284264148849655836) (lf 12953329821) (lf 12953329821)) (node (lf 106115288670369) (lf 1026938369496236090) (lf 106115288670369) (lf 106115288670369)) (node (lf 108203214782563847118798918) (lf 1130507970409906202) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 385031) (lf 98965375107124) (lf 828753601236353050) (lf 385031)) (node (lf 12416508041) (lf 8412535047308448284716) (lf 12416508041) (lf 12416508041)) (node (lf 8486466157489772093574) (lf 8412670170690432434248) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1859795) (lf 134701986414640) (lf 1859795) (lf 1859795))) (node (node (lf 99516339626131) (lf 105560230330375) (lf 909828291207708714) (lf 99516339626131)) (node (lf 11745452199) (lf 7527091336166825705524) (lf 11745452199) (lf 11745452199)) (node (lf 16040714439) (lf 123159664394326) (lf 16040714439) (lf 16040714439)) (node (lf 3293449) (lf 6493929528659879837704) (lf 3293449) (lf 3293449))) (node (node (lf 981871590655615114) (lf 15033491552) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 135802505322647) (lf 1026920777309962294) (lf 135802505322647) (lf 135802505322647)) (node (lf 121510733373595) (lf 1103469879031496716) (lf 121510733373595) (lf 121510733373595)) (node (lf 3359035) (lf 891787499989942280) (lf 3359035) (lf 3359035)))) (node (node (node (lf 581639) (lf 810733698323546123) (lf 7231844334202947633172) (lf 581639)) (node (lf 12013854883) (lf 8043699236229295472668) (lf 12013854883) (lf 12013854883)) (node (lf 14161600707) (lf 15435874362) (lf 14161600707) (lf 14161600707)) (node (lf 66527500755017) (lf 1130511269347491872) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1433759) (lf 12080701492) (lf 828753601639006240) (lf 1433759)) (node (lf 58827831894059) (lf 7896071249239915102252) (lf 58827831894059) (lf 58827831894059)) (node (lf 13490512009) (lf 13422641224) (lf 13490512009) (lf 13490512009)) (node (lf 16712130775) (lf 1130512370872401982) (lf 16712130775) (lf 16712130775))) (node (node (lf 10256777044238822162438) (lf 1117002667811340360) (lf 909831590682116158) (lf 10256777044238822162438)) (node (lf 11879686289) (lf 7822284277342989189172) (lf 11879686289) (lf 11879686289)) (node (lf 14698586323) (lf 14630600794) (lf 14698586323) (lf 14698586323)) (node (lf 3162391) (lf 7453178234893030866952) (lf 3162391) (lf 3162391))) (node (node (lf 103914386186389) (lf 15435874315) (lf 103914386186389) (lf 103914386186389)) (node (lf 16711622839) (lf 7822338321638029361206) (lf 16711622839) (lf 16711622839)) (node (lf 14832738461) (lf 1130514566540247052) (lf 14832738461) (lf 14832738461)) (node (lf 3227975) (lf 666609717644263436) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 548883) (lf 3391835) (lf 7305631306099873546252) (lf 548883)) (node (lf 270367) (lf 9150359765465805717532) (lf 270367) (lf 270367)) (node (lf 12685058205) (lf 9150620988537844842550) (lf 12685058205) (lf 12685058205)) (node (lf 6913024067) (lf 1130488178931875862) (lf 6913024067) (lf 6913024067))) (node (node (lf 1269899) (lf 1116978478823964700) (lf 1071938082557460500) (lf 1269899)) (node (lf 12148056197) (lf 8412724189696705167388) (lf 12148056197) (lf 12148056197)) (node (lf 125907571875973) (lf 954868681233039424) (lf 125907571875973) (lf 125907571875973)) (node (lf 1648378493627121710) (lf 1130500274633703462) (lf 1648378493627121710) (lf 1648378493627121710))) (node (node (lf 1204243) (lf 12214951990) (lf 7010528450110397169700) (lf 1204243)) (node (lf 103915728511147) (lf 9150503889449974857772) (lf 103915728511147) (lf 103915728511147)) (node (lf 981897982156300426) (lf 9150611993433217990732) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 2007261) (lf 5460866824533992112136) (lf 2007261) (lf 2007261))) (node (node (lf 1237129) (lf 14228217940) (lf 1071967769371410506) (lf 1237129)) (node (lf 12282388627) (lf 9150503893848021368884) (lf 12282388627) (lf 12282388627)) (node (lf 1761367) (lf 1130485978969063432) (lf 1761367) (lf 1761367)) (node (lf 3178789) (lf 7231871349203642138632) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1597587) (lf 3285391) (lf 7305703363693911605260) (lf 1597587)) (node (lf 53328528777233) (lf 100066027552796) (lf 53328528777233) (lf 53328528777233)) (node (lf 1581121) (lf 1008918473160097850) (lf 1581121) (lf 1581121)) (node (lf 13134550210374361710628) (lf 1103490770423824406) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 112711552966797) (lf 1035922481355735084) (lf 882787997316579350) (lf 112711552966797)) (node (lf 15503515811) (lf 8412526040109193527340) (lf 15503515811) (lf 15503515811)) (node (lf 56630687899719) (lf 9150593972437638709312) (lf 56630687899719) (lf 56630687899719)) (node (lf 2023669) (lf 1130511270018580522) (lf 2023669) (lf 2023669))) (node (node (lf 29139004465171) (lf 136348770959418) (lf 7305766428382346068006) (lf 29139004465171)) (node (lf 4228259887) (lf 1008900881645305900) (lf 4228259887) (lf 4228259887)) (node (lf 1695823) (lf 9150611997831264501844) (lf 1695823) (lf 1695823)) (node (lf 3285391) (lf 5903624711100845686792) (lf 3285391) (lf 3285391))) (node (node (lf 50031738740763) (lf 119855827992666) (lf 50031738740763) (lf 50031738740763)) (node (lf 34638307581975) (lf 8486511179185817124916) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101239497) (lf 1103490769484300296) (lf 15101239497) (lf 15101239497)) (node (lf 3244337) (lf 909828288926007304) (lf 3244337) (lf 3244337)))) (node (node (node (lf 13221568645) (lf 3506553) (lf 7305586274501646270484) (lf 13221568645)) (node (lf 12953329809) (lf 8412580074508629049372) (lf 12953329809) (lf 12953329809)) (node (lf 9445602264933595480224) (lf 119853881704506) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 127008828350631) (lf 1130512368456482842) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 81605370723245044590002182) (lf 954862086109429812) (lf 7305676349792728727578) (lf 81605370723245044590002182)) (node (lf 12416589961) (lf 864785690750566444) (lf 12416589961) (lf 12416589961)) (node (lf 40136939708425) (lf 116561655005256) (lf 40136939708425) (lf 40136939708425)) (node (lf 2040053) (lf 138001461477438) (lf 2040053) (lf 2040053))) (node (node (lf 14295474325) (lf 1116998268757737483) (lf 855777394668585002) (lf 14295474325)) (node (lf 16040452263) (lf 8412535051706494795828) (lf 16040452263) (lf 16040452263)) (node (lf 1679561) (lf 9150621006130030886998) (lf 1679561) (lf 1679561)) (node (lf 3244301) (lf 7305586267904576503816) (lf 3244301) (lf 3244301))) (node (node (lf 18143888236565) (lf 1035953267949748324) (lf 18143888236565) (lf 18143888236565)) (node (lf 9076626847213796245654) (lf 7822284278442500816950) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1126020867820175514) (lf 1130494775330652172) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 3522875) (lf 5534689831825006821388) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1630343) (lf 864776899690758172) (lf 7305658332095684329492) (lf 1630343)) (node (lf 8338730055520019054755) (lf 9150503880653881835548) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1613893) (lf 7822320312737077985344) (lf 1613893) (lf 1613893)) (node (lf 7449960523) (lf 134700912672800) (lf 7449960523) (lf 7449960523))) (node (node (lf 1187857) (lf 864791188308672523) (lf 765699904562872352) (lf 1187857)) (node (lf 90068884532267569981440010) (lf 864785693569187884) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1646729) (lf 8486457149184428113996) (lf 1646729) (lf 1646729)) (node (lf 16577650871) (lf 1130534361105285182) (lf 16577650871) (lf 16577650871))) (node (node (lf 12282159251) (lf 1026932874287022156) (lf 909835988728627270) (lf 12282159251)) (node (lf 11879686289) (lf 8412580087702768582708) (lf 11879686289) (lf 11879686289)) (node (lf 14430134467) (lf 125359358771296) (lf 14430134467) (lf 14430134467)) (node (lf 3293463) (lf 7010483398720960593928) (lf 3293463) (lf 3293463))) (node (node (lf 103914654638229) (lf 868359) (lf 103914654638229) (lf 103914654638229)) (node (lf 16711622837) (lf 918834386655871030) (lf 16711622837) (lf 16711622837)) (node (lf 6510272591) (lf 1130488178797658132) (lf 6510272591) (lf 6510272591)) (node (lf 3457353) (lf 7453160222693544607756) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 1138821) (lf 3318163) (lf 7010501415318493364236) (lf 1138821)) (node (lf 4228112407) (lf 8412526031313100505116) (lf 4228112407) (lf 4228112407)) (node (lf 35738356244535) (lf 900825483422728250) (lf 35738356244535) (lf 35738356244535)) (node (lf 15369789603) (lf 1103473178237517846) (lf 15369789603) (lf 15369789603))) (node (node (lf 24740957921293) (lf 810742500255236140) (lf 7305604289999667413014) (lf 24740957921293)) (node (lf 125906229502117) (lf 1026906484061798428) (lf 125906229502117) (lf 125906229502117)) (node (lf 125908377182341) (lf 8265105220901695832128) (lf 125908377182341) (lf 125908377182341)) (node (lf 131407076245678) (lf 1130511269750145062) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 3422740499) (lf 109960491499578) (lf 7305766427282834440228) (lf 3422740499)) (node (lf 103915460059277) (lf 8412670155297269645356) (lf 103915460059277) (lf 103915460059277)) (node (lf 5167996997) (lf 1117004865827848268) (lf 5167996997) (lf 5167996997)) (node (lf 2105593) (lf 6051162634893771505672) (lf 2105593) (lf 2105593))) (node (node (lf 1319061) (lf 1035945568885194763) (lf 1319061) (lf 1319061)) (node (lf 169328347856916) (lf 9150539922645040398388) (lf 169328347856916) (lf 169328347856916)) (node (lf 12618104419007622332438) (lf 1103472077786349576) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3162407) (lf 8781397851398063046664) (lf 3162407) (lf 3162407)))) (node (node (node (lf 872488965) (lf 3359091) (lf 101164465848332) (lf 872488965)) (node (lf 10625756950164884652048) (lf 981870486714007580) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 175926222913568) (lf 13690830906) (lf 175926222913568) (lf 175926222913568)) (node (lf 1099004218327990436) (lf 137998776467478) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 7527046286980976582794) (lf 1116987273641295883) (lf 6272613645666841002010) (lf 7527046286980976582794)) (node (lf 127005875298467) (lf 98967589650476) (lf 127005875298467) (lf 127005875298467)) (node (lf 98531217821735768159698950) (lf 125357211287616) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 2007219) (lf 1130534359763107882) (lf 2007219) (lf 2007219))) (node (node (lf 46732801187861) (lf 900825487919087680) (lf 891803992664358950) (lf 46732801187861)) (node (lf 7449468971) (lf 9150611975841031946284) (lf 7449468971) (lf 7449468971)) (node (lf 647239) (lf 126458065109076) (lf 647239) (lf 647239)) (node (lf 3449251) (lf 7305577260705321746440) (lf 3449251) (lf 3449251))) (node (node (lf 85232590957989897477251082) (lf 1117012563684425818) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 101717107957927) (lf 125356405981236) (lf 101717107957927) (lf 101717107957927)) (node (lf 2040021) (lf 134699302060040) (lf 2040021) (lf 2040021)) (node (lf 3391797) (lf 7453340364479616499720) (lf 3391797) (lf 3391797)))) (node (node (node (lf 11074183301) (lf 3416479) (lf 828747003763834900) (lf 11074183301)) (node (lf 2617548835) (lf 105563585773596) (lf 2617548835) (lf 2617548835)) (node (lf 4765294659) (lf 1035951066443415610) (lf 4765294659) (lf 4765294659)) (node (lf 1108016365720846534) (lf 1130493677161185312) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 1433745) (lf 981883680853491723) (lf 101165405372442) (lf 1433745)) (node (lf 101166211170440) (lf 981879282807029804) (lf 101166211170440) (lf 101166211170440)) (node (lf 1477220814650114056) (lf 119860189937736) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 2023543) (lf 134703731900490) (lf 2023543) (lf 2023543))) (node (node (lf 99516339626117) (lf 12886040640) (lf 891813893100847152) (lf 99516339626117)) (node (lf 11215908654132681342992) (lf 918833285130829876) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1646737) (lf 136353804124246) (lf 1646737) (lf 1646737)) (node (lf 3211535) (lf 5903651732698609958920) (lf 3211535) (lf 3211535))) (node (node (lf 1279039888305635348) (lf 1117018061242564708) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 12416639157) (lf 864791191127326774) (lf 12416639157) (lf 12416639157)) (node (lf 14832853205) (lf 1130500272888872972) (lf 14832853205) (lf 14832853205)) (node (lf 3375425) (lf 6124985642184786214924) (lf 3375425) (lf 3375425)))) (node (node (node (lf 9740205138888510980100) (lf 954848888546885643) (lf 828759098391920660) (lf 9740205138888510980100)) (node (lf 55528894275589) (lf 8412670146501176623132) (lf 55528894275589) (lf 55528894275589)) (node (lf 55530505183301) (lf 109964048269376) (lf 55530505183301) (lf 55530505183301)) (node (lf 7181262891) (lf 1103475378200330276) (lf 7181262891) (lf 7181262891))) (node (node (lf 2214731785) (lf 918834388870463542) (lf 882806692772347936) (lf 2214731785)) (node (lf 94569476931722) (lf 8412616112101741101100) (lf 94569476931722) (lf 94569476931722)) (node (lf 58829174300739) (lf 8265105227498765598796) (lf 58829174300739) (lf 58829174300739)) (node (lf 206716307161192) (lf 1130514570298343492) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 14429905047) (lf 1117004867103031372) (lf 130854232637544) (lf 14429905047)) (node (lf 3691421747) (lf 105565196386356) (lf 3691421747) (lf 3691421747)) (node (lf 1744981) (lf 1035953265735155812) (lf 1744981) (lf 1744981)) (node (lf 3244315) (lf 720650714149552136) (lf 3244315) (lf 3244315))) (node (node (lf 103914386137229) (lf 16644137080) (lf 103914386137229) (lf 103914386137229)) (node (lf 16711688377) (lf 8486457137089800208438) (lf 16711688377) (lf 16711688377)) (node (lf 1576309353374924830) (lf 1130496974890811412) (lf 1576309353374924830) (lf 1576309353374924830)) (node (lf 3244363) (lf 6272586616372495335436) (lf 3244363) (lf 3244363)))))) (node (node (node (node (node (lf 286725) (lf 3391829) (lf 7453178237092054122508) (lf 286725)) (node (lf 8117414157133615939724) (lf 7527046286976412385308) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1414164371814629402) (lf 119858981978166) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 2105569) (lf 1130507970007253012) (lf 2105569) (lf 2105569))) (node (node (lf 1646729) (lf 1026906486007955484) (lf 7305766418486741418004) (lf 1646729)) (node (lf 12148056227) (lf 8412679153700431380508) (lf 12148056227) (lf 12148056227)) (node (lf 97926681079912863791333380) (lf 8486421113790339317824) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 876589) (lf 138001058660388) (lf 876589) (lf 876589))) (node (node (lf 11879456909) (lf 1035927978913873974) (lf 7305793446681575456800) (lf 11879456909)) (node (lf 3288703019) (lf 7822338316140471222316) (lf 3288703019) (lf 3288703019)) (node (lf 99740291233317385855918090) (lf 119860458373196) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2056411) (lf 1130514570432561222) (lf 2056411) (lf 2056411))) (node (node (lf 10134659209) (lf 981901276059746388) (lf 909831585313407038) (lf 10134659209)) (node (lf 3691405347) (lf 9150485879449511854132) (lf 3691405347) (lf 3691405347)) (node (lf 186922681532436) (lf 15435907174) (lf 186922681532436) (lf 186922681532436)) (node (lf 3440925) (lf 7231862342004387381256) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1204359) (lf 3514795) (lf 828755799320117260) (lf 1204359)) (node (lf 12819112095) (lf 7527091322972686172188) (lf 12819112095) (lf 12819112095)) (node (lf 106115691372703) (lf 1116998268757737530) (lf 106115691372703) (lf 106115691372703)) (node (lf 7047258211) (lf 1130500273559961622) (lf 7047258211) (lf 7047258211))) (node (node (lf 81000834017453136398098442) (lf 900814492802809900) (lf 7305658333195195957270) (lf 81000834017453136398098442)) (node (lf 30239724199971) (lf 10469851164) (lf 30239724199971) (lf 30239724199971)) (node (lf 8412670172895966150788) (lf 8412697187890150195264) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 974947) (lf 137999850209318) (lf 974947) (lf 974947))) (node (node (lf 12013707411) (lf 119855827861562) (lf 855785095410728998) (lf 12013707411)) (node (lf 792728653582860428) (lf 8265105209906579554348) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14832738507) (lf 119860995244116) (lf 14832738507) (lf 14832738507)) (node (lf 3162371) (lf 7231754255613330292744) (lf 3162371) (lf 3162371))) (node (node (lf 1515681) (lf 14362402902) (lf 1515681) (lf 1515681)) (node (lf 9002857885867424759972) (lf 117659824472116) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16711868629) (lf 1130496974085505032) (lf 16711868629) (lf 16711868629)) (node (lf 3326247) (lf 828759097586614280) (lf 3326247) (lf 3326247)))) (node (node (node (lf 2483134469) (lf 3539315) (lf 7305793435686459179020) (lf 2483134469)) (node (lf 12953329823) (lf 10469457948) (lf 12953329823) (lf 12953329823)) (node (lf 141300197744825) (lf 14227767354) (lf 141300197744825) (lf 141300197744825)) (node (lf 61029942616103) (lf 1130496975293464602) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 253963) (lf 11543863340) (lf 7453205266386399789082) (lf 253963)) (node (lf 11208532105) (lf 7822239236948668891180) (lf 11208532105) (lf 11208532105)) (node (lf 7896134315035445444742) (lf 8486421118188385828936) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 2056419) (lf 1103490772168654896) (lf 2056419) (lf 2056419))) (node (node (lf 10537312403) (lf 1026926277485690944) (lf 7010555475006696325162) (lf 10537312403)) (node (lf 11879702695) (lf 136350985551916) (lf 11879702695) (lf 11879702695)) (node (lf 1958095) (lf 9150566962934502342742) (lf 1958095) (lf 1958095)) (node (lf 3211529) (lf 6051207670890045292552) (lf 3211529) (lf 3211529))) (node (node (lf 120407194820755) (lf 1035951068658057312) (lf 120407194820755) (lf 120407194820755)) (node (lf 135802102669479) (lf 954863182198292534) (lf 135802102669479) (lf 135802102669479)) (node (lf 1794139) (lf 1103464381473275916) (lf 1794139) (lf 1794139)) (node (lf 3408183) (lf 882780300735184904) (lf 3408183) (lf 3408183)))) (node (node (node (lf 73735) (lf 117656804573195) (lf 6272613642368306118676) (lf 73735)) (node (lf 11208532131) (lf 9150485866255372320796) (lf 11208532131) (lf 11208532131)) (node (lf 14161584323) (lf 125351439925306) (lf 14161584323) (lf 14161584323)) (node (lf 9076870067985174806694) (lf 138001058627616) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1302663) (lf 1116991671687872523) (lf 828752502127362080) (lf 1302663)) (node (lf 58827026571307) (lf 7379562415175108132908) (lf 58827026571307) (lf 58827026571307)) (node (lf 13490512069) (lf 1035937872572366920) (lf 13490512069) (lf 13490512069)) (node (lf 7986798647) (lf 1103489673596534846) (lf 7986798647) (lf 7986798647))) (node (node (lf 1237015) (lf 1035937874518523976) (lf 891809490222497840) (lf 1237015)) (node (lf 11879702701) (lf 12080070708) (lf 11879702701) (lf 11879702701)) (node (lf 6107603027) (lf 1035947768177016922) (lf 6107603027) (lf 6107603027)) (node (lf 3178773) (lf 7010456377123196321800) (lf 3178773) (lf 3178773))) (node (node (lf 88521223397517) (lf 1117019160485757030) (lf 88521223397517) (lf 88521223397517)) (node (lf 136902151184567) (lf 900819988146356278) (lf 136902151184567) (lf 136902151184567)) (node (lf 15101304989) (lf 1130511268005314572) (lf 15101304989) (lf 15101304989)) (node (lf 3195205) (lf 7231790286609372577804) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 286731) (lf 3539285) (lf 828750301761896460) (lf 286731)) (node (lf 2214846491) (lf 8412490002516081475612) (lf 2214846491) (lf 2214846491)) (node (lf 12953559213) (lf 1026920777712959542) (lf 12953559213) (lf 12953559213)) (node (lf 6913040483) (lf 134700107366420) (lf 6913040483) (lf 6913040483))) (node (node (lf 352267) (lf 85771235967004) (lf 891794097059708948) (lf 352267)) (node (lf 12148121765) (lf 981870487788011548) (lf 12148121765) (lf 12148121765)) (node (lf 125908377182403) (lf 8265096213702441074752) (lf 125908377182403) (lf 125908377182403)) (node (lf 1957999) (lf 1130514568150859812) (lf 1957999) (lf 1957999))) (node (node (lf 11879587985) (lf 1116992772475125814) (lf 7010510435711887654948) (lf 11879587985)) (node (lf 3288702989) (lf 8412634126500250615852) (lf 3288702989) (lf 3288702989)) (node (lf 120410282221763) (lf 123158993305676) (lf 120410282221763) (lf 120410282221763)) (node (lf 2105589) (lf 138002266128458) (lf 2105589) (lf 2105589))) (node (node (lf 12416458903) (lf 1117009263874179083) (lf 909835983359918150) (lf 12416458903)) (node (lf 12148170915) (lf 8265060178308352278580) (lf 12148170915) (lf 12148170915)) (node (lf 14295802005) (lf 1103463281693196296) (lf 14295802005) (lf 14295802005)) (node (lf 3211553) (lf 6494001586253917896712) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1335435) (lf 3309929) (lf 765688909446594572) (lf 1335435)) (node (lf 855771900802187414) (lf 8486322014807327686684) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 105565935485086) (lf 109958276907066) (lf 105565935485086) (lf 105565935485086)) (node (lf 7047258149) (lf 1130507970141470742) (lf 7047258149) (lf 7047258149))) (node (node (lf 95118293049477) (lf 981879286095626284) (lf 101165136936982) (lf 95118293049477)) (node (lf 10847144912193109417990) (lf 7379508371979579588652) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 56629748359235) (lf 8412724209487914467392) (lf 56629748359235) (lf 56629748359235)) (node (lf 811059) (lf 134702523826218) (lf 811059) (lf 811059))) (node (node (lf 14161240211) (lf 9329000506) (lf 101166210678822) (lf 14161240211)) (node (lf 1433647) (lf 981879283881033772) (lf 1433647) (lf 1433647)) (node (lf 13758931085) (lf 123159530176596) (lf 13758931085) (lf 13758931085)) (node (lf 3227907) (lf 8781280757807751200776) (lf 3227907) (lf 3227907))) (node (node (lf 32437539397651) (lf 1026940570868416602) (lf 32437539397651) (lf 32437539397651)) (node (lf 9002857885867424645268) (lf 9150566944242804670516) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16711868617) (lf 138001058430984) (lf 16711868617) (lf 16711868617)) (node (lf 3309867) (lf 792708308187611144) (lf 3309867) (lf 3309867)))) (node (node (node (lf 9463472261) (lf 3424633) (lf 909804097522712588) (lf 9463472261)) (node (lf 15100813469) (lf 7896071240443822080028) (lf 15100813469) (lf 15100813469)) (node (lf 7121298999747529801888) (lf 117654858416186) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 108203214782563847118798886) (lf 1103489671180615706) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 385055) (lf 864790088797028363) (lf 7010510430214329516058) (lf 385055)) (node (lf 12416589989) (lf 8486322023603420708908) (lf 12416589989) (lf 12416589989)) (node (lf 8486466157489704943750) (lf 8486457146985404858440) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1859763) (lf 138000521297968) (lf 1859763) (lf 1859763))) (node (node (lf 117108525670547) (lf 105562445267008) (lf 101166479114282) (lf 117108525670547)) (node (lf 12819226795) (lf 7896026217641687826484) (lf 12819226795) (lf 12819226795)) (node (lf 1695949) (lf 8486529212276024311894) (lf 1695949) (lf 1695949)) (node (lf 3326217) (lf 828744803935240200) (lf 3326217) (lf 3326217))) (node (node (lf 981870491076804746) (lf 15033171979) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 7010591510958326464662) (lf 100062672142390) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 120410684874907) (lf 1130491476795719692) (lf 120410684874907) (lf 120410684874907)) (node (lf 3391803) (lf 8781541966586139164680) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1122439) (lf 810733704162213916) (lf 7305631310497920057364) (lf 1122439)) (node (lf 15235080355) (lf 8265060165114212745244) (lf 15235080355) (lf 15235080355)) (node (lf 15235342531) (lf 868410) (lf 15235342531) (lf 15235342531)) (node (lf 66527500738633) (lf 1103490771094913056) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1695903) (lf 12080021515) (lf 7305658338692754096160) (lf 1695903)) (node (lf 90067113590792198824411146) (lf 8043645201829859950636) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1646789) (lf 136352864600136) (lf 1646789) (lf 1646789)) (node (lf 16712130743) (lf 1130514569895690302) (lf 16712130743) (lf 16712130743))) (node (node (lf 10256777044239291965446) (lf 1117002668079775816) (lf 104465953521726) (lf 10256777044239291965446)) (node (lf 1450157) (lf 7896071253637961613364) (lf 1450157) (lf 1450157)) (node (lf 14295916739) (lf 136354072559706) (lf 14295916739) (lf 14295916739)) (node (lf 3211543) (lf 6125039683181291503624) (lf 3211543) (lf 3211543))) (node (node (lf 103914386186381) (lf 15436177510) (lf 103914386186381) (lf 103914386186381)) (node (lf 12953526453) (lf 7896125297933001785398) (lf 12953526453) (lf 12953526453)) (node (lf 6510305367) (lf 137998105378828) (lf 6510305367) (lf 6510305367)) (node (lf 3260743) (lf 8781316788803793485836) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 548899) (lf 3539291) (lf 7453205258689818394636) (lf 548899)) (node (lf 2080595991) (lf 94568469331996) (lf 2080595991) (lf 2080595991)) (node (lf 12684992669) (lf 126456051843126) (lf 12684992669) (lf 12684992669)) (node (lf 6913024035) (lf 1103469879702585366) (lf 6913024035) (lf 6913024035))) (node (node (lf 1400971) (lf 10470088732) (lf 5903651740395191353366) (lf 1400971)) (node (lf 15369412773) (lf 1008892085552283676) (lf 15369412773) (lf 15369412773)) (node (lf 125908377247941) (lf 9150539929242110165056) (lf 125908377247941) (lf 125908377247941)) (node (lf 1648378493358686254) (lf 134702523793446) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 1543675923) (lf 105557411708939) (lf 828759099465662500) (lf 1543675923)) (node (lf 97318390292621) (lf 112161729380396) (lf 97318390292621) (lf 97318390292621)) (node (lf 981896882577490058) (lf 125358016593996) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 2007229) (lf 5534653800828964536328) (lf 2007229) (lf 2007229))) (node (node (lf 1515671) (lf 981902375571374166) (lf 1515671) (lf 1515671)) (node (lf 819754100241744018) (lf 112162266251316) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 5839151175) (lf 1130488177992351752) (lf 5839151175) (lf 5839151175)) (node (lf 3195173) (lf 7305658325498614562824) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1597603) (lf 3309935) (lf 855785093665898508) (lf 1597603)) (node (lf 53330676293661) (lf 864776894657544220) (lf 53330676293661) (lf 53330676293661)) (node (lf 35738356162593) (lf 1026932871938015290) (lf 35738356162593) (lf 35738356162593)) (node (lf 125909316706469) (lf 1130512368188047382) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 6346382602072256233604) (lf 1035922481624170540) (lf 891795196571336726) (lf 6346382602072256233604)) (node (lf 12282355879) (lf 8486313016404165951532) (lf 12282355879) (lf 12282355879)) (node (lf 98530627489893313900199942) (lf 123158187999296) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 2056437) (lf 1130512369530224682) (lf 2056437) (lf 2056437))) (node (node (lf 46732801122323) (lf 1105978) (lf 855775195645329446) (lf 46732801122323)) (node (lf 7449485359) (lf 123156845821996) (lf 7449485359) (lf 7449485359)) (node (lf 5302214727) (lf 125358553464916) (lf 5302214727) (lf 5302214727)) (node (lf 3293443) (lf 6124985639985762959368) (lf 3293443) (lf 3293443))) (node (node (lf 50031738707987) (lf 119856096428122) (lf 50031738707987) (lf 50031738707987)) (node (lf 11437512784544503578662) (lf 123157382692916) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1843413) (lf 1130512367248523272) (lf 1843413) (lf 1843413)) (node (lf 3260721) (lf 101164197412872) (lf 3260721) (lf 3260721)))) (node (node (node (lf 10000375941) (lf 3539321) (lf 675621314945531924) (lf 10000375941)) (node (lf 15101075617) (lf 8486367050803601473564) (lf 15101075617) (lf 15101075617)) (node (lf 9445602264933327044768) (lf 1117012562409111610) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 135805726941351) (lf 1130514567479771162) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1187979) (lf 963869285364187188) (lf 855785094605422618) (lf 1187979)) (node (lf 828759099600830600) (lf 900814488306401324) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 57729259986953) (lf 117661166649416) (lf 57729259986953) (lf 57729259986953)) (node (lf 2007269) (lf 134703329247300) (lf 2007269) (lf 2007269))) (node (node (lf 12147925125) (lf 1116998270033264704) (lf 891806191687614506) (lf 12147925125)) (node (lf 16040583343) (lf 819754095341912116) (lf 16040583343) (lf 16040583343)) (node (lf 1843405) (lf 126458199326806) (lf 1843405) (lf 1843405)) (node (lf 3260685) (lf 7453160220494521352200) (lf 3260685) (lf 3260685))) (node (node (lf 18143888236557) (lf 125353654567012) (lf 18143888236557) (lf 18143888236557)) (node (lf 9076653869361651826838) (lf 7896071254737473241142) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9224362949183415074970) (lf 1103475376589717516) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3244351) (lf 5682263784414951669772) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1122313) (lf 900805696441352220) (lf 747678908983590932) (lf 1122313)) (node (lf 1351717) (lf 112160655638556) (lf 1351717) (lf 1351717)) (node (lf 42336097181763) (lf 8043681241621995257920) (lf 42336097181763) (lf 42336097181763)) (node (lf 7449960491) (lf 137999447556128) (lf 7449960491) (lf 7449960491))) (node (node (lf 1140957193) (lf 864791193341919286) (lf 7305703374689027883040) (lf 1140957193)) (node (lf 783720904639398026) (lf 105564659515436) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1663051) (lf 954875278302806092) (lf 1663051) (lf 1663051)) (node (lf 1117028512710705334) (lf 1103490773510832196) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 14429642899) (lf 1026932871938015243) (lf 108864000032838) (lf 14429642899)) (node (lf 1581233) (lf 8486367063997741006900) (lf 1581233) (lf 1581233)) (node (lf 14430134419) (lf 126458870415456) (lf 14430134419) (lf 14430134419)) (node (lf 3326231) (lf 7231844327605877866504) (lf 3326231) (lf 3326231))) (node (node (lf 121506840682645) (lf 868363) (lf 121506840682645) (lf 121506840682645)) (node (lf 16711622837) (lf 112162400469046) (lf 16711622837) (lf 16711622837)) (node (lf 6107619407) (lf 1130491477332590612) (lf 6107619407) (lf 6107619407)) (node (lf 3490121) (lf 675616916899020812) (lf 3490121) (lf 3490121))))) (node (node (node (node (lf 1204357) (lf 3342687) (lf 828753600296828940) (lf 1204357)) (node (lf 253975) (lf 98966515908636) (lf 253975) (lf 253975)) (node (lf 35738356244527) (lf 954868679756480570) (lf 35738356244527) (lf 35738356244527)) (node (lf 15504007363) (lf 1130494776001740822) (lf 15504007363) (lf 15504007363))) (node (node (lf 42334217805837) (lf 819749699509993516) (lf 828750302432985110) (lf 42334217805837)) (node (lf 125905692565637) (lf 9150611967044938924060) (lf 125905692565637) (lf 125905692565637)) (node (lf 8412670172896167502018) (lf 8412679173491640680512) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 2105583) (lf 1103490771497566246) (lf 2105583) (lf 2105583))) (node (node (lf 5570224147) (lf 116557292929082) (lf 828755801064947750) (lf 5570224147)) (node (lf 97318390243469) (lf 8486457131592242069548) (lf 97318390243469) (lf 97318390243469)) (node (lf 42336231399437) (lf 13691076684) (lf 42336231399437) (lf 42336231399437)) (node (lf 17249018049) (lf 6124949611188743929864) (lf 17249018049) (lf 17249018049))) (node (node (lf 1220745) (lf 1035945571368353878) (lf 1220745) (lf 1220745)) (node (lf 1387137825643986964) (lf 116560312827956) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14430134471) (lf 1130493675550572552) (lf 14430134471) (lf 14430134471)) (node (lf 3211559) (lf 6494019600652427411464) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1409359877) (lf 3391859) (lf 7305766414088694906892) (lf 1409359877)) (node (lf 87046201075363972919820304) (lf 1008892084880883740) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 106115691421881) (lf 1008922871206674490) (lf 106115691421881) (lf 106115691421881)) (node (lf 134155788124324) (lf 1130534358420930582) (lf 134155788124324) (lf 134155788124324))) (node (node (lf 7527046286980775231620) (lf 1116987274916986924) (lf 828750302701420570) (lf 7527046286980775231620)) (node (lf 127005875364007) (lf 819749694074175532) (lf 127005875364007) (lf 127005875364007)) (node (lf 127007083520195) (lf 1035933474525855808) (lf 127007083520195) (lf 127007083520195)) (node (lf 2056439) (lf 134702523875376) (lf 2056439) (lf 2056439))) (node (node (lf 46732801122309) (lf 918839882200645643) (lf 8781541983078813581350) (lf 46732801122309)) (node (lf 4228243495) (lf 125355869110316) (lf 4228243495) (lf 4228243495)) (node (lf 7449731143) (lf 1117009263874359380) (lf 7449731143) (lf 7449731143)) (node (lf 3514795) (lf 7453151213295266594824) (lf 3514795) (lf 3514795))) (node (node (lf 85232590957989897410068490) (lf 14630838362) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105015777091751) (lf 12080463924) (lf 105015777091751) (lf 105015777091751)) (node (lf 1843401) (lf 137997836943368) (lf 1843401) (lf 1843401)) (node (lf 3424565) (lf 855758702970912776) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13221666949) (lf 3383707) (lf 7010456383720266088468) (lf 13221666949)) (node (lf 2885984291) (lf 7822320292945868685340) (lf 2885984291) (lf 2885984291)) (node (lf 5033730115) (lf 123152416636986) (lf 5033730115) (lf 5033730115)) (node (lf 1108016365720846502) (lf 1130494776672829472) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1695889) (lf 981883684142137396) (lf 7305766421785276301338) (lf 1695889)) (node (lf 101166882275464) (lf 1008900880973905964) (lf 101166882275464) (lf 101166882275464)) (node (lf 12101532526851584983048) (lf 123158724870216) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 8121147495) (lf 138002266783818) (lf 8121147495) (lf 8121147495))) (node (node (lf 117108525670533) (lf 918844284206678088) (lf 909828291610361904) (lf 117108525670533)) (node (lf 1369121227842879504) (lf 963869282075623476) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 1843345) (lf 9150593986731289870426) (lf 1843345) (lf 1843345)) (node (lf 3244303) (lf 6125012661583527231496) (lf 3244303) (lf 3244303))) (node (node (lf 1279039888305635340) (lf 15301640199) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 12416639157) (lf 105565330604086) (lf 12416639157) (lf 12416639157)) (node (lf 14832853197) (lf 134702523580428) (lf 14832853197) (lf 14832853197)) (node (lf 3408193) (lf 6272559594774731063308) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1188989884648439812) (lf 963856091224653852) (lf 7305703368091958116372) (lf 1188989884648439812)) (node (lf 10773132750418740527108) (lf 8486457122796149047324) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 55531042054213) (lf 7822338327135587500096) (lf 55531042054213) (lf 55531042054213)) (node (lf 61030076604459) (lf 1130496975964553252) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 3288473609) (lf 954863185621057590) (lf 891813892027105312) (lf 3288473609)) (node (lf 95668988559498) (lf 8486403088396713525292) (lf 95668988559498) (lf 95668988559498)) (node (lf 58829979639883) (lf 9150548943038434689100) (lf 58829979639883) (lf 58829979639883)) (node (lf 25233924214) (lf 134703328591940) (lf 25233924214) (lf 25233924214))) (node (node (lf 118209782145171) (lf 13690830859) (lf 7305793463174249873470) (lf 118209782145171)) (node (lf 3959857203) (lf 8043681235024925491252) (lf 3959857203) (lf 3959857203)) (node (lf 46734814781461) (lf 126459138850916) (lf 46734814781461) (lf 46734814781461)) (node (lf 3277083) (lf 8781370829800298774536) (lf 3277083) (lf 3277083))) (node (node (lf 121506572181645) (lf 6715389547731715719196) (lf 121506572181645) (lf 121506572181645)) (node (lf 2039993) (lf 954863183674900534) (lf 2039993) (lf 2039993)) (node (lf 1843297) (lf 1103478675661520916) (lf 1843297) (lf 1843297)) (node (lf 3260747) (lf 828747003226963980) (lf 3260747) (lf 3260747)))))) (node (node (node (node (node (lf 548869) (lf 3424597) (lf 8781343810401557757964) (lf 548869)) (node (lf 8117414155484147122316) (lf 7822194192156302082076) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1414164371814563866) (lf 8412724203990356328502) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1843361) (lf 1103489670777962516) (lf 1843361) (lf 1843361))) (node (node (lf 1138699) (lf 1026906483658555403) (lf 7305793440084505690132) (lf 1138699)) (node (lf 15369281699) (lf 963856089278496796) (lf 15369281699) (lf 15369281699)) (node (lf 125907571876035) (lf 918839884214009920) (lf 125907571876035) (lf 125907571876035)) (node (lf 827469) (lf 1130507971080994852) (lf 827469) (lf 827469))) (node (node (lf 1187981) (lf 1035927979182309430) (lf 882793494874718240) (lf 1187981)) (node (lf 24741897609229) (lf 7896125292435443646508) (lf 24741897609229) (lf 24741897609229)) (node (lf 99740291233317385788735498) (lf 8412724216084984234060) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2105595) (lf 134703462809670) (lf 2105595) (lf 2105595))) (node (node (lf 12416376981) (lf 1026937272333533268) (lf 1071961172301643838) (lf 12416376981)) (node (lf 3959840803) (lf 109963242962996) (lf 3959840803) (lf 3959840803)) (node (lf 14295916741) (lf 136354877866086) (lf 14295916741) (lf 14295916741)) (node (lf 3490077) (lf 7453223270889304653832) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1335431) (lf 3391845) (lf 7010528436916257636364) (lf 1335431)) (node (lf 10671579287) (lf 7822239228152575868956) (lf 10671579287) (lf 10671579287)) (node (lf 864796144030826654) (lf 12885426234) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 6778806341) (lf 134702523662358) (lf 6778806341) (lf 6778806341))) (node (node (lf 95118293082253) (lf 918828891312324652) (lf 747680008495218710) (lf 95118293082253)) (node (lf 10846928735012479320070) (lf 136349911810076) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 8412670172896167501956) (lf 981890278997311552) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 974931) (lf 1130534359494672422) (lf 974931) (lf 974931))) (node (node (lf 14161191059) (lf 119856096297018) (lf 882806693175001126) (lf 14161191059)) (node (lf 846773498580123788) (lf 8412679162496524402732) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 13758980237) (lf 8412724220483030745172) (lf 13758980237) (lf 13758980237)) (node (lf 3187075) (lf 7305541231908302716936) (lf 3187075) (lf 3187075))) (node (node (lf 1515657) (lf 14362001419) (lf 1515657) (lf 1515657)) (node (lf 9002857885867424759956) (lf 8265123228703135580212) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1761493) (lf 1103478674856214536) (lf 1761493) (lf 1761493)) (node (lf 3162411) (lf 7231916385199915925512) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4630618117) (lf 3252619) (lf 7453376395475658784780) (lf 4630618117)) (node (lf 15100813471) (lf 7379562406379015110684) (lf 15100813471) (lf 15100813471)) (node (lf 106115691323553) (lf 981902372551442490) (lf 106115691323553) (lf 106115691323553)) (node (lf 57731273252903) (lf 1130500273828397082) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 385035) (lf 819754097556504628) (lf 828752501724708890) (lf 385035)) (node (lf 12416589991) (lf 7896026213243641315372) (lf 12416589991) (lf 12416589991)) (node (lf 8486430125394151096454) (lf 9150503904843137646664) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 2056403) (lf 1130512369932877872) (lf 2056403) (lf 2056403))) (node (node (lf 12147925139) (lf 1035933476472012864) (lf 855785095679164458) (lf 12147925139)) (node (lf 12819243183) (lf 819754092120686644) (lf 12819243183) (lf 12819243183)) (node (lf 13893198023) (lf 119861129461846) (lf 13893198023) (lf 13893198023)) (node (lf 3227913) (lf 6124994647185017716744) (lf 3227913) (lf 3227913))) (node (node (lf 711654513434574986) (lf 123154631311456) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 105015642841239) (lf 981884780365168694) (lf 105015642841239) (lf 105015642841239)) (node (lf 6107521051) (lf 1130485979237498892) (lf 6107521051) (lf 6107521051)) (node (lf 3424567) (lf 8781532959386884407304) (lf 3424567) (lf 3424567)))) (node (node (node (lf 188423) (lf 126452897726475) (lf 828750302298767380) (lf 188423)) (node (lf 11476967587) (lf 109961632350236) (lf 11476967587) (lf 11476967587)) (node (lf 15235326147) (lf 1117018059967332410) (lf 15235326147) (lf 15235326147)) (node (lf 66527500755045) (lf 1130507970812559392) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1433735) (lf 1116991672963498036) (lf 7305649331493499338784) (lf 1433735)) (node (lf 58827831877675) (lf 7527136367765052981292) (lf 58827831877675) (lf 58827831877675)) (node (lf 1646791) (lf 126457259802696) (lf 1646791) (lf 1646791)) (node (lf 7986667575) (lf 1130511271360757822) (lf 7986667575) (lf 7986667575))) (node (node (lf 10256632915856606773254) (lf 109960223342664) (lf 882809992917844030) (lf 10256632915856606773254)) (node (lf 1450159) (lf 7379562419573154644020) (lf 1450159) (lf 1450159)) (node (lf 6107619411) (lf 126458467762266) (lf 6107619411) (lf 6107619411)) (node (lf 3195157) (lf 7231817306008113594376) (lf 3195157) (lf 3195157))) (node (node (lf 103914654638235) (lf 1117019160754192486) (lf 103914654638235) (lf 103914654638235)) (node (lf 1515703) (lf 9150485880549023481910) (lf 1515703) (lf 1515703)) (node (lf 14832804045) (lf 1103490769752735756) (lf 14832804045) (lf 14832804045)) (node (lf 3162439) (lf 7305577262904345001996) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 548875) (lf 3359063) (lf 7010483400919983849484) (lf 548875)) (node (lf 2214846487) (lf 8486276978811053899804) (lf 2214846487) (lf 2214846487)) (node (lf 12953559197) (lf 125356540198966) (lf 12953559197) (lf 12953559197)) (node (lf 7181475939) (lf 137998642249748) (lf 7181475939) (lf 7181475939))) (node (node (lf 614411) (lf 1116978478555529244) (lf 8781541973183208931348) (lf 614411)) (node (lf 11611185285) (lf 9150566931048665137180) (lf 11611185285) (lf 11611185285)) (node (lf 125907840344261) (lf 8412670166292385923136) (lf 125907840344261) (lf 125907840344261)) (node (lf 61030076833839) (lf 1130534359360454692) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1319057) (lf 12214919222) (lf 7305658340891777351716) (lf 1319057)) (node (lf 3020201997) (lf 8486421102795223040044) (lf 3020201997) (lf 3020201997)) (node (lf 8043708269824413548682) (lf 8486529206778466173004) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2105565) (lf 1130534361910591562) (lf 2105565) (lf 2105565))) (node (node (lf 1319063) (lf 14228185172) (lf 8781560015069509140550) (lf 1319063)) (node (lf 12148170899) (lf 8412634130898297126964) (lf 12148170899) (lf 12148170899)) (node (lf 121510330671253) (lf 1130484879457419272) (lf 121510330671253) (lf 121510330671253)) (node (lf 3244321) (lf 828753600028393480) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1597579) (lf 3441003) (lf 828759097855049740) (lf 1597579)) (node (lf 1318945) (lf 819740901202378780) (lf 1318945) (lf 1318945)) (node (lf 864796144030826654) (lf 13422362682) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 57731139018789) (lf 1103489670912180246) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 112710479093893) (lf 1008900883859898412) (lf 7305766419586253045782) (lf 112710479093893)) (node (lf 88859811120685952352403462) (lf 7527082324569524437036) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 47834058006599) (lf 8486511185782886891584) (lf 47834058006599) (lf 47834058006599)) (node (lf 679987) (lf 138001058709546) (lf 679987) (lf 679987))) (node (node (lf 7748434236364146507923) (lf 136348502523962) (lf 1071957877524906022) (lf 7748434236364146507923)) (node (lf 3288719403) (lf 119858310889516) (lf 3288719403) (lf 3288719403)) (node (lf 14832738445) (lf 8486529211176512684116) (lf 14832738445) (lf 14832738445)) (node (lf 3252619) (lf 5534689829625983565832) (lf 3252619) (lf 3252619))) (node (node (lf 50029725442067) (lf 1035947770123173978) (lf 50029725442067) (lf 50029725442067)) (node (lf 1499191) (lf 119858847760436) (lf 1499191) (lf 1499191)) (node (lf 1761481) (lf 1130507969201946632) (lf 1761481) (lf 1761481)) (node (lf 3178801) (lf 882806691161735176) (lf 3178801) (lf 3178801)))) (node (node (node (lf 10000343173) (lf 3449251) (lf 8781559983183671934988) (lf 10000343173)) (node (lf 106113677893777) (lf 8043645193033766928412) (lf 106113677893777) (lf 106113677893777)) (node (lf 9445602264933595545776) (lf 14362001466) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 108203214755541699262988326) (lf 1130511268944838682) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 647199) (lf 900818890580885556) (lf 7305658335394219212826) (lf 647199)) (node (lf 11879620745) (lf 819749697295401004) (lf 11879620745) (lf 11879620745)) (node (lf 1646665) (lf 954873079279550536) (lf 1646665) (lf 1646665)) (node (lf 1728691) (lf 1130534360165761072) (lf 1728691) (lf 1728691))) (node (node (lf 117110136283283) (lf 1116998268757737479) (lf 7305766430581369323562) (lf 117110136283283)) (node (lf 16040452267) (lf 8043600170231632674868) (lf 16040452267) (lf 16040452267)) (node (lf 1695945) (lf 1026938369899003990) (lf 1695945) (lf 1695945)) (node (lf 3178765) (lf 7010438362724686807048) (lf 3178765) (lf 3178765))) (node (node (lf 981871590588432522) (lf 15033524320) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 9076653869361651925158) (lf 12214288438) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1126020867820241098) (lf 1103472078054785036) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3440955) (lf 909801898499457032) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1237127) (lf 819740897712504843) (lf 7453205263087864905748) (lf 1237127)) (node (lf 12013887651) (lf 8412634117704157593628) (lf 12013887651) (lf 12013887651)) (node (lf 14161633475) (lf 16643981370) (lf 14161633475) (lf 14161633475)) (node (lf 1621353597059760200) (lf 1130512368859136032) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 1695919) (lf 12080734260) (lf 747685506053357600) (lf 1695919)) (node (lf 90068884478223274941366282) (lf 8412580083304722071596) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 13490495625) (lf 8265096220299510841420) (lf 13490495625) (lf 13490495625)) (node (lf 16577781975) (lf 134702925938750) (lf 16577781975) (lf 16577781975))) (node (node (lf 84023517546408279781031942) (lf 13422878792) (lf 891820490707484740) (lf 84023517546408279781031942)) (node (lf 106114751766673) (lf 8043645206227906461748) (lf 106114751766673) (lf 106114751766673)) (node (lf 14295916691) (lf 8486529217773582450784) (lf 14295916691) (lf 14295916691)) (node (lf 3227927) (lf 6493974564656153624584) (lf 3227927) (lf 3227927))) (node (node (lf 121506572230797) (lf 136347495776267) (lf 121506572230797) (lf 121506572230797)) (node (lf 12953526453) (lf 8412634131997808754742) (lf 12953526453) (lf 12953526453)) (node (lf 6510305359) (lf 1130534357749841932) (lf 6510305359) (lf 6510305359)) (node (lf 3293511) (lf 5682272791614206427148) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244383) (lf 720652913172807692) (lf 77978150488493595035746308)) (node (lf 4228112411) (lf 6715425576528734748700) (lf 4228112411) (lf 4228112411)) (node (lf 864795044384964764) (lf 12214681654) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 15504023779) (lf 1130491477466808342) (lf 15504023779) (lf 15504023779))) (node (node (lf 1663115) (lf 10469212171) (lf 828747003898052630) (lf 1663115)) (node (lf 15369281669) (lf 123155772080156) (lf 15369281669) (lf 15369281669)) (node (lf 117111747289221) (lf 116561118134336) (lf 117111747289221) (lf 117111747289221)) (node (lf 16040911055) (lf 138001058676774) (lf 16040911055) (lf 16040911055))) (node (node (lf 1812111379) (lf 105562444922938) (lf 7010555471708161441828) (lf 1812111379)) (node (lf 103915460059301) (lf 7896161321232462676012) (lf 103915460059301) (lf 103915460059301)) (node (lf 981897982089117834) (lf 1035940071595622476) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1810621) (lf 5682227753418909384712) (lf 1810621) (lf 1810621))) (node (node (lf 10805747849) (lf 1008923970718318603) (lf 10805747849) (lf 10805747849)) (node (lf 1482805) (lf 8043735278220454035508) (lf 1482805) (lf 1482805)) (node (lf 7986667591) (lf 1103469878763061256) (lf 7986667591) (lf 7986667591)) (node (lf 3227941) (lf 7453232278088559411208) (lf 3227941) (lf 3227941)))) (node (node (node (lf 7158066364012550996100) (lf 3342703) (lf 891813890684928012) (lf 7158066364012550996100)) (node (lf 53330676293649) (lf 918820090991296540) (lf 53330676293649) (lf 53330676293649)) (node (lf 175926223028272) (lf 1035940071326974010) (lf 175926223028272) (lf 175926223028272)) (node (lf 134155788370116) (lf 1130514567211335702) (lf 134155788370116) (lf 134155788370116))) (node (node (lf 7526974222789667537028) (lf 94567328989228) (lf 1071939182069088278) (lf 7526974222789667537028)) (node (lf 15503581351) (lf 810742498040643628) (lf 15503581351) (lf 15503581351)) (node (lf 98531217785703672605851654) (lf 8486529200181396406336) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2007267) (lf 1130514568553513002) (lf 2007267) (lf 2007267))) (node (node (lf 29139004465157) (lf 475147) (lf 7305793449980110340134) (lf 29139004465157)) (node (lf 3154468903) (lf 8486529189186280128556) (lf 3154468903) (lf 3154468903)) (node (lf 647243) (lf 1035944469642133588) (lf 647243) (lf 647243)) (node (lf 3318163) (lf 828743704423596040) (lf 3318163) (lf 3318163))) (node (node (lf 85231410240267290920763402) (lf 1117012563415990362) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 11437512784544503578646) (lf 8486529193584326639668) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 16711852233) (lf 1103492968507588616) (lf 16711852233) (lf 16711852233)) (node (lf 3309873) (lf 7231979435594699227144) (lf 3309873) (lf 3309873)))) (node (node (node (lf 11074117765) (lf 3187075) (lf 6125012668180596998164) (lf 11074117765)) (node (lf 8265006124671624773776) (lf 864776897476165660) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 9445602263833815416992) (lf 14630469690) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 131407143297191) (lf 137999044902938) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1187975) (lf 963869282075574283) (lf 891813891624452122) (lf 1187975)) (node (lf 101166882275492) (lf 918828887084318764) (lf 101166882275492) (lf 101166882275492)) (node (lf 57729259970569) (lf 981894677043822664) (lf 57729259970569) (lf 57729259970569)) (node (lf 2007253) (lf 134703463465030) (lf 2007253) (lf 2007253))) (node (node (lf 14295408773) (lf 12886007872) (lf 8781541985277836836906) (lf 14295408773)) (node (lf 8781505959783715651750) (lf 100067638165556) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1679505) (lf 1117010363385987158) (lf 1679505) (lf 1679505)) (node (lf 3293453) (lf 675614717875765256) (lf 3293453) (lf 3293453))) (node (node (lf 15944730714125) (lf 1117018060974129252) (lf 15944730714125) (lf 15944730714125)) (node (lf 9076653868811560468630) (lf 8412580088802280210486) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1126020317460381850) (lf 1130496974353940492) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3277119) (lf 5903624713299868942348) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1188959098322862084) (lf 918820094950866972) (lf 828755799856988180) (lf 1188959098322862084)) (node (lf 55528894275619) (lf 7896161312436369653788) (lf 55528894275619) (lf 55528894275619)) (node (lf 55530236715075) (lf 8265042170506912530496) (lf 55530236715075) (lf 55530236715075)) (node (lf 7181459531) (lf 1130534359092019232) (lf 7181459531) (lf 7181459531))) (node (node (lf 2214731789) (lf 900819990092513334) (lf 792721502327144480) (lf 2214731789)) (node (lf 783720904639398026) (lf 7527172396562072010796) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 58829174317131) (lf 9150539935839179931724) (lf 58829174317131) (lf 58829174317131)) (node (lf 2039929) (lf 1130512371275055172) (lf 2039929) (lf 2039929))) (node (node (lf 12282224791) (lf 112159515033676) (lf 1071965575314260038) (lf 12282224791)) (node (lf 1450129) (lf 864790091615698996) (lf 1450129) (lf 1450129)) (node (lf 14698569923) (lf 15033253984) (lf 14698569923) (lf 14698569923)) (node (lf 3162395) (lf 7305631303900850290696) (lf 3162395) (lf 3162395))) (node (node (lf 103914654638221) (lf 1138794) (lf 103914654638221) (lf 103914654638221)) (node (lf 1581241) (lf 8265096208204882935862) (lf 1581241) (lf 1581241)) (node (lf 12913153246644708950046) (lf 1130493676355878932) (lf 12913153246644708950046) (lf 12913153246644708950046)) (node (lf 3162443) (lf 8781325796003048243212) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1335429) (lf 3408225) (lf 7010510422517748121612) (lf 1335429)) (node (lf 516127) (lf 819740897981153308) (lf 516127) (lf 516127)) (node (lf 35738356211759) (lf 981890277923356730) (lf 35738356211759) (lf 35738356211759)) (node (lf 15504007331) (lf 1103475377260806166) (lf 15504007331) (lf 15504007331))) (node (node (lf 80999653353768227677749252) (lf 94567328596012) (lf 7305631311597431685142) (lf 80999653353768227677749252)) (node (lf 125906229436549) (lf 125354795368476) (lf 125906229436549) (lf 125906229436549)) (node (lf 7822338331541218279556) (lf 963875880487796800) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1958065) (lf 1130512369261789222) (lf 1958065) (lf 1958065))) (node (node (lf 5570256915) (lf 116557561364538) (lf 7305676356389798494246) (lf 5570256915)) (node (lf 103915728511117) (lf 954857686116761644) (lf 103915728511117) (lf 103915728511117)) (node (lf 5167996941) (lf 9150548947436481200212) (lf 5167996941) (lf 5167996941)) (node (lf 2105569) (lf 6272523563778688778248) (lf 2105569) (lf 2105569))) (node (node (lf 1515669) (lf 1117010364392734806) (lf 1515669) (lf 1515669)) (node (lf 169328347742228) (lf 8265105214304626065460) (lf 169328347742228) (lf 169328347742228)) (node (lf 14430036119) (lf 1103473177297993736) (lf 14430036119) (lf 14430036119)) (node (lf 3227943) (lf 828755799051681800) (lf 3227943) (lf 3227943)))) (node (node (node (lf 2483101701) (lf 3424627) (lf 7453340366678639755276) (lf 2483101701)) (node (lf 10625756967207516225552) (lf 1026906483658801180) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 106115691421857) (lf 1026937269984591930) (lf 106115691421857) (lf 106115691421857)) (node (lf 1892455) (lf 1130491477735243802) (lf 1892455) (lf 1892455))) (node (node (lf 253969) (lf 11543085063) (lf 7010483408616565243930) (lf 253969)) (node (lf 8486322024707295297670) (lf 7084369473998944649260) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 127008023060679) (lf 126456722931776) (lf 127008023060679) (lf 127008023060679)) (node (lf 2023651) (lf 138001058758704) (lf 2023651) (lf 2023651))) (node (node (lf 10182836931262867980292) (lf 918839886428602432) (lf 909818391173873702) (lf 10182836931262867980292)) (node (lf 7449468967) (lf 1035922479409578028) (lf 7449468967) (lf 7449468967)) (node (lf 909391) (lf 14227947604) (lf 909391) (lf 909391)) (node (lf 3547567) (lf 666607518621007880) (lf 3547567) (lf 3547567))) (node (node (lf 87421711769747) (lf 14630469643) (lf 87421711769747) (lf 87421711769747)) (node (lf 105015777091735) (lf 136351522422836) (lf 105015777091735) (lf 105015777091735)) (node (lf 2040033) (lf 1130534357481406472) (lf 2040033) (lf 2040033)) (node (lf 3506485) (lf 8781505937789120135176) (lf 3506485) (lf 3506485)))) (node (node (node (lf 13221798021) (lf 9060171787) (lf 7231817312605183361044) (lf 13221798021)) (node (lf 2886000675) (lf 8412616103305648078876) (lf 2886000675) (lf 2886000675)) (node (lf 5033746499) (lf 1117015860944044090) (lf 5033746499) (lf 5033746499)) (node (lf 1071983720075411622) (lf 1130496975696117792) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1302667) (lf 1026919680415924276) (lf 7453340374375221149722) (lf 1302667)) (node (lf 101166882259080) (lf 1026915279751823404) (lf 101166882259080) (lf 101166882259080)) (node (lf 1477237857281687560) (lf 1026930673317609544) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 8121147479) (lf 16443179112) (lf 8121147479) (lf 8121147479))) (node (node (lf 117110136348821) (lf 954873081225707592) (lf 101166881767472) (lf 117110136348821)) (node (lf 11215908654132681342992) (lf 981883680853540916) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1008919579920498832) (lf 123159932829786) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 3260687) (lf 6272586614173472079880) (lf 3260687) (lf 3260687))) (node (node (lf 1279038238836817932) (lf 15301640203) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 136901614297269) (lf 7527172402059630149686) (lf 136901614297269) (lf 136901614297269)) (node (lf 14832853149) (lf 138001058463756) (lf 14832853149) (lf 14832853149)) (node (lf 3440961) (lf 6493920523659648335884) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1188989885118226438) (lf 963856087935844363) (lf 792714905257377812) (lf 1188989885118226438)) (node (lf 10773348923200854310916) (lf 954848890023739420) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 55530236715013) (lf 7896125303430559924288) (lf 55530236715013) (lf 55530236715013)) (node (lf 13355938164155175485482) (lf 1103478676735262756) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 3288604689) (lf 963870384875814966) (lf 101165808025632) (lf 3288604689)) (node (lf 1417261) (lf 900814490588217388) (lf 1417261) (lf 1417261)) (node (lf 58829979607107) (lf 117661435084876) (lf 58829979607107) (lf 58829979607107)) (node (lf 25233924200) (lf 138001863475268) (lf 25233924200) (lf 25233924200))) (node (node (lf 118209782210711) (lf 13691347020) (lf 882809987549134910) (lf 118209782210711)) (node (lf 3557187619) (lf 8412616116499787612212) (lf 3557187619) (lf 3557187619)) (node (lf 186922681647172) (lf 1117018059967381604) (lf 186922681647172) (lf 186922681647172)) (node (lf 3326235) (lf 6272631650169745866760) (lf 3326235) (lf 3326235))) (node (node (lf 6936696433977169445004) (lf 774704901707366428) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 34638576115755) (lf 116560447045686) (lf 34638576115755) (lf 34638576115755)) (node (lf 23623114784) (lf 1130500273425743892) (lf 23623114784) (lf 23623114784)) (node (lf 3293515) (lf 7010456379322219577356) (lf 3293515) (lf 3293515)))))))
set_option maxRecDepth 524288 in
private def p36869 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x498e42c8778a4c337bc215925f088e39dc07b922f068e022417f870506220bf47478031006a011491f8e5903aa027c3a787270eee498421680ed0456145c71e8f0f0232171c0dc5261885648f492fc70b064e0cac04a834d24b50dbe215870b01aa036406d842d06de041c193925d8656496e13382fca4b3215c3f3525790b21d6a223c225068e111c216442b88563b8a92ac77d10661ff2929c78b0475492e08c80672495494621680f1086614cc927c23901a648943c552498e0a487e04981caa42f487c0ea80911bdd1ed636486bd00de01c41e99216885748c475d87b5088639dc2158ecf088210a41d783bf077a38f4753806704be0cdc16682d3054e3a3c6df879b007e03ec922c7270e8601da221c225088610b2215d2311d7610ac1808e8f060637bc02b8091065e1ed43828e77245e0b446df924903a202d406c921503960ebc1df83bd1cb238f4753811904be4912924c06501fe48bc197808d249208ac1148e3d1cb2486c926c11901a6492e3ac875b0eba1c9c395872f0f161de43b7823b037217b40b45249865e10b4399c4330e6548fe114920e8f6b10ac9188ebb01b6038419683471d9e0c041818e8f1bde015c05a81d1247e10a421984431cee1cce07f922f04721e4439987b506c148fe06d80e124623aec21583471d9e0c0474783031bde015c05a83511d4e097c19683af077e38f41688dbf248e39dc0f281f1247d491e03482a70f361c9c3a180fd245e49140018076a48b01a40b39243854e49063b888330f4148fe72c8119042a01a470882d11b7e00f407e923982ce01dc911c76b2427215c3a14a0b8f1a230642c876688571c142158b2e917f0dd422b442ba42648c475d808d117e2b8c5a182eb085610cc46083471d9e488c73b860f88863b8a215c429085648c475d923f085a0d442148b4315c6484c5058b3d0d921af471e83d324720fa41ed8567168a2aec36f91a306fa183c424885d107548fe38286c70d7a08ac1148e3d1cb2171c78791d1247e3c2a460c8c1247b110477148c1886648c475d8ae316860bac45f9213011a3b3c4608225244639da460c43324623aec5718b4305d622fc04692131d9e2314460870b0e0e1b1c35e843107c2115c08780f12436150c9138f0b247a38f491fc5a10b322ca2918c095246148f638587071d9e115c07e818b1b7d48ee2938512a47348e4908c1130232484291cc067085210b41d7832d06a205bc75392378ee6097c15392358e6e1e8a919c7a301a61cdc3b052298e0a48a2918c34d05f1484e9178e772426396410a8e3d1dc60efc2218428a42748bc73b820b018a02fc38280930396078c0e881e51c2237bc021809f0ea21cac3d8922f1cee082c06680bf242610b4219844706b63b3a917c20b0e0a08341078e591c7a48b60499228a457097c1535213841603849154f11885638f2505cf110852485450580e101d60cb41a88347069a3a9c7678ebb00d20234909922b8e0a087410c8e3d1cb248a609481cea42710cc9118e772436489c07c80fd1bde36fc909824b0169489e1ad80d30f5e489642b8758a44703fc910c35b0f5e1c9c3ac921b01a5282e78892150e0a1b1435a843101be03b4105822b0452089471e8e590232282c787851708c618da505ce591cee487c90d808b0e161c2438285c7141606e410282030efa015405c87330a321ff4280845d0a5a3c0a90fc1d103a607547088def243b015405a521b8e0a14ec29b92199e164744787521781ca039c218521581b2036c21852138d8a1ad402880530c753c4636286b50c7218dc78884ed16053c463838f111b7e0b3c3514f119e221b1435e84d51e1646dc905865ca4233964907c705241b024c0e7520b877a3b8a215c3bf1dc510a621580eb085147ae1aa869b01da10b23e4c70708460dd435185450d351cfe39f87c884db47ac3e5426b84d609b436840a9881e17ac05452098b02481e40586fd0e7b1cf4429520582f60f4a901c1b103b54806405837d0e7a1efc1cd51e5a3ca1f2a8ffc39b23fb212c3ddc85b0f7547ee42586fca3eb1b648fa51f9821e095a8fbc5630b0147d61c583a6a3e704c41cd51f18da61c6c38151ef8d5e0e6a3a0c7410fb547b621c83b70fb61f0e42e87c28f7b08d421c473b8f7a10e439d87dea3d721743dc51e986f60e6a8f3c5dd0e3120fe41f86b0900f213c403481190ba20428f2c85d1091478e39d87c7076d203e42e880ea3c31e148efc84f0f79477601880330c4102a612780a9040946ae36286b72355476e207871885eb0d3417a51d986960bda8ebc6d50c6d47562b1857ea3a70074019849e862f099c18b82f48c1311a430451d1812e151c2348516a39f1b641f6840b074947361ae91cb8f36215c3d751c980e6131c37784c4a38f1fb48e2c8330ee1470e07180e9006d47060398547098946fe06b80e504ad46f607582568c13025c2a3850e8c0718243018718a377171c6dc51b98db20a5431e51b3812e118c8d951b78a8601cc2718461098d46d6036854309d2131a8d9c5230a82143a8d8c54309d213128d7c29f051600da8d6c5eb082a1c628d5c40f0bd61c628d4c34f05f1469e13482f4904f216c41351a58cae465a307c60f0d61468e36f86fca34304b40e4519f8dc21bf28cec56d0ade00da8cdc6fd0d520e628ccc3830836100a8cbc26906960afa8cac4b309b1) (ReplayFast.packedGroup 6 0x1af438383d3045610b422b818b05b94c6e36286bd2633198434d53178a8a03c2946c32f06623a428f5c3591d120d54385870723d6115c11284310f930ae43e4522f80ce3ad4946821d245d47ae21482b923d54c560339317065e4c54948531780ce369475c8eb509aa01fa98ac53b0a6e36d49868f04a5ef14ec29b92f6a62708ac1df8430a623040495e530f824648fa90ec0d901be48726f9d30f1be6370c0e98dc89be707640ea8df2a61f37d471f81d71b994bbe1be92eea5ff059c08c81151be5495e17780d324ae1ea296fd2ff25be375a986d2eb261700ec03b53098e0a3adc8e88eb48c1f02541a682f905fa0bfc12c860ea60f1c1428992eb0a3200ec0505305908e1e7a981c1671c414c0607e80f91b154bfe18583031cf94bf63c792fb908e1d1a97cc06925b94bde75091d11d3d4bd603380d324fa05ba979c0d325e31d64393c7270f5e0d82977c39904da1012976c85d0f9520c621683e108611cbe3cf872f10621a42975c705012e474428985271bd14ba607f80fd1b314b6e1fb92daa5cf0e64972d1fd0df54a1e9438750a5c70bbc970c7a9250f4a1c1ae52df8602374296ec03d00ed4b6e1f38428a3ff47fc37d52d981fe4a4296bc6c90d7a089422183d308614b5675086491e094b4e42c8750a5a30ebc91552cf8e0a390c72a864923a2394a966c1072597015c05a472b811e4b2c03482190e56034c913875d08661cbc214879f075e0ab2965c0ff01fa397c0c58da48e5708ac2e38219011e01a491482ff0e56034c07980fd01f236946eb92bb25791cae17f808f00d21d6c3ae872b0e5e1de43fc879f055a0aa41d78011002a485421881b90a0203840e88519013a02ec6eb52c9811a01a412f92a905de1e74963c8590f5149ee93d879ea58b01a495452c3841a0754960c0d301424afe3ac88570e9d4af6048804d01694aee385870903160614101523b8a8248ea95cc5390a7a3c1239cc7f101a61ce43b147378f361e8c39387370e861fbc93852a1a5420ab295bc72f256b1d7406952b381a61d643ae87270e5e1d0c3f59271a4e201ea958c8470fd54abe93a835ca55b0aa4955c25905f94aa612f82a8a4770244382923aa54f046493bd2770f414a9638587070d921af41e9845708514a8e22f859909754a863cf872f0eba0864069529f80620bf294ed2691cc14a6e10e8e24a533191476652978e0a14e429e92959d92474476352938cfa117c2e38506a453024c914529181a61d6439387af06b90026046830301f20022947c76f02cd4a360898119247e3912945ce5323a23952944c0770006059a943c8590f614a1604b92838a8203c2940d27d01a549e693c80d2a4ff211c3b7527d8ede49ee423875ca4f31d7c93bd1c502cd49d639b87b6a4e7086410e8e12a4e3001c25b4009866a1c141ad92270f5e0024033806b0e4e388471a87a723a20bbc33e8e36a4df022c0468e44a4db3a141808eaea4d7215c3b54df7812207440e980b500aa37da926c0672499499e033803f01f6497e03b80d3244b48943a1522f8b3205ba3bec8330ef93a2638386a288573a246ce84d31d150dbe385842b24be02441b78f1106a248bc191923d84d20bf2917cf1124223b8a909c63f09754846220920b877a10a2788c36f1d1e3a9c12d806908560bfc3858f11017e0334105922f1cee111c7678323069a10c421691cb875e10cc8e54f119d4e3c44767920b0856497c18a8ebb066e0234034921b01a61d74397879f24560ebc909520b88563c4476784471cee03ec6df920b04564844909d23d0851484636486bd05a60f4a905c34706d210b2788c36f1d1e3a9c12d925f012210ac17f870b06b20c8c1a682fd006248fc72c808b2436183c07f8e7708863b8a307c33100d2034c913875d08661cbc214879f075e0a9a1b7d25f08560bfc18c831d1d763b3c046832f06de082c11582251c7a39dc90d806701fe034c3ae872f0f3e183c75392272456384621983af0851183e1b7820b24be10ac18c8ebb011a0c74767832f243608ac71e8067044a39dc07f80d30eb21c9c3d782ff06b610cc905842886df497c215831d1d9e0c6475d832f011a0bfc30781d1249239641b78351086210b41e484331c7a0b1403382151b7e03f4910436f9dc60dbc0d28e7686df497c215831d1d9e499c6df80fd06323aec753825f00d2183c0e892491cb2015c1b78091016e0cbc04682ff1e2210a4219835b0f5e1c9c29685270e4a1e9c7818f0f05da010422e81ad002d1cce909879a8c1f497c3998e7724d2396430783af24ce36fc032842b063a3b3c18c8ebb065e3844393876b0f3648ac75383c91c7a4844930c21502cd3846307925f08560c7476792671b7e03f403287331cee0c6475d832f05fe1b2435e87430f5e01dc930835b007a10cc708842d03320d441e9526983ca4922307c7331cee183c214526180ca060c923c077007a3842399c73324ce36fa399d25f08560c6475d926106a23a9c18e8ecf065e3c4439984289e23497c215831d1d9e0c6475d825f065e0ebc9238f10a4cf0b4477151cb86b6472c153526590ae1e6a930c22f24be10ac18e870b0e0e10c421683e108ad497e92f80df24c9497e6f7842b24be111c73b80f701121c2c9308ebb0652499411582291c7a39640ea8067243648bc92580d3066e0b0475352658856497c1a3923d0859)) (q (ReplayFast.packedGroup 6 0x10b29a8c08d05d94d3634b86c50d7a4d329a7c0930e161c24382801d00b6015c0e681cf044208229a6c5430cb54d2e1a182fca69348a436486bd03524c3c1e847cd90b61f329a3c06501f6083c11c816724fe1e3a18ec091020a0c749655343888e391a9a0c84d0fbd4cee134834b05f94c9640d8734a44b034c9128078a5c70074026820903994b663858707030e060c228473d8e7a202a964c4410851204e42d8812a47b49fc3d5484d909e2132402c76101a51f6e72592291c591f2671487b1a45239221c3c85b100907961be839a83971c140f287c9070e4cec99292290fb63b0471680670f62399c07f820f039603ac07692c91d620bf491e80351d32145c1988eed011e14dc94852c981fe023419792d91de61a6c31f9291259214ec74c86571dd54b6629f92d8839748a43ed8e2d0f62399c10780671d824cec38587090e0a073c0e58031004a00cc091820926863ac497193411de64b642998539268b145c77652d9865e023496c53418a8a041c07852e39d823ac4197808d01fe4cec38280ef0a2e3bb49a083531d32097c97153419d823ac4197808d01fe4d047795343a45238b410780ff00ce1c1499782fd016603bc196834f0a263bcc776808f268314e494847b1a6761f6c76087050442073c0e592690062048c0e88de11c0a022407c8043013e1d443a7885910ae1ec43d3934105fa0cb41ae53419bc202247608eb1065e0bbc12f825d1d323a1c99ec2c31da54cde17e8eb08fb748a499d870b0e0a1c1c3ed933716864cf42298221039e49a4018832705fa4cfe1a786a2a66f4cec38586c90d7a0f5c1e882b5247a0b0c1918b428fb74cec38586c90d7a2d0c3a083d707a20ad491e87daa64b0e1c7259337264a1d06219874118d94cde99b83870d921af415a9322a66f1f240f2933f266e390a99fd33b247a1c2c5a183230586392299ec74118454cde3e483870e161c1c15191cf266d4cee385809501220c9c45b533798da0e1c72586c90d7a1d04991c3e7079d4c86034922b054e4aac72243878f920e1a5aac79f054d1f6e16183228f97110472447c983ca0db45a14741982e106c6604407886e1d043e541e583ca31b21ffd1fd07310e1e1ff932904524c8c4188ebe83cb1b2435e81e526520e1c2039229266e08a43e4438986ea10b21c3d2db03cb4c841c483870f9621743ed81e51d824cec1668e87086e2d5299dc3891da5079699083891c9648a471682ff265e3ac417183870f9621743dc8301060637849958e05022a079499cc37d07314c861c483870f9621743dc82ff075e0e0c2039337265e3ac417193211d323b4c16182c71d0e0c047605321875e4cdc17f932f1d6202349148e2d1da64c8418083071d8237841698daf267203b410582211cce499c29b853b25d63bb299cc105245238b40498705039e49a401280331cce083c933853301e2145c1a493339dda14e4779532f81264cca990ced301260bfc743839905a20b346d78ec1264237841818eb104ce0bea990c0fd265a48a4716932b1c0a045497c9321265d4cde9949331845210c2203c3891c960ffe96d8e4887130bfc385870708320ffc1c48383083627dc66084071c8a0be41a191cf87ee113a203c9f708320bfc3649331239e2ef4203933385f60be401880eb241d101e35a86c51cfa09e431c8d8087130ffc20c82ff13ee101c9148e452666096417d4387871210641ff8409070e0e0c9999229080d4cce17f87051c8a025417d82f9003e00d4133826901b603bc1968343069e145c7208e431c8e396472a830b00d20a9c04785391b921e8c05c881b0a321ffc281845d0a5a393a1ffc3ff26664cda5edd22b0e4f1c9c3cd4b7789ae010403d4b558d6a1b1431c8b7717b6303413c8b5496ef0f841ed8b7704f232e299bcc1707ce3922999c3ff08364c9666083f71c910ffe1ff8419264a106c660933107ee4cca99ac37508a54cce385870708a208849348ddf060e3a12998c70b0e0e4c3413a83f907da36245de83990f821f8c42a919ea64b48a420c8406a61b0dd42274767844249a23b2c7c10fc6215437e44078d6a1b2436286bd182e0f441eb82c30c721a246c04389880a101c1c4838306fa0b8c0f2c76703ca4c946ca8e4905a60b4472383011c81079617f8e4b1b5e4c346f092291c5a040495e81e51cce083c9958e0500ce059c3b5877110ae20cc3b287a1265e48ac0248e99058a3a1a986c30706063a1c1678ec08ecf4c3472593311cce08849348de101ea1d9a998c0fb0ecd48a611392288ecf4cb403282ff00ee1d0c3a2885710b21e6c3b3922b1d324cbc6f0830706063a1c1608ec0a65f024c382932b1c0a04fc0e881cb039a036400e80b4a657024c382932aa65b024c382803b007a3784702932b824607a40e6530d80ca02349949325265610b4076820b045608947098e3f01f6059c3b5877110ae20cc3a1875f01a614ec29b930d1ca94cae7248b5587c20fb45aa5325a6521c2c3848705012608a498781cb264620c42169325013208242238ebea6530d54993c3471d114c961ba82290e161c1c7448ddb06aa49a44188456a64708a491486c90d7a0d647448355106210c43e4c42d0f920f4a990c76710b21d1298fce450cfa395298ed1bb1b2947ae96d83590e161c1c744835523d610a4218822508ad47ae96d91eb06b23a241aa870b0d92) (q (ReplayFast.packedGroup 6 0x1f5c114820b01da0394032809f26be1d4c3a884cf108e21643b7875b02da034c2c9859906720cec7758ef30cae132a9c3c6570d351f9e15182210452082c07680eb01be019438287e70ece3a6472e8e8b25ee4c54748932f05fa0bfc0188035039a145c0e88ea1011e4e1c42c8751013e374c9b78e93086a4e361999226a70f1d6c3c680d3083e08e298ac2a325ee3a2c1148e990ece082c032808d0672497a97bc03b007a374c9958df89dc701945bb4e8b8e0a4bda3f3c0ed01d6037c38293670fce032429b853f0a76486c984869b0cae3c1478485130a2e4bac291869f006600ec77b8ec7039a135c18181d126bd1f9e110822900ca3a2c3f388570e863b8c01f9315270e399a98acee3007e3a2c3f388570e864d9c1108065262a397c9c3c0fb00ed4e0e1a08ebaa62b3a2c3f588470eba0884105806500ea023419c939b01a603ec97482c71cc149de33e939e9dc73a2c3f588470eba0884114820b00ca3b8c161938d1d0e396c0468339270d3b8e74587eb108e1d749b382210452082c7578ee3011a4e6c7434ee384521f5c9b38eaf1d161fb441987710fd6211c3ae87e710ae1d0c3a783af0356072c110820b01da03ac072807504ca0afc16092771dba023c33e8ee30cae4e6c73393831d8203ec1729314a737019419c8e65270f03ec069534f886a0d8293bc6b5269e088407680df0e161c2438286c50a26145c91d852300660c9c31b81cd054205441044e8b875e1f5c07680eb01ca037c032870524ee4e1c215826505860afc76e863f23a2145c7708ed908b2135425b442b81da037c03280750e0a3a348e885171d1611642318599085612d29c6d3671d5e0b0c73e53878fae019411483af24ee484c9b380ed01be1c149c68eb72612145c2cc8eb908b24e1a909c0ed01d6039406f87051dda474428b8eeb006a11642cc9213057d4e3604692770fae088410580ed01be0194382833924ce39c48e885171cea39bc22c8599270f135425a52ab8b32313a93bd3670fae06ac0e582210452082c04792770cfa3ac472f83411d5e0b0c9338e7ca4ef0ebc3eb806524ee4aac31f92a31dc6195c74582c31db13b8e74782c31dc54aae07680eb01ca0afc34d82651d1d49de04793670fae0884114820b01da03ac955869b011e4d9c032863f2546195c7758e6f24ee3ad2955cef31cee3aec93bc33924cd1f5e15181ab0396088411492290416019470e8e171c5a4d9c07d93891c42023419c80d30eb21d7442b88470e861fac3eb83af24ee38dc33e88f31c7949de07680eb01ca037c032870523a2145c71a803508b2118c15f8e310c7e49c626984b68faf48a49c482291c5a0a8c70e93671c420ce41108e1701f6082c032808d01a61d7c41987d7084210d471482c71c4923ce07680eb00ca1a6c32b863f1c6a38ec26a9270854708841149229041603ac032938724ee385c71680fb067a4e24151938d01a61d74423879f01d6037c91582a725563882151d229045249dc716833d0442385c07d93870d921af415183d700ca1c2c38384531c4a10d44799390a4ef088403a927727364e9e07d92e91cc14e6e9c3820b27360cf49ce53a581d6037c91582a727474aac72f539d80ca4a2440d87a3054e00440029238a4ef49dc9ce528980ca1d2c3b99288a4ef4e6c19e93870442082c075806501f603d46e6932b26de37d472f811524ee48aa9ced39b067a4e1c10580ed01d601949ce88330ebe1e8415382ad001a18fc069869b274314fc90d539da70e48a411486c90d7a0a8c1eb81ab039608849ce939506da4e8293dd27b05594e865e7932f15a20b9c72f539f8d3e39da9ced387245208a436486bd05460f5c9cc539ba70e48a411486c90d7a0a8c1eb822100ca1c149968e6701f601dc3a48833272a30129ccc70518094e5e73891d11cdd4e563c887710416037c032870502ce05b408985ed039a074411d539381a610843af88330fad4e3e72f93631cb54e1e9c38221045248a4032870b0e0e385c71680fb067a4e3c2299381086a25649c8d2290442385c1148e2d086a4e2410592f2a71f48a49c78dc700764e241148e2d067a088470b80fb04160194075938d24bd49169228758a71f48a49c482291c5a0cf41108e1701f6082c03280eb271a034c3ac88570e864cac96e8df0a71b02340448e2127174dbc6e353898e0a14dc29d8e3723a238d29c3c221045203ac06f80650e0a0ecc9968e6701f601dc3a1874510ae21643ac876b0ea24e0c0638331066e3b04758932f26de0bf417f8de10062027c0e881cca70708a41108e6701f6082c03287052706381408a81690b323bac8e88eed011e4e1629b80d2a70708a41108e6701f6082c07680df00ca1c1499581231bc2073404481d101a614dc29d93071dd94e0676083b31c494dfe1a39330a6fb49fc3bd47ad90361eb29bdce811d564de604a925aa6ef4ddc72c536384ce4d8a9bbc4011d754dd628b8ec8a6e70d0c74853718ec612e43f8c7d90fe14dbe048831505f14afe95f80d2a6db1d6c069476781f603d472e87671ba54dae08b81151c8648a470e52ff8e0a4bfc0b38093022607329b4ceab08023b029b3c09526754d969a0843a9bbf07440ea831d1bbd4d8e04a831105f54d8697e8238a6bf019407a809f00f24d7697d8752a6b704640b3535988020bb29abc5ed1ae54d561149353868e) (ReplayFast.packedGroup 6 0xcf420c81650546082c032822d05ca096c21082a68fab1d9c3a0800902ca1b2435e841907ae019419e83b301fa1f54225808b0546082c07580df179e2bb429f939295db48849bb82ff05f11f5607680eb0d3618fc393c7270559112e19e82a3041603ac06f932108431e7c42387d508410b960758bcf08024dec172844b17b90b9675793631d0900261518b551c960b947338767262a059436486bd07ae1d0403292a51da600249538ef315da4e0407e936a95db03b4075869b01be1c1436286bd0cc2474477685c7183e329c1b682f915da0b9c75852a78546392c045931502ca082c07580650e0a0cfc29f824327024b2c15487a310361d843f780d3254e03d47768de10b8e4dbc65393a38cfa3ac2965c6451de1090e19f806501fa4bca004c2a31c96022c98a820b01b203ac06f80650486112c9c080fd06624dac779853f244e0bfc17c8eb100120c046f092cb1d0d4dae19880ed01d61a6c31f872705512d56075816505ca1d043b382a325ae38fc5aa936b06620cdc7308e5f06e248c29b5c0ed01d6037c0328e650882398407e936b1cee1a6c31f83610f66211c3cf82a925524e8a9ccc2fd1cbd4dae3468e888e830b940b282a301d61d049b58e4b25ae38fa9b5c2e50e8210cc5aa936aa72b131c9c6c4cf00f54dae733930b834a3b4a953c0ed01be1c148e885171dd611642cc853b097520f642d883d0d614a9698a81190416019438292a5054e1e8c40d877302de166477591d11dda171c60252a581d6037c925c331066e3b047588df986da0be25aac76705ca059407592d708520ebc5aa8331066e398472f836d24612d56032820b254e4e923a0c76702ca1b2435e841907ae1d041d99399067a37e4151820b01d6037c032891116aa16642fa8e532496034c3ae88470f3e4c825aac91102ca0a8c10580650e0a1af43638c030b42474472a85372496034c97a875d0022211c5aa524b8e0a474415180eb01fa03d47238dc926de4c7c34f8e589bf310640b282a3045a4e645e781b1048228ca3b3c2e502ca0a8c07680eb01be1c1436486bd0d8e390c72e92d707ae3a643b38ddf0b8e3a848e885171d3e168401a859905fa3a442008c4e9bbf1c149cc841b18ad1d9e1728e5d1d1603ac0b292d71d320a8c721808b041603b406f80650e0a1d9c74882fd05f200d417f85171d42171c3b583711d2603f49c6476b8e0a32aa3b3c2e51cba03ac0b292d71d320a8c7218401184e03ac0b282e51cba4b5c74c83391d16090c3b38e9308963a5a3b3c2a31c86022c10580d901be019407e922705fe0c0c1808dd3259639e2172cdf926161d9c3b582e5075e4b2474b476ba61608bc0b292db25491d9e3838767075e10a4385822f0ed64b6c22b476b8ece0ebc07d82a3041603b407280652592392404581191bbe3a1401f825b25121d0c42b87250ed6005c0b484590b26166476c84e70989377e1518e49011603ec10580ed01be01949b18ddf1d5e08e492583370f22034c41985370a761d549838edca51301949445337a5f61eca6fcc4331bf20b9298ac0eb01be096412f9336a61708bc0b282a3045937e615183af085208bc0b2822c80ff019403f42e581f60a8c105806505ca1d9c721808b26b61dac3b8885710661d0c3af8e8b01a637e473c9289807e01da6fcc0fb01b2037c0328077007200ec6e9831d016a3a4c18c928c8fcf00ec98a476781f60a8c10593950ece391c6fc8e4126c61f9c7224df981f60a8c10580ed01d6019412d939d25120cfc40d8e590f464daa3b3c20b272a1d9c07d806526b61dac42b87431bf24c2c6ed539581f60cc49ce4df980ca082c9ad877110661e843b588570e8603ec07680eb1bf24e7403b833f000a00fc947936b855618fc34d531583aa027a947cebb26c63a3a6fcc20b01f61f9e19b939c8faf1a6c76742e585ca1c2c384822f054608143b3c06504161d9c9ad876b10ae1d0c3b888330f4203ec10580ed01d601949ce807706620cdc19f8005007e4dec155936f0c7e1a6c75d476781f60a8c10580eb273a0cc419b8e4726de3912172c70b0e1208bc151820503a2082c0328e43011604649ad876f108e1dec0dc85c724763a82151c20b01da03ac06f87050d921af4914822904420a8c3eb87e705ca0f5c3b38e991cba4bdc98a8e91265e0bf417f8031006a073428b81d11d42023c6fc843527323a4c9ca936f1066374c3aa809e9bf34bdc3b38239268e1e449b588331bf21d54995809f1ba50b96110822901da03ac06f870b0e0a1c1c9b3928105ca14dc29f853b24364c2434d86571e1239bc7758f050d3e144c975923b0a46114c1938ec70aa63bdc21a830309ae2b92940c08d0112023c6eb9239a4763ada172d3670fce1f5c1108229041601941728eb11cbe03ec94080d30eba48e44238003251d4a069b3834106663aec93bc69f1d5548e611093671cbe03ec9cf42e5a4ee1f9c3eb8229041601941728003265a059c19c928085cb49dc3f387d70416037c032870505ca07340899238a4ef088403a80fb25d203d493b8e6085cb088403a82e5274e08a417293a904164eae032925ea7530ce41978ec085cb08a4105806505ca49dc9cf80d306720cec34f8ef2a73f0194922539b9b9a4cac6fa52778356072c11080fb1b9a48ec93b8e7085cb07440d581cb0416019407a939b05ca497a9cdc0f50fce)))) (q (q (ReplayFast.packedGroup 6 0x18fc0cc82a326ce49bc1058065267a397c7338e751cde0cbc11584d50a76385c069859926e14cf6744800901da03ac34d86570c7e0a8c9b3926f0416019411182251c5a1f9c7788eeb09aa166429d873909714cd62e39308a427082c65380d30eba211c3f587051dda484c8e883af1dd6166497a532180124d9c75882a324de03b406f80650e0a00fc12e801705de116433e9344a5734ae478585351e1d4c563ac80d2a43748ec77648f3886a10045694199845e00249b382a301da03ac06f870b0e121c140cc853f0a6e14ec945921b26121a6c32b8f051e12144c91d91b325d6154c10283271dee075418184d71405066638386a3054600249b3926f041601940cc87e701a6090c3ac88570f5e4d3c99e47e7a7520ccc758424381a64a443ac88570f5e4d3c75883011d0d066696d8009045608bc9b3870b0e0e115c21483af03320cbc7574199854600249b3926f0416019406987590eba215c42387430fd61dbc479935b1c910026151820b00ca066411582230fce00247218e5d1d323a2c04580fb01a61d6442b87af04864d3c74942438d3e090a004c7e701da03ac121869b0c7e066411182a30416037c0328705001238fc07d928b262a0bf401a82590a2e1d9c0478e54a62b49bc72292f184be1d9a945c7050a6e14ec94540098fce03b407582430d3618fc0cc822304160194382808b001249c495687670a6e14ec9cb52ad81fa1a7c730527181d6037c12c825f2731002604580090fce03b407582430d3618fc10580df00ca1c1436286bd01f6198425491d124e20964002825f05fa4c2429b925ea4e31d9c15485370f36215c34f87af269e3b22925c0d3086a4bc2004c7e701da03ac121869b0c7e0664111822b0012082c03287db1cce4c5404580fb0ece329e38285370a763bb45aad1d11dd51f9e07581990456037c3f3833d24951f9e07581990456037c74c833906663a446fc8e928487066411582430fab1f5419f83411d311f56753833d1de5090e3ea8199044608ac151820b01da03ac06f80650e161c1438382431d4e396473b8ef32436022c069875d108e1e7c3f38ebb05fa00d412c85171e1e171c15383af1bbe4cd43b547e785463964045820b00ca486c069875b10b21ea43bc80ed01b2037c382840104be0bb417f9217036e06ec00185c71e1e144c28c92c3247637ba121c7d50332088c115820b00ca1c2c38287070a7e1f9c2298b5524e2022c069875d108e1fac65382431cba3a6475092ad1d25090e12187070e1608ac111845301d6037c382825904b64c5417e937b1cbe3adc956c4350b8e32aa121c53f0416019404580d30eba211c3cf875910ae1ebc383870b0456088c22982a7075e4c8495682431ce2171c6ef532181d6037c7588ec105f24b2e17f835ca55b090c21a92a51bbd090e045853f0e0a32ac12192a58b8e3b22938c7070e160664115822308a614fc151820b1c86392c71f8e47086a25641214b55833208ac11187e70a7e0a8c105808d16aa390c7258e3f1c8e10d412147e78a7e1f54151820b01da037c03287050fce072c72192a524de391498f80d30cfa474428b875d259e394c22c8463108e393c3f59270a54b0a8c10580ed01d6039406f806505fa4dbc01a82591b92022401d80d30ece1d6431f864910ae394c910c74327291f9e29f87d50332088c10580650116034c3ac88570e862d543f39289271d1f9e29f87d50416019404580d30eba211c3f58b55194e1d7c41988190eb2215c3a1874f01d6037c91092a50b8e3adc17c936f05fe1f9c6f552a58faa0664111820b01da039436286bd0bf6164c9528eb509ce4a9e32e84caa54b0a8c075870b0e121c149b79363040a2a440ea92891ba1488629f87d50416019404580d30eba211c3f58b55194e1d6c42c87f90d8a1af4254866524423a84919c5c708be19cc28352218a7e082c032808b01a61d74423879f01d6037c32492ad1d371c1475b85c71acd329e07680eb01be019438284f50a2e00d422c846305fa3acc7488bdd26112d5629f87d50416019404580d30eba211c3cf87eb0eb621643fc87a90eb2215c3a78199044608ac07680df0e0a2d548e885130a2e146422c84632476329c74d92211bd207549834e9b81163a6c6e9804103aa0282910c0650c924aa2653c0651cba39bc7358bdd8c9249c25aac08b0a7e2bb474c93151dda171c225c67d08952bb6200867518d90b9638282e51ccd1f560cc822304560a8c075870501f603f407a8e3f1cce39dc7308dcd26de48ec72f82e59ce2100433e85c718a5066600482a3041603ac0328e131c3a022c1729389033238843ea8e3d067e2bb43b380fd01ea4e2c7124aed8c8a38ea3eac0090546384c06f80ed01d606647108e1d05f24e24172808b0416019434d863f0e821d9c198836d1c491d9e91982a8833300249c48e1d05ca0a8c709808b041603b40758065066e066471e869b0c7e0aa43d1881b0ec2034c3a0c0fd0d3e38920ccc0091c3a0cdc9c482a31c261c140cc8e370b8e19f46b5444b85de1a2c282419985ca0a8c709808b041603b406f80650e0a474428b8e3508b2118c3248e310082134c25b87e90fd6216442387290eba005c069811701f637c470b81991c510b9607580df04b2097c17e8e2080131b2435e81650ece1d04004841907ae1f54172442184161082172c3b30896) (ReplayFast.packedGroup 6 0x39dc779921708020bfc0de801105d939be3828e5f246617e411a92d919551d8e3b180d285cb06bc004936705ca08943eb9335252e2bb46e84e318b8e38da6e8c5c71ba137de6fb833906763bac9c38ef29bef4d9c7588eb5270e39aa178ce6b27590b96178800926ce06bc99a82a305ca08b46fb836f06760664708926f04161c142e38e3123a239c49268e369c6306bc151800926ce49bc1058e6f249a38d2178c1b103a20a8c004936724de06640d78e110416019499a82e5045a37dc1b7833b01a61d7442387eb0eb621643d487050b8e38c48e88e711c6e074c0ea8e0b1bd60c7490e82ff05e138c62e380ed1cde3c140ea92ea9bef066400482a3045a48440d780ed01d64e1c76c42e5801206640d78e1126ce4cd4151926f0416019411587d708020ce406982e50eb621643bc9297036e000c151800926ce49bc105806501a61d8440d88350eb2215c3a181af03321ad436285c71ba20b046fb807b0c721a543348c689c231a7c9d042e580124d9c0d7933504564a5c38285c71ba2384473791d105c938460e981950312380a6e8c70524311f5e3828eeb23a2171c77641af854600249b3926f0416019494b853b035e3964722938f0676034a215c67d1dd906be38287d70856315c3eb92930a764a5c151800926ce49bc1058065045a0dbc0d780d3067638c408c8e20835f06bc3eb8e10835f1f5c949853b252e06bc71893948faf4a4c6e89297095200249b387050d7a1b1c1128eb11de6484c71685a10b323bb433e85c71a8510ae21592930a764a5c151800926ce49bc1058065275e1f5c06984a90e0a1af436385a1045a4e9c1b747d7a52637440cc82a300124d9c937820b0eb621643bc81b902321f5c71653af88564a4c29d9297054600249b3926f041601940da8e111c62034a9d6ceb106763bca718c00926ce0a8c10580ed01be0194382822d06de0cec71085990b8e379475b87710a2e20cc22c84630fda12d42698eb29c231d74423876f0eb2215c3c5929303320024151820b00ca08b49088e651c6208e4708935a9c634a4c07680df0e0a171c71b851726ea118c71852939ba214ec94b82a300124d9c937820b00ca08ac7588ef30676034c3ad88590ff2484c9498eeca4270a8c004936724de14ec10580651ba24a5c7798eb10676034c07680df0e0a145c9ba84631dcd10ae6e8929709520a8c004936724de019438286bd0d8e06c40d6842b0446089471685a11d623bcc2cc833b1a8619f4909442ba52e10ac1b7822b095200249b387050d7a1b1c2d09395274f0cec9ccce21272f16646a35395885608ac0cc8009242214ec151936724de082c03280d30eba211c3b78e29264316646f2442b83a2374429d929703320a8c004936724de082c0328eb11de6399c19d81d303aa034c7028de10eb60c7490e88591d0e0bfc39487a926410bc6151800926ce49bc17682f104ba3a3c33e842aa71f4a5c15180ed01be1c149c5851726ea118c72752339cbe074c6fd4de580ca05a26e8c2a300124d9c937853b0416019494b8e6b01a61d6c42c87f91bca4e2c6e88ebb24663ada6e8d2971bca4e2c151800926ce49bc29d820b00ca39ac069875b10b21ea4200938f05da0bfc6e8538fa52e0a8c004936724de14ec10580651cd6034c3ac88570e8606640028df709aa01ea6e8d38f252e37949c58401001206646e884d51bef0b1c7704dd1854600249b3926f0a76082c03292971cd6034c3ad88590ef21d6442b874303320364160807b000600ec01f81b71cb637dc6e853938b3212d29c7c223252e37949c584010d8e1af425485a10e0a315c62785c70b3238da9c5c00926ce0a8c9c4c1cb263e39629c1c2e51ced4dee33e8506a6ef075438285c7152139ae19c93829bcb14ec94b82a300124d9c937820b01da037c03287050a26148c91d85191bca3aec759834126ea034a6f2c53b054600249b3926f0416019419c80d326ea393c6f2840100764ddc96182231cd54dde25486bd0d8e16849558e30a6eb1d6442b874300ca4cf29a2ce4f267b01042698078a52f1a7c0cc4e758a2e3ada3ebd2111c51066600482a3041603b407580650332391c3eb8ec104563a24712869b270e046431f8ecd1d8e135429d859902d2471c25c47d78012066407680eb0fae4a5c76793870a763b1a3ebc00926ce066475583390546391c200926f041603b407580650e0a034c3ad88590ef21ea43fc87d71d8e47447648e3b270e3b3c33e82f10d16140a71dc3390802004c00a81bd09fe0bca3ebc2a300124d9c93781991d560ce4105806501a61d7442387eb01da037c3828ecd09aa1f5c25b845908be4dd23ebc0ed01d618fc32187d683330a8c004936724de082c07680eb01be01943828e890d3618fc32b933d066606641118e7501a61d7442387eb268a4dc471d92a30b323c3425d84590a2d4dc626a92b2a68b0a8c004936724de0ccc105806501a61d6c42c877901da394c75a8e35080204640de92910b8e0c0c9758f049ceb00249b382a301da037c38587050a76394c75a8f090a6e1004782851325d648ec8d9855306060c9c77b84d715a9066699e833301da03ac74480090d36195c31f819905464d9c937820b01be1c2c3828e3f1cbe39d4737840109aa4acc29a8e710a2648ec2a983271b9a0c0c56a52b380ca4aca99ece89001203b4075869b0cae)) (q (ReplayFast.packedGroup 6 0x1d8440d88351e1e0cec9d085431e0a3c3c34a86431e1939d678786c50d7a39d2718c1990b8e3c3c9d0821901163bdc7188ec69def03f407a8ec926de37aa76cd3291dd939d633292d518d50bce19d80071d420bcc7768431075e39d2179cea104be0cec045840105e60bb2763c065012a4cec17e8ea1004e00d412c8267067e3a34069803f0eb21d9c42b863f24424b5273ac065245539be5768f0e9c63038c0cc85c71e1e4e8410c808b00ca4cec17e8ea104ce0cfc74680d3007e4912215c0970a921c1421547b781fa14d49b847a787924d6c71841998f6e03bc07085c70432066404587050f4e474428985230aa630bc7378ef709ae3c22737c4d509a63bfa71dc0fd01ea376a6e6c5c70432022c03282e526123acc07a803b0a7637323d3c34f06a60d2419680651d6e3b2475080fd04be1a647868df71e0a46dc77d804109ae01ec3a188570f4e0c141764df781fa14ec32393709b9b134c9124c4789a64aca179c68505e51ede2e382190116001c0328c470a8a1a6c34f863f036a335c7768eb71d9210b407e832f08660d843d987b7108e206c3cf87612552034c750853b270e3c1266bc70519ad371e2238ec8988f171c0cc80070e0a151434d869f0c7e06d462388f319af025c215c517005210aa479c0070a8a1a7c0da881711e603c40388073263523ce764870b11e5311e2e3821901164c2417292771d7214ec07a833326e106d604a82fd004e06d2479c0911bd60c9c181889e902f3b2475b84190e161c1c08781071ce2114c6f58327060623ca215c705012e205c28941b58e16025417c82fd01e2099c21541b3800601e20ccc1b10366022c0328199036a0cb41a48355069e1d047588ca71d8203d401d8303257e027a0dac545000e1c140da80970a26145c2ab8727805203c20dac5450d3618fc34f81990b8e1c9c0da81b10366022c0038e311dda3b247868431085a03f41d78433268e39c496b9367270e3adc782832f0a764dc20ccc5c70e0a10040cc8027004600a407380e905fa39d2393c06f000e019438285c70332311c3eb8355086210b41d783c90866151466b869b23a21a7c31f8ea11d9203f41988726988f01bc0cc85c7036a06c40d9808b000e019438284a90a76311c2a28cd70e823bb407a803b012e144c28b851908b202843a98751108e2164396875b002e0ba40694cd78a8a1b1435e835508621a6c1e48660988f01bc00387050a8a002475b8eb1012e144c1aa88178aae03c20ccc5c7000e1c2c2008199266a02541a782f905fa099c1518f050a8603c434f842b820e0caa151c095069e0bf401a87050a92145a0d7c63f0ecd066620085c7036206cc045800700ca1c14254853b0332043c2a280091d6e0b9404b851301ea00ec078851901420cb495f41998a7612a42e3808b00ca1c142a280091d6e397c17280970a2603ec01d851925860ccc93b40098a8a1b1435e809526760d3c98c40078546001c07e80f50012391c6e4923b0d3e4e2a004c42b0e0a315c0cc822501d603b4004800701fa06bc2fc881708023bcc07a92eb1dda19f46f08eeb0856036438284e70c0e335c2af852d1dce135c778481781da00240d7842b26ce03943828eb5102e139c66d84c508c23acc26b8eb8902f002400393670332088c71081190856030c10580650b2617ec40b88470ede05a22fcd3870d3e3b1a215c1af033203b4004800701ea08943eb92eb0b8e37ac7829367266a100406c84e70c0e30bc2af852d1df6135c78641af83320894111800701ea00249b38705035e17e462392170855350e2cc8e3c88571b1c35e84a90b421c147168ef31bc2166491d842b1a85311e36386bd0952168438293988bf31b1c0cc86bd044612a42d08225000e03d4004936705ca17e43a0840125551d066f085c7243517e6718923b1b8d0b966eb85c7247106be36381990d7a088c25485a1044a001c07e800926ce1c143a081af0d3e4da42cc8c46835f001c07e80f50d3e376c91d92a48333001c07e80fb001239840cc92111cc9066600380fb01ea373491d800926ce397c9c1800701f64ab2003c009054603b40758705035e001c72991d1270e4e2a003c1af03320a8c004936724de082c07680eb00ca0b940038223044a37dc70880d30eb621643bc87a90ff239bc9c387051cde474476c8e3b0bf204640de84011dda19f49bd8505002a1a2c1774e3b9c7a38ec7794ed98e0a4c2475d86731ad539be71a8eb51dd638ee08c8401037917e67168e371c764dea003c00926ce001c94b80eb01da06bc6fb836f067606649088eae800f4a5c0048199035e384417282a326ce49bc105806501a617e4908822b06de0a8c004936724de082c03280d30eb621643fc82e50e0a39bc76c91d1000e004c08c937b1c6d001e76c8e6f0e0a4744151800926ce49bc105806501a61d74423876f0eb621643fc875910ae1d0c1728e291bca164c003937b1db9001e07680e500ca1164003938d09893b660d78ed89cdf00249b38eae8bf31d7c41988190eb621643fc87a90ef249bc10580ed01b21c141168e6f037606e400985f908023bac77991d126f63bb22fcc75f106620643ad88590ff23ad498485010a3217e42fe84e70abd39be10580d901be1c140e88e6f242648647758e6723a2074c0ea8eed1c0a378433e80550a0a146405b52198e0a485e2008c56a427) (q (ReplayFast.packedGroup 6 0x37fa178c00706b2112c1a282f10a663a942fc93a09d4b0d1425482e50d3e4ae2178c21908960d149b3807106b202940d580070e161c2438282f12526111c216843108660ebc1e48ea50bf20dbc94b811105ca03c404889b5040a19f44418e7103aa37aa94bc0071cbe3884088811901e24d1c04881d51bad3a9604580650ff2384419d80d30eba211c3b785431d494a4e178844b068a4d9c03880a5000e3c2c93d4ec7902e04441728ec701e149ee3828111138203c2785c7f924323a3e2a18eea9c2315142a18f0a8ff3150c75a42f188960d14052800705e210c41e4869f06de384425486bd0d8e16843fc4e1185e2112c003834508620f249b380a50116019471082e5067638dc0698e1124ee1d6a3fcc705272d0bc6225834526ce0294045800700ca1a7c1784741822203c2178c2f101a61d6c42c87f90e823ac440b82e51c223bb23a0c08b00ca034c3ad88590f521de405287050e82100462981bd00223a3a3a0c44b068a4d9c05280070e0a1d041728d6b0ce63ada763c9b11dd93a969ad8e349c23117c9bd4c518b3205a2225c44b068e001c1c44b55800e0d1c2168441088e3992595d27b01a5112e05280070e0a3844088844b0a661a7c99989af16a9112e70881111d320294045800700ca1c1410c8ea50d3e1f5440b80d30eb621643d487f9135e3bac03991d11dda26c407883431d62097c22549b18e0a02549d189b4935f205c74c87050d8a1af425486490cca26bc4d88d6518a203c41a18eb106ca0b9c5954ea59c223a6404580650a82150c2a28eed1dd61f5440b845f0c92034c3ae88470fd612dc26a8ef09c23384405280070e0a3a94763811118ae26f44e080f108024dca763c21701160194752869f0faa034c3af883310323b1c03982170d3e029436286bd0bf6164c94984cf254d4a4e052870509ce336a763c7d5014a001c38286c50d7a1994922928f0eb621643d480a501161c143a0840104be3a3c6294ea58a8a1f54752854324393a9605287050d8a1af425486651d8e3a9c6b386431d493b1e05287051d8e4a3e3248d669d8f085c045806501a6029438287410a823b1c20092838cf6314a93bc8590ff1493604a834301e1144e04b8512836706cc0de52458e0a315c4de84011d6a48ce1a19232a4730194069875910ae1d0c03d80050ecd48ce04a82f924430dcc078521d81de038c052870518ae10046fc8eb4a43706341e752139d2206646e952119bc206647584f0d81a649f40b44f0989524c6a781c6c50d7a0cb498c4eff868e0b9277dc7051def025c28b47b58f6a03c2779c335067e3a4a76cc071068a03c2759cebb033237ba623c6c50d7a311a747c68505d937ce1a9842a9b9b0d4c9c341af80ca06ba66bd2d525e1311e1a4931897bb4b2c17d42f380ca0bca3a0c75910ae1d0c944928e8e4f0ecc9ce469586660cf47494357869e06d2179c6490ecd06661a1936e814b066474482f3014a001c1a282e4814b029417981990e4e0d5c5ee80f50e820d1c34a4bdd83320bcc052872706ae025c38280ef0a2e118c22c832d27420864045806501a61d7442387eb264e066440b80650fae3a645ee8ee686af0b8420c836706ad0b9604b870505c91c9e17980070a82335a172c54102221c9c28b40a58e0a0bcc8e88199000e1af436380a505ca4d9c99a8eb106a210c42168e89075e0f2421984471c42168472f81190b324d1c0d88c4e85cb0664052881705e6025c9d0821901161c141728dcd01de0cb41a683430a2e1f5c74c8ec108c6192407e8c471dcd373617282f30e0a025c747481786de3bca172c0a50e0a0bcc8e881992742086404580651d763a44758833f102e3b6495b82e4902f066475d8e91067e0bcc04b870501de145c2318dcc85cb1dbc0038431075e48bc71093131d5d0296179809703324e8410c808b00ca1c1440b80ef065a145c23180a526ce0d1499a8eb31d56010426980fd2449029617980970e0a205c0778517006a0cb4172834305f6029434ad23b1c75029617f81990d7a1c1417991d1012e145c23185132742086404581ab00ca1c2c38486c701a61d6442b87430d2a48ec052855518c217b462785a1031e06241028df314890296045806501a61d6442b874f012e1c142898519036202949838dd30c921e9a34ac0651e164cf478142e583323aec34a80f505c9205e17981992742086404580650e0a3b6440b9367266a39ac06991b326ea3aca76cc097000e03cc07a82e505fa009c9414817833210643ea870505e6025c9d0821901160194069875910ae1d3c40b86951d1f0bf401a8e6f8a82145a718c03b01451a560cc93a10116086420c87d500ca034c3b0881b106a4cd474886490d29205e04b808b0e0a3aec17c82fd05fe00d413385151d1e1464293803f014637ba179c5c705e63b642e388171d6e0664737481783324e84045821905e60cb403285c706863b2407e80e126763a8478787a70c8a3c323d3c0d30ec2206c41a869485e706642e38f0f27420864045800700ca38c475b833b1dee205c7768431075e371c069875b0eba216442387a90ede1e7c3d382f29b8f03ec07e8dc71ce1205e75b8401127224d40788111102d3bde0cc85c71e1e38c475b833b2742086404580651dee034c07d80fd1ce23b242238eed0802150c782934d1e1a190c6354ef78332171c7188eb71d8f) (ReplayFast.packedGroup 6 0x1c1410f87f909ea025c28b803308b2118c9078e4f1cb24b3c269853d096e27ac3f588470eba034c07a923b1b911fe635e869f0d8a12a433287d5021a00240e580070d921b1c95c87f9245204141eb85a1068623cc04689e90cfa4b546188e3693d31c140498007039e044c914821f1c7a350c75383b325ea26ce07d80f513651fe635e86c50952199400480071cb2390c17981110c9202541a189e901e1041638587090e0a0412179c0092711043600481cb000e03bc1799367021a1fe4708410d81de03a434f936705ca48a438280e3000e073c018810d0d8a1af4254865a9bdb38849a38e5e85cb00240e580071cb20b9498f42f3801203bc07181cb000e1c141798e111bda073c01882fd0ff31fe433e82e50a863c126f6c5431ca50bce077800705ca0bca618c5991aa90bce004821f0d3e1f5407780e30396001c38286c90d7a0bcc91481cf07ae00c408982fd186203ec07a88f3136619f473892691bd523ce35e86c50952199449288f285e714cc07780e30012072c72c8e431caa4c7c047819905fa372412c80f505e537a61d99278986314cc00481cb00ca30c404680d30eba211c3b78d650cfa3a845aa8e369acb019471e8b551d4d30c629980ef01c601940d98e911c42023c1d980d324fa4c0a5edc21b1c7a38dc5bbc67d1c412d561d98166936739dc9348dee924b3aec3248e9091e73a4471087b5876630522fcc3771db1043636486bd057e0b1c1e84105812649240e78025024603c4082810d0411110e92c87428857002400387051c963ac4052c093014906ce00480070e0a395475b80a5a53e073a004c007001203cc07d80fd014a06cc71d8e6101223a24178c3550a8a110c3da41b3814a002407d8b54814b002407e80a505e23c441788007014a06cc38286c50d7a17e4038834505ca10ac40b8ec71dda150c747867d1de2196c3218d648bf30bc400380a5001203d40d980f30e0a10ac6f08817012248ec776867d136613dc2a1844a89ef3a6440b87050d8a1af43328eeb0c923592215c705014a485c178c0a5001203f40d9870505e238ec7678eab01224cec749842b2532359a215c00901fa0bc40d98e3b01223aac99d86c50d7a1972178c007014a002407a81b30d8a1af4759921105e201c49b3834505ca49ec2a18f0b1d72196c3218e9a85e3002407a921303663acc00380a501e61c14178842b248a01cc4e0844b86ce03c2215c7050d8a1af425486490cca359a178c0a503661c1436286bd0a861994947921c83671a7c00480fd014a3b04385870717b6001c2a2869f001203f40d98ec10802029438280f31c76024449280f106a603ec73086c90d7a17e2004c2f11d1213dc004853305e2001c1aa842d08621a6c21983af11e610ac15c80d116ee112c7454b778a6e3b22479c355000e0bb421585371d6d13de00484f727411de621a8c1e89ef1de40048533000e2ddc0388dcd06a610ac27b8eeb0a6a3bb227bc533000e10ac0528705080223cc629892709ee03c42ab8c3096ef002465380a505e21c2c3838b7717b7473c3b54b778d921af4991476b9bbe1daa3bcc0090ef24e823d4c4350ed51de600482f1000e0bb429d853726110bb6299835683670d5c755400985e23a240048355000e06cc176832f085a10cc045806504324bca395c35508620ebc2168433089701945ed42ed800e00241aa8431075e0bc403285450856112c75c82ed270e0f2475a84d5245d0bb60d9800705e200241aa854508961a6c31f842b1d6e10c41d7808b03560194748928d16561cac939400996ee0864045806503660bc400493670fce034c3ad88590f521de41a98ecd05da151434d8dcd0c7e3bac9b88ef085db0d4c03880a50116001c3828401124e06f400882ed06061514215869b01e223cc31f81071bda37343db8de89d9b0d4c9b385450d36373431f8eb526e23ae273cc0031ba7019403b400980122dde1788e8880130864178808b00ca00246e993a901a61d6442b87431cf23bac74c825f035e46dc7738b771de139e605292189ba7151417880071ba60d5c7584dd3843215140d982f1014a022c03286c90d7a0ccc069875910ae1ebc9528361269e377c72f85f9a4360f5a004c00905e24ea40d980a50116019438280d30eb621643bc87a90bf23a642008927037a06ec00881d105da0bfc18183011ba64b3473c45f98eba211c3cf875910ae1ebc032922b25520ebc32383611bbe3bc2004c4a9036615140048f031d62085c94b84d51d7106ce17881b31d11112e1a681b4836706cc178808b000e01942a28355036a10c434d8eab075e18fc22585f91d260cdc950444b800e0d542a2869b08621b1435e84a90cc20ef475f41b385e23a241788ec1042e1514225936706a617e475581b309aa3b32225c2f10a8a3b0410b80a50116001c03287050d2a034c3ad88590ef2112c94a83571d564da4941444b85e23b0410b80a5011612a40049369037a045c08c844aa55710041d98bc6a52b1c1494a52a5800e0d5a0d9c08b00ca0bc49d480d30eb621643bc875910ae1d0c17080a526d206ca94bc08b00ca034c3ae88470f3e1d6c42c87790eb2215c3d78743014a3a44758807b000600140de82a708360d82949c5991c4948be2548eb71c42117c91785990eea1fc425a4f11a4323b02779c7d51de63c42752d28d066e3a4a225ce250312))))) (q (q (q (ReplayFast.packedGroup 6 0x1c0e7811324920744086930f06a210c41e483af085a10cc9b3807100ca111c0828ded01ba14cc046925101a637d401e939e8f9704341ab87b1800e1e7e1a88431077a00247244357821a1b2435e83570c1e48a44f4935526fe11041e9460f81fa03ec0868009268638fa1abc10d000e1c1436486bd06ae0cb4216843108660ebc3078093245249240e792d707a60744018811308820bf47528dec8c1f0434003832d085a002472183310f96391a1abc1af1d12183c299870506ae024c00381cf004a4924086930f06aa3a3a307c10d06ae4ca4215c7050126001c0e78113006249240e89229021a0194216843125ae0bf421983af1bda023406987590eba215c423878b0ede08e40b38e1686af06bc0048e471caa390c29b80091caa023c086800700ca034c307875d05e6391442383550f3e4b4421841af821a002400386c90d7a0d1c216843108821ec41e9410d8012001c38281af1c96024c0e78033085600240d787db1c9604344f4932d0396023c1ab8e9926ce3ac4172867d102e1f9c10e93aa8fcf14cc29a8dcd1dd50d5e00481af0fb6087408681af1d82002472587050126001c0e781231c0a27a497c874310ae1d64198808f00ca4e120d7c10d000e06bc1ab936705ca37cc10f870523a2025c00480070fd61f9c72947eb8e0a025c00389b30fce00240328e471c2649bc72c80fd0a7a034c3ae88470fd6150477d845908c6393c26993929367002403292291c8e49bc72c80fd0a7a034c3ac88570e86150477d846326890d5e10f810d0d2a1c140d791d109ea00241ab92951ca63a7c07e92291cbd0d5e08681af0e0a025c00383570fcf073c0198e6e86af1a5403d84f50012019472c8e471c864b3c29e80fd0a823bec2318e4f09a648e439b800d055101ee38291d10012001c032854905463bec0198463241e393c7238e531c86391402084d301fa01ec3a188570f364aa43238e56835f00240e581af06ae4d9c179922917b606bc1ab936705e61c140498007039e048c08689e91cd601943f38e0b1d6e00f4046939f2742034a3f3c1af06ae4d9c17987050126001c0e78123021a27a47358065011e4e1400481cb26ce01943ac88570e861f9c33e92dd1bf51f9e3ac88570e8601949234357843e04340d783570faa1f9c4f492291be206bc3ea810d06ae1f9c5bb8537265e023c3828093000e073c08989e924520194069875d108e1dbc5aa808f13652d560328e2516aa3a4a5bbc7050126001c0e78113245230c46b247e7801239641798e471caa394c0478539043e03f403280d30eb2215c3a187af01fa02543f3803117b91f9e03980950012019494480771c8200e40208267006e11847274357835e043400481cb06ae4d9c179922913d22f6c73587e6933710d411c47e785e61c140498007039e044c91484a9257200240e580650fce023c069875d108e1dbc99087f996ee38f23f3c0651d6e38dc04685991e190d5e10f81af0faa04341ab8093245227a43828007039e044c25492b900ca266c069875d108e1dbc62881af021a1f541ab922913361c140498007039e044c36486bd07ae27a425492b90fce1fe499789b385fe26ca4cdc6c70d7a12a42d086c50cca023c7878e3725aa16644cd49b380ca4a423fccec927023894949808f25e91f9e1ab922913d212a495c80650ff223cc4d9808d19ad0d5e25492b90012396472a8e43043e192404780091c8e03f49b88e56835f002400387050a8a1f9c0d7807106a6373472980932492073c07881231c7506be10f810d0a8a0d5c0498007249227a438281cf004a048c759834f0d2a01940d78e9125ee0234745925e835f04342a287e706ae024c9148007249227a438281cf004a048c759834f00661a547088e5f1d7206bc6a14eb989ce131a0d7c25f011a14dc0d74eb3800e3a3e71d80f09cbf1c9c71a4e3b8e161c2471d4e118e4e38821abc0091caa002400383571c8a19ec0e547e78a8a001c38587090e0a1f9c0499249039e00940918e1106a603c471dc10f020e0822708c5450fce48a410f810d13d21a54784834f0ff237c67508d438e4e38da4f4c00701f603f494e8e3a8ff3117c29a808f0d2a1c140498007039e044c914806501a61d643ad875d10ae216442387430e521dbc3cf87f913d231466288e1c93d31c140498007039e048c089922900ca097c00b803d1be20ecc91547f98e0a024c00381cf024637ec97c8e908fcf151408680091c8e3954199808f0fce0d4c34d863f1cae087c3db47e7821a002472380091c86023c199821f1bee395a172d3a90fce3aaa086c0090396001c382869f021a392c40b8093039e00cc172867d085739bc77642e5821a10ac1a18eb0821b1a7c003810d0ff24d9c1a2810505c91fe60868009000e1c143fc89e9012e474428b8e530066073a4f4c7f90d3e1f5408680070d921af44f49229020a0f5c6a14d6580ca38f475d8ea704360ecc91b8d649b931e849154d43868648a400481cb043e26cc61893091d4238dc1d98bcf05ce0d945684c318e0a024c00381cf022648a400481cb00ca023c29c867d1d2238841d981670ee220cc3af80d301f603d472f92691bad26ce10f87050126001c0e781132452019475d8d65011a4e843b888330ebe26cc06949e98012001c72982f300e648ca3fcc6bd0d3e1b1425486650faa0434004800700ca) (ReplayFast.packedGroup 6 0x5fa28bc007237510860049367000e36941658eae85e7002416482f286df088c0784357806a1292179c007058e36b2176cdaf05963b4a121c173025d06d607f80f71bb501ee2a58dcc8013002403d8007034636520c8c09523510026004807b1c96390c34a8e471c7e03fc72a808f042201a4945924a80f701ec985807b00123bb47448ed303223a620d9c34f0d350646733820d000e36bc04585370a8a06cc1a781b5032208b20d9c0071b5e3b0407f806906620b44121417f86022b6a03dc00900f63a22084c0690551041604a870b24ba0be203dc0090e1601ec04a834f05f20bf40138267065604140819317001201ec04a834f05fa041412c86950d921af407682230d360f5c31f81a30446001c6d0931d1b2601a46ef82a907661082082c07b069e025417e825905f20bfc0048695042e022c0828ea11d9239c4034843501fe489c9b582ec820b002403d8095069e0be417e82ff020a03b434d87070e16114c01a80270d2a085c04586c50d7a08b4084817f0cc205e48d8417f8a6e06ca084c035004e001c36286bd1b52171c330876b02fe46c2082c70b012a0d3c17c82fd04ce0cac01382ff05da1a5410b808b021204140d9c0071b4236649748069086a489a084c0071b520416080931680f7002403d8105000e068c6dc41059d6e1004764870b0e0e114c7388435184d01ee00481b3020a068c004800702124c740c6807a820b001c0828da4849f1d7c06941b38e0e1c2c004845303661b2435e85c700f61dac0c883d68367001c3828da51b52366498e84010ef104162e381a100f71c2c36486bd0e0e0f3c227876a8013002406f80eb00f61a7c6fc938880f7041403d80071b720b4c76e407b8d921af417983d70d3e01ec254800901d6037c36281b305fa00d4127865d2369093e00387051b42364c98e83b3180906ce1278e911c420ecc0d942f38d3e01ec004822305e613a407680e50d8a1af40bc92a685e7001c3858709263a366490c8da5033208149bb8d8a80f701ec082c007021901ee35e800901da311c36286650d9204147508f0f25aa01ec0768c471e1e4b5435e86c50cca1c2c3848705044639d46b3840103623adc55081990409041636486bd06ae0f5c00480ed188e03ac06f824f020a0bcc17c43578d7a00240768c470e161b24383822306ae0b4c1e784510b8e1daa03dc3d70f6a38da004c07b000e002203dc07b012a0d0c17e802709ee01ec170836f24224d8c74380451d3201a434f9333102e3bb4045809506860bf412c8eeb08be192428b8e2d0232005c39488590fd24a8a28bc007032636ba1b7c07b012a0d0c17e802706de13de088842b8a8603c21b7c6c90d7a0dbc1eb869f0d8a19942158ea11c6e3c3c96a87b4885701ec04a834305f21af41b786c907ae0bce2e382f286df1a7c0c983578d7a1b1433280070e0a36846df8db5263a4a3a179c3690ed506be95f80a280f7001c03d869f271206bc08686c90d7a0f5c20082f31d4238dc1d98bce85e7100436486bd07ae1c1417985c718a61fe433e83b31d4d0bce20087050b8e2f1a086c10d1b5d06be34f93890d921af403d83d71d623adc7488e21076606bc25481b285e339f412d82a683671c1499a8c04835f3aec36286bd1d6a19944928673182104361698ed282131b2435e83d7000e1c146d08d931b5e4c74955407b821a1a7c9c481af0316043434f938903660bc425481af021201bc38282f31dda399c3eb8817136219f407892bb00f62a340ea8de085e74e2457684010952042403787051cee374449380f1257601ec51d81d51bdd0bc60d7810905e23bb477585c7135d0bc635e86c50cca04240378401049e3a847828f0f0c9224ac225424f8b8e48620d9c10d0d3e150c0d98eed080239d20d9c5c7243213dc33e8816835f001c3828daf1b7236fc200867d263a314a086c0071b4a0b4c75741058d8a1af475a8665124a3a6a03dc10925760d8c95e40099b2a0b4c7244007821a47ac004810d00f6001c1a8843107924a6c082407b80f6043422381b280f704343d88009821a001c3828009012e01ec91481cf0066145c077824e80f701ec004c009035e3a24086922906aa093e96b81b3a452041410e82131c2d00260d78105017e03340868009000e01947218e4703660254918834d05fa0bfc216843104b2472a0d9c009020a02fc066810d000e0bcc3958e44820b001c0d982f1049e04146f98e88820b04340d982f1049e001c1a8843107920ebc216843326ce025c382844706ae49240e787e7020a074408985491bda0cec1b74357800e06cc08682f10f3e093a178c10d000e183c77f89e8849f06cc04b80070e0a06bc12781cf0066145c07785330a923bcc215424f836601ee0d780091c86391c198807b1d1106ce08680090396001c382835726ce0d44216843108660ebc1e481b31b8e183c0499249039e27a40e88113088e1a7c6f6867d06dd06ce0868357000e0d4421883bd085a4d9c385870703661f2404992490f963a2422b824f05e11f2e3e48007021a10c403a844726911f2600482f31c8a0cbc34f8e46836704341ab800706a210c41de842d00e2019438587050e0e1f2c0499249039e044c3f38457049e03c429987c901a6023404781b28f930434003835108620ebc032875d108e1dbc0b3810d000e0d4421883bd00121f223f3c7050126)) (q (ReplayFast.packedGroup 6 0x1f8c3c44761904a208a3afc82510151d7641287f48eb720943c34759907220aa3abc8390fe518f642e863c8ea3217441447478fb220da39ac7d910391cc640d88348e5b206c416472990361e62392c83310311c2641987908c73216431c470790b21f92381c8590f291ac642286b08d6b210c358469590821ac231ec83b0d61005e39880168c771cb400b46398e52005a31bc725002d01de07d806500ed183e1a682fc8baf04640339260836f08340db45d5812a476217ac09505e90c5e04a83168ba701cc8d8450f812e143a05ec091017902e604880b88ba31b5431c43a98db20ea21d5c6d90755173e03891a48a23025c2884515812e145215fc071057d0bf604a82fc85ef025417b42f9812a0be22c8c095234d0bee04a82fa8a931c142e845178e0a174a27fc7050ba913f638285ce898f01cc263418180de060205bc091016d02d604880b48177024405d44fb8daa18f2266c6d50c75132e36b8590874f1b641d343ad8db20eb21d2c6d9074913263698702898b024c8d041c9812607220e3c093038d073604981cc88ab1c142eb445180e61322226c07309950e2603984c4809f13d4027435f88d24702178c071232d0bb60038db885cb001c6da42a9800e36a211fc0071b2508060038dbc83ff0d5498b4077a6c201da0dbc08b022e074c0db41cf8e8e211c3d98360839703f497c41b584021c5c0ff41a1834207540e98fe8834340540eb906e82ff0ccc07f817e8333085c03483b326b505fe21a835e821b01cc26641058e1e1c5c22740d388aa1c44226404f8012013c1ba842880f71f64400404f80120d1c35e86c9009e0f4c1158388809f4b6c004404590ae1dda004c0451dba00240228ed280130024086804f03461142027c0451da60024086804505e6023c0d586c90d7a48a41e881cb0e0e1c2c227876b09fa013c9b382c505ca01ec1728ebf1cca086c03380ff086a49b4913407b811e48a470b8e250a2e10d403d404f801206ac36486bd245201141e881cb0e0e0434385844f0ed613f4179808f012606641768695020a013c075820b02fe3afc0ce8e6524b603fc21a922701a62f043ae82e7108e37ec3b7842082ff48a470b8e2501fe4e42027d2290356072c178804f01261c2c38486b50e0a1b243629249039e00c40918209074e02cc150852d0c6d011608680092452001c0bf8db91dda3b2471b82cb05a21a540338ea11d1a0ecc12d82a70f46206c3ab81a1044249a49248deb03a2022407c830b008a027a0d0c009021a05fc0038db905963a841688e8d04b63bb434a92291c6e019c1d982a70f36215c3d786c90d7a0f5c76481ab03961c2c38384531ce203fc21a8bc106b60b9c17f932f1d6d05fe11f82cb05a206849148199047e023c0d581050fb63a647338ec11de23a1c107833101fe096c0bf920f01d603b465387670c7e191434d881682ff096c198808f0356072c019811302463814024817f0ece0aa427d872a82ff18fc32391b51dd50416383870b08a648a40cc86c90d7a0f5c11f808f0356072c34a876b09fa13fc27c85170436183c07580d9020a398472e8e5b076649c49d287a310361d8439a80d301f24e6c08a817e820b086c34a922903320414995854901fe10d406992270eb20bfc42b92bd0f16074411c4105836a04143a8843525be489a3a8cddb1d023aac1838045035d183e91481990d2a145c0498705039e044c091860f1cba396c6fa83b304b60124153872b802e4c943d1460f8e0a024c0e781232492074410d8695245206642a480ff086a493a2a4c1991d2637fc740938104b6490c2104517a452385c7128e19042203fc21a922705fe0c049978e20847f023c0d581cb2452001c38587071b5e36a46c984510666019c10d845325d2366411f8435265e0bfc91384fd0f51114604782212492078c0e892692452001c6d48d932602362c6c7833300ce086c0218451013e1d4442c875b2709114600382ff06064cbc6d2407ba6ce01ac4a58e3500f61fe211fc08f2452001c6d492e91b263664033821b086a11446c781150a6e034c3ac875d10ae211c3c5876f047e059c0b483af0bda1daa228c0071b4a36a4385932b1b160c9c181867b1685108608a8166821b001c08682c7059236b20bfc049002d0436004810d01261c1411081cf00624d2c0d581cb02fe068c179417f85a605fa176c2ed1c510bce0038dac82ff001c6dc8da50cfa1a7c6df410d800e0434004817f06da4cba178c2f30ed505fe35a8707001248a436486bd07ae05fc16987030d8a1a7c32e870b059e11443ea819d010a3b7491481990356072c38587090d6a1b1c3fc842104360bb474b85550a2e082429685910b86164c0b6877110661e8491582f08a2f086c914819901261c140e692ff00661dc48da88331b92145a027c04f01261c2c384870525c5145e4798eb488431dac3fc84f917ea0ecc748867d1d4d0bce27c8e2917ea0bb61d98e968333019c0348e1c82ff06ac0e59229000e1c146d08db91b32364c034833d011e08441d9869f1b7e14e433e8da5265e4d8c0cc82ff1b3a362c07b8045035e13e46024009800e00240bf8d95059639220bfc009000e0bb400493670e160bcc210817f05960b141918edd08021c1475f85c715b60c04742417f88421004179800926ce001c28b817f058636b20bfc0071b521c2c3828d9d0646) (q (ReplayFast.packedGroup 6 0x60c47a871701220254752889d064e0ca41ac8275086e1f743dd9339051a231a0c1c8990e2e3ac449c8165012202541c186e1030621cc1db87c50f221f343ef9199086e0d64182832710d1060e06f80e1084e3ac449c802b0302035404b80911d4e060c5bb82571202061c755809321a9240604880931107240475741838306220a753c6e10706059475b48999d62226449c8189032a3a9c0c78ebe9d4f00ac06f81811d6a27024a1c6e11d752406753906903ae403a441c9391d62220c48086e10706059407080df0122109c4a1841b1d660edc75384050f9a1f12757ceaf217d3b0637083831d753afe0d88091012642f47fe81d920b53aee1db86fd0e7e215275cc2cf08ad3ade0d8840523c61f3a6fcc6d91bf13a9634289088307060c0c38eb11202220c75289429d6b025c049857109fd3ace3708383083647b2758c091012606240c781b49c8f10347234eafa0ba07647ff4ea783a607547f14ea581223a9c7528eaba06a075487c4ea781264354752c41b12713a8691181669d3f016405c430f8f760c3c1cf426f84de09c43684e9b9c52105405b463780d2096c31b4e998a72117c32484ba9d2704647304e918a223bdc2ee8e369d1f023c29b87869d1b0cf410f92b49d1703e407f8f189d0f08a40e34e85844a03c2740c54b089939f681d8043210525ce3ee87df0f7621348cd495d9cfa257423e89729cfb120423c89629cef36fc8cf4e758b8e1402738c657057d39be3be8755014139ae04a834d01e1399e08a81191fa9399631c87449cc3019c7864e5f84ba0c1c9a84e5d8c3a1bc43684e5b8a7a190c25b4e57844e04a40c04e318a8e38c2727c38b08260e9a725c229069a109a2d4c5a30b52127a724c5eb01660822723c36908ad39060a883a69c7f0a341d24e3d8e3a1c6271dc5e10e3138de2b885489c6b048c0e34e2d8da638b2718c469098d129e059832a893b127401084a69c5b1c6c38c4e29820e02e2712c0590a523886231849e9c3b20341bd876f0731386636684cc9c2f0e1c2bf4e138ad6132a708c29b0755382e0bd8e058de616826ffc6f307a137ee39083750d45119636585d123ae017c232849e9bf3102c38c4df787160ea26fac495099937ce3e791df03c937c6379817b07a137be38f87189bdb186c01b48bf8e4222fa6f2c34d0859208640f8821070e21342c086a70df905760ae84ca9bc3186c30c80369bbf160409882091bb708bc2ff4dd18ad613f26e6c6d50e3137261b292209b8f1b7c37e8dbfa68210e26dec15f0755077e09d81de9b730df42044db584ce0bda6d7c369089d36b604580891b5308d40ee4da58aca17226d0c34d2661367603487ef256248d495a800d0211366604785390f0d02a62f580a9081e03c404882049b2b177427f469588c213941c4464d8c9a1d6434a4d9380b202da6c7c219043e087484c4d8b88be13546234d6580ce16643d191c702dd350e935874e99af076404f4ca7808203f426b8078835f03e428e8047035d314602084d3188f12dc618c44300f1309e02680b697bb15c427e4bdb844e04a40e34857813e215c11d4bcf886a084403b4bc784360ecc0b34b778ae2176427e4b55838e487c09684fc83ef07dc38c4b2b807607540504aed8bd21c62394c46d08d61b420ccc3b303324904153427d84fa1ca43b94adba482059a546c7d9093d28ee2a184c693d3139c1c449b38bda08ea4d8c6bf099126be1c583a4929701bc11580f092574d7405044418882109a492d26b24a51cbe39792c486df01bc1b746a18d421c62479c0f50076374a42ec0ef0abd1e2612e82ef0f1209fa42dc45b096907fe115806f03fd216611d80a110af4b4c3c643cb8fb2128a1e3c3cb078e1b42427c3310c8a1a42423c7690ea521164608140908749041564841a5fa08ea201c37d080520fe2a18388907705a48e280169073150c2af48378e86072a41ac10703fa14bc05b483388c2127a416c3310c8a4734084482b8b3205ba414c78724a520960b4937d03711a4e398869290470ebc213481d8a96206e23084c6903318f43dc481786aa202e2a580f090030d5421647f986aa10ba3fbd26b0bad1fd608c820d0ea61d5493f870902ce08e41d787f38866109a3f5c7530fcf4bec6e947e5820e14b405c47e388c2128a3f0d2af0e951f6e9118dd28fb3119c23286d08faf374c91185d68fab0cbc180825d25c20bba3c4c7890f551f4e087855e87ab03e4943809e879b0f3436183d4835f02240d7476780d21d9a3e5c06916551f2607b92c28f6f023c3db47c7866237da39bc06b0e6d1f0610792668f6b02349ac47b186664d3a3d4c08f26f51e8e29b92a28f3f02249af4421841e108227bc07309ed1e6e1078de48f3302247184797800e4c7203ec06500f901e60328078854f01a415340a38112028a177c08d05dd06e604581b8837b022c0de44b780d612da04fc089013d140e0478502896b01ac25a44bb80d612ea25cc06b097106ee04581ba855701a415542af80d20aba156c069055905be033816e82d3019c0b4416b80ce05aa0b6c06702d9059e03381668a03023c2804505811e1412050c0890141141e04785068f2b213c41f4791909e1f1a3c1c85b0f0518ee423863a8f13211c3cb4769908e1da23c3c857262918de42b86368ef3215c3fb47778fc61f823b8c7e30fa51dbe3f187c08ed7) (ReplayFast.packedGroup 6 0x874291908b0a6e162c295858709fa16ec24a84730cc626b44db866d0dfe1d7426c466380e6171c8d290608b1701cc07480d70abe067c2968fe70a46422c014801909460ff403680731e7603d401d808900de414c038907301d2035c2af851900c6170c2c990951cf241f434f908d211e191433189c483c7133c4b8847300e601c4036802900320bcc2c59237093e128c29181e32102236471a91c691b301b4039917300e2435c28b85c7130a0b6c13a82950b0a236479bc80d0ede0e7a0f1c4cf246e162c0368fd11e6e01b40148019093e148c7d9852d0a3225c47da845f00da01bc7a6821d00e23e3c29d82f301ca018c01286470f461fa493b85010b8a171c7b18e3503921a840f18fa51d1641a27e8c53b099e00a400c9237093e14b4291807100de018c26a9179215a44b481d808f043a166407a8fd11cf2457a7e8c071225a01bc85680290032127c291917900c61a7c8bd833f1fa23a6291bc06d00e6163479b908109aa420a2c5c4cf005200642c5852b093d48ce36786c30b4148be39e857ea45708d42ff48658a76018c10e859910ca39e607e83310f0e39843a18e78a453097c3b35227866e4b12910c5e3093d3da60e38f68a43b035c00c8e9b0e31261e982810892e300a400c86d70daa128a027c04f05d925764ae897108f6261a3b2c76503c93ebe7da84d11f5d486e42587bb23d148662da849ea42f098c130863ca4271be431e8848a4231cf437c4fd18fda4ac48e292b5001605a27e3cfd109a23f1a8f6c6170ba12746335866d13a11d763ae885292a3223c11a8950a3c736643a14727867a1c9a4a3c7bb073d198e0478073211a01bc829807120e6018c346833f0c8a14e432f8dfb034a251c8368235041e4b0232fc6630d7e197a8ecc03b24bd473e8e784d709a645d28e7d16f09aa45c28e5c00f0975471e35082dc9c6b039471a51c18fce1fea423c1d9108d46ee0e390c3a376430c0eb9012a37707640e99002a36b00f408a87db0f3542563779094a3631c848ed51a984b64192339c6730d21469e22f85009d27085474951a581ca009490651a182c606a28cdc1ed038d275e21e842e917322e4471827913ad465e3dd8398915f22bc37f4f339eb63ccc78981d51e613d6e8cb8f1903ae3d6a8cbc1d903a63c5a423c0a1108e050288bce6500f1311e00a8005188d22ae11781a887cb1bb41f288aa98a3116c62850d5855e49040b750bf8e0a03a406b91e70abd42ee34f82dca1731ba48f84e49882a3922478c435076623c284cc07100de0e2c1e9509580e601c4837c6170cc141a61988d9ca0cb0cc43b347378e6e042210bc215042e47b2139c6cb0d9e09ca82ec25b20b30cfc084505781ba036c34d4731822e075c0dc46918a061a4439887fea0a3171c0de5031842a04640b7501b88e21b4280ac337055d2f7610d816e8a1717742858bdca01f085408c81d3104940266df86fe9c6b07ac71a4fef900e1f7a788c6dd0df13c3e0bd86f30b5e3c2a75bc6a70d523ada786c3dd1c9d3c2e2b884fd1c621682784c2251cd53c1630b91d69c4317448eb805f1c413c0e1c7814f0755121e2438493006d3bfe7c7912709a644a2778d11d225619f489749c7938e008a769c091012a0a6c19449c7812202541b4828d0649227e14683ac84a3453481d830322bd008e0118ed3113d008e4e385bf138e094401183f7117a224c2aa897b013a3bc4779c2e713e13bc604880952049271e01189c71d9f22f4760c68513e13afe34489da9d4b0c2c81249c787ee1c744e384c90dd626a24e3c9c7139f27042f689ce9b170fdc45549c78e3a0fdc35a84c891571c7426446b5812e024c36084548cef095422b40238cee1a1401189c70cee1554767430f8d6a1d7c2bf40238cee0c3c4398023045e22ac054c7610bfd008e07180e101be008c04980a913ab1a2c75f430f861e19dc344809701221a2c3428ebf13aa26242f384950a610c3e33b83f71d820c3c342868913a90c3e455875f0af60744048802b0036362c1cb813b02c6160435386fd1fc20c3c4254d8b8daa1a2c3e28ebf0e42102c8dc852b0e3122ae429919f1d4919de1fb889d115619da453c2950ba119de45483830dc2025c04a86fd1096362c4538ef1107a22dc33b867922953bc604b80930ac215946ca88ac915f212c3dd81e491573a9c45685b50b4e22bc2f688aa9ddb362c4534eeb8eca0e6a6c5c683116d23d66c58901080223d2773c29106490946207809101260942769c685125923d6048809311ea2402767c68b12ed3b36183830120613b2642587bb26713b1e80d8303222d362e04a8d8b1d8e07540eb90649d8f362c04880951fba074c8044ec181c2037c04b8431001109462f2825104093afe34289769d7715942c04ea7812e024c2ed8ea69d6f1604759c39b1d5f1dbc4064eab812202541934ea78ad613fa47ac8f50766414484a81d91fdd23d604880932172415c0ec8ff88307060c01580df113306042d889fa830f10340c34453881a0c9a0c1c8990306106447a83750e2e1c3c082818d08a5362e048809501263fec85d81d920b123d649c88c70305228634288a0918f244c20d895a913714d46c548738d0a22320c3c091012a061a3e2c89b0d0a23823c8c9e30d0a22d20c1c8991272060c3c881651d811e4638b8091012a3a9444e818786d20c9a0c1c8991272)))) (q (q (ReplayFast.packedGroup 6 0x74441b90c2908f086c3934837804a03940e347f583c601cc189879701ca00943fa81d12376078c3cb831300e61fd40e8807121da072c3a59275066203f406b8019259602d23fcc4d70a5a44123fac07300de427c08a807121da072c3a288c125a603f401e84cf028215ec3fa910509ae44223fac0730052006424f85190a5a028480947eb81ce0394213470181ca00948cd431384261e5c0f180fb007a133c07480e501ae01cc01287f90abe146418987010fd620dc42385eb0bba14ac0e490c30fea135c44087531c6a4122440c0fb0fcf00f43f347f581ce0394039806f208a42c48708e35022a1fd43a9917d24fe2f1a423c51901f600f4039806d05ca018c38c86a10d3a211c26b8dd30e861d149698e352066412c82283310a4636648234847807a41248b28e3526ba072a41bc131099e01cc03786d50e2625c47198ef51bce082408a81d9108e11f444247eb81d2035c267855f00e614b4293852f0fd63bd426b8f068fd703ec01e807300da0b9403187190d421a747a9833f0fd6135c8c491e31ba51fae19f80fb00e6018c8c691651b3220da380c0e901ae133c2af879700e6078c03891290e024084296913709ae44ea380c06f00e601c485281151d3a03a406b855f0a3203ec01e806d05ca076471a88470ea61d542bd927f0e121e6c11d85930b861c042f68719217e17ac44043139e4e133c07480d70ff2157c28c879703c603ec01e80730626135c18b904886273c9c26780e901ae1fe42af85190f2e078c07d803d00e601c41899021062f1fac71a43139e4e133c07480d70ff2157c28c879703c603ec01e80731ba61d149698e35062641142918f3a8627039c038806d004e0bdc18b831305b13cee07d803d00e6018c6e987430e8a4b4c71a904720520cdc7474f2781d2035c26787f90abe1e5c0f180fb007a01cc073807100c6009c29685271ba61d0c3a28f2706420bdc8e782cd1e7644dc8b1918906623a3a79dc03d00e601c4037806309ae44ec85a918d22aa045479d4f2781f601cc0738063004e3cf41b6869f05ee3c9c79f8f531b32462426b918c9ea7462c26b91909e7f0cfc19b91569e7b01c403682d89e4f01cc038806f214a44e488f910f227a023c19d85390f811fe63cb81e301f600f479387f89e7318046f74f278fce1e3a3fcc5fd0f2e078c07d80e500e6009411d81d12376074c0e880e501ae009400c80b70bc614b429387f91e4e072406b8019016e149c2f1807300da0b9479c86b909f93ce606b8019016e3cd62f18dee9e4f01cc03682e51ca237ba3fcc0d703a2006405a81d301f600f4072807300e201bc031802506360c840e390e32192434c87090cf2136117494481151e621d123cbc07300da0b940f180d7003236cc7d881a51eee1e5c30087f901ee3c9c6f785551d351fe630085fd00da01cc6d982e50ff237ba3cbc06d00e601bc7a981e31f621e5c0d28f77041e04540b4877324ea1db4267806d00e63ddc07480d70abe3cd479c804300963c9c2968fc09e731464969806d00e601bc7a9811500e23e540318e351e4e14b47e085271e723f247d08f3b88ba3cc279cc0d7003202d417f807100e601b47ca83151f520cc407f835c9c6b076471a4f358a324b4c036807300de3d4c7bb811500e23e5409880e700c6009c0e88e491d323c9c29685271f823f24025845d1e620bdc7d04f31811a097c31c4e99808638d607b80a093cb1da43bd49d781ca00940f381c6938b00a400c85e124411fe6036807300de3d4c107811500e23e5407380e500c6271411d878f24fe10845e383af0ff12716072807300da00940e881d31ed121660ec88588f2f1e5c2fe806d00e601bc7a98db305ca078c26780e9005200643038f77041e180430285b50aaa127c90e8fc11e4e012c0ec80f704761e3428892d31f92147405049ad808603dc42347f993ae3ee23cbc4cf01d2035c2af806d00e6078c7d881a51eee164c0388f9502623f2c1fe85c30bce0f9c1fb87970ff23f3432289e513a212544cad1d711e31b2c26547f980da01cc7d8806f1ea606947bb83e707ee01c47ca80e50d3e3ea43fc88f11f711e5e07380e500e601c4036865f0d3e10bc7d48fb9086a255a39ac647066203fc6ce84bb001e005483241e38e6a078c039806d0f2e3ebc7d847978e6a01cc0368797033e3cea4aec4cf12b91e5e0f1873513591b1e07480e500e601bc0368029004a1b1c35e8705047e3bec90785a10b321e5c4ca49ad938a01b426889ac938b01b40cf8f3e935b067c79c4735935a135c39a81e300e6473c039819f211921064208dd2936f1d0c6e949ad80e6078c39a916f033e421a39ac1e300e6473c0f184d309aa067c84445f78bee1cd43ba41e383c6133c2c3c0290032127c07480d70b6a157a0f1c1e3033e161a4c2c06f00da084c10e8f428b0f01b42c3806f130a166479784d520a926162c3898509aa261428c853b00e201bc031907520aa148c296821d21223fac04789ad1d32424c34f8e7920fd26b607a808f00e241d40738063004e1fa495892d3256a1e6419b82ff05ee41e24c2c06d0a3214ec038806f00c63cbc79a85231e7a117c79f86470f461fa493b85010b8a171c8d28f3091b30b9c8cc46638e7a1bfa2c5c07300de1b2c35f85a08b0f133c2c380290032155490c4587899e078c039806f01d2035c2af819f20a6) (ReplayFast.packedGroup 6 0xc6c17b40298f3a0a9a003c1e301460c4c003802903960bb441884cf12e2069403680630b0e1464295843d0d3e1a8422282a51ef23dec7be853508be191c19f8672888b01c4039865f0a32010c0368f6d1f2e3e644eb8f9b03b238d422f864311161d3c20a877911661a14281443d80860454038806d087a36647b6443d813201b403182a51ede3de474583310a6a087403182a500860264044811500da009493c84af07664b4c7b980a103a23a1c7ad42a58086022408a820f01ee0a9471a42ed9062069408a84cf00e201b44408f291e323c74047853505da111479042ed88be14d426785870a3201b403888811e3a039c0138f2b0d3e191c796833f0d2219f417e8f1e8397133c0e58028854b1d4c969927f095e05a406884ab0549072e29185868053001c05181a503c6045418984cf01d2035c038806d00c61cac17681cb087a083c014855f0a32149c3f58f931f4e3c9419880ff03b23a6496984ae8fd7133c07480d70abe149c28c804b0b32083c08a807100da05a43b692d31c6a3c7479083310a7615f2302c5a10b8500a60d282ed087a04542fe860508b6012c01485190a4e14ec038806d00c61fac7c682a51e411fae107811500e201b407f8859088a3c72302c20f00e201b47c98fa7066203fc2cc853b1cc100a607480290a2110f60368f7509a221820e5c313000e0bb439580a3034a078c08a807100da018c0e5843d0a6a18147c98f751f4e3edc198820f01fe37a2302c06d09a23dec268806d1f5a134408a807100da18147c883330b3215f2302c0ff041e04540368063066249e41d98fbc887b01b443141cb8626001c176872b014606940f1811501ce01c40368063004e072c7bc8f971f863eac107845b009603fc19884af25a618e4798825b1f463e1c17b82ff0632335c79441cb814610f40e5457d841e03fc730443d887a0f9c3f541cb8626117c29a80a31062001c176872b034a078c26780e901ae01b40e586050abe1464298895d0bd617742f3804b09a246947ad88790afa11f44428861111e16c42cc887c911f083c00381e3022a133c038806d00c6170c4478593212a1bfc0b4888b10921db436e92d30c7238d490b8f1c8c0b20c430086050b6a22e438c495d80e201b40318f931eea0a9479248b980da1b546d8853112b9072e29a811500e201b40e58f391b2e367c6d38445843a166407f83311cc1072e29a84cf01d2035c036855f0a5e072c430820f1172111407f8fac917301c40368fad06623e62430c06d1ef5111629a85991cc1072e07380e500e201b426881cb1f263dd47d387190c8e083c07f8331088a208c3e5483181ce0394418800885db03a40368029011e218477d82ec90c322e4047806d10c2149c431cfc309a23f3a430c867099e03a406b806d0abe21842da8f3910c611e46d848b9811201b479284d11e55219e0458089011a039c072806d004a009c4338f171e3e0bdc20a81c690cf022c04780d700da00643808e9b0a4e3daa257c76d26da12bc0b4472b800e028c18981e300da1a7c7e3807100e6197c1fe806d022a01c4031836d059a0fc427d88b91f323f147c4864908b6012c12d88670e56417245cc06d09a2274445c8f84839736ec2688db0800f028c0d28313099e001c26984d51bce072c4409106895b1d0c93587e68397379c18984d50146069403890ef1bce0c4c0f1803d014604540e584d5034a018c80b80f5095a0b3487441cb9bce028c0d2831303c6072c07a80fd2015072e0d281cb09aa43da0e5c4d503960cc43a5927506ba405c17f811503961d0c9358bc709aa009c181910305ea43ca440c9711101379e18981e3007a04543f380fb0fb5366671a875324fe1f9a4ebc53d0a6a4502422c089011e408a41bc5c50a0112b6044825b095a4a242558e64895b096c04480f525121d0c93592650c6e05a425680cd02111fe637f8565245d0c46422876c81470c4c03680a3106e3eba051c1e300da01bc41b8f4d022a01c47c78dab05e60c4c267806311023c8c02187f90a32148c2958fb30a6a117c1528f7101461db46cc82151ec6275c8e340a3811201c40368f8f01ce018c01392d30c723cc412d8f9f1f060bdc17f8311014603e47d24d99906e01b40f1806f1e9a0c4c31dc1150f2d0a960218089022a083c71a80f70ea61d3c93f863b0f0e0a940b349c5a4fe05a23fcc4cf01d2035c2af86070ff1220607480d7003214b42af8e9b0e3e271438c48378626133c07480d700e6135441b80f501f6473c81d90ff0a5a181c2af483783c600f46e9831309aa078c01e84cf01d2039c06b807300e201bc03180270e8a4b4c8e7912d215a1fe430381150abe1464291852d22f240ec22f80a31e620bfc17b914c8ff301b40f1813100de06a23f3c21d0f2f16640b4431380e61e5c3f391cf0f2e078c03987e7062600f426780e901ca035c01286070abe1464296903701ea374c3a292d3014207440eb81c721ad1fd610e81668fcf0694189447589ae3bd2189c79703c601cc18990fd0fea43d423a87f9063e1f9c0398e6d00da0b9426780e901ae3ce42af47e780e61f9a3fcc07301ae006405c87e78ff2442223ac07300de427c08a807121da00f4267806300520064809808901ea20dc3f387530142146416690e72512096c3a28639118211d40a091050af6127a3f3c073202603d43f3483780e6)) (q (ReplayFast.packedGroup 6 0x1d463a88848a02721443ac864a9f8b1a047e2500b86f61b9431e4ff58d0a34fa6f6c4fb0ba212646f64b1b96363fd43448d309feb1a1458dcb1b0d022c7a531ca030d0a298a7f7cd890d0a2d127e8c6f107a5394e2b18e5323d13f3e55d8fcb8d0a2ef27c1c6170de23e0a7e3c27907ff0ffc8cf4fc58d0a2bba506c6810d0a28327e0c71b1f59078604c81e0956f3ea455b868917713ebe117843a88970ddc2254fad8dda0fa42644fa98d021a1455940bd80ae02f27d3c68314093e961bd839888df11bc80d4d118d061a145894b1184ea47b2557c6850d062aba586cb0d1a221a243438b109a232ce43458d109f331a2c5384d1b96821a2c68d4b0d8d061a043428b0c97232adc3458b909f1b015c05b4f7586f63dd263ec68318f933c6341868119e13e261ac83229e23199c7884f85827639527c1c2b90cc1395675b8e549efb008405b4f4786da3d1a683c6830d02341a7a9cf5315353d6e7ad8cb89ef71a0c3408d1299071a0c3408c829ef31d7c2c24a198d0628627bbc13b1d6e3cfa7bac27507313dce74685109edf15042884f6da3de160a7b4c68719e93d6e3438c869eaf1a1c68d4f538d0e29c27a6c4690a8e1442537c6810d0629ba7a3c29106450ffe1bd83fe9e8b0fdc16b4f3f9c821bf279ec14d006d3cee8fe86fe9e6f153477b415d8bce125c0ae4de7881a379a798c2351e5b106c73b496b800e25aa4b3c00712cd3cae0d88db89e4f00c401982fd01de3bda738c0eb01da39c2792c34d1e4708a42164f1d835636e278cc5651e1b02cc20a8ef59bbe1bfa769c573006d3b369b286fc9d8f1a046b14e9d86da0caa74dc24101e1377e2f5884b10a60e1c3b08dde9d33184436e92129d1b11c423191d69d1709c413385d09ce30bf401a8ef690330dec40c91e89ccb123c7824e5988e6475a094c2270252072272ac6fd111f212c3dd8387111d394e75785809c8f0ffc37f4e438c2e390a722cf370b01390e374865a9c83251c4254e3d8aea1b4271ac1750b41362e2b18d8a9c2f1a046564d6f8ac635ba6f4c02701ce0bf26f3c6d31c7909b66dc826d2671366623e91d49b1704ec6b7c6df241135967f791f69997303c6658a9e99af486c8cf4ccb846a39da623c499053a1332613c22101e12f1e3358d6e919f001c4674a5f852213ea4ebc2910ba1261609d898493a3001c43a49859e6e16124afc00712bd25c611a81da92bb139c32f48b98442095a1b5c36b065522ce69386811a51223e8f7858091171a045b9485781ee215a152c0f7054922067668ec690cf01a47464863843a35920ccc33d0331161e36f85868f6b086482847b186721ed23d4c0ff0f6114e629c87a88f4701ac3d1479f80761e7a430c4131c8121660218e3490831c84723483586a639c23ccc1071d35108603384208e7b03d43cc42a381161c140478e5523a2394c0468e4526ce390c1518e590d8a1af439e46c78e0a0734019921f01da3bdc114800885cb01b403986c705c920c62088ed28fd7054478647c980aa20d239fc08b011a36e239ec6490cca27aa39bc73d23451cd63748d8a8e57311c15547018d9a1982358c3990d5e15fa348c6cf07a502ee08380ba8ce70c040bf45d5988e1cda2cbc25f2029165602d81628b0f158c2cd44af8dc61b7c6c343f596fe332c09d8a5e870b49040b6431784b60cf415343138202309a131c56b0a9108fe30f8036847b118441f41e384d217520e5c12d0b9a4832074c3f50991028e2f284151bdd018e13282be8033192482c400780de01b400380a30626006403181a51e85018e26a806f034a428200cc0630032001c18981e30262133c11781cb09a6135413180e9047a0c5c1c2806f00da08fc03980710e321a747fa90a7216e197c0ec864911150e16037852b216508f626784d309aa01bc036823f110242ca074c4cf01d2035c2af41cb8032133c07480d70abe078c003806f00da08f478a81d9045e018c1898131062e0e1429581ca870b01b403780711e8e364411f80730e321a747ab865f0c8e222a18bc5eb041108f6003831300da01bc11f84cf1102072e0e58f5080c7001c189806f00da018c26981cb89a23d5a031c0a300320694037806d000e08fc18981e3099e03a407380d700e2018c013823d1e8e3d0c0e58f510abe220428c85231e2a3d54021853508be38d43a787790a0217148d28f410f920cdc17e8f48847b135403781a5047a4284267806f00da08fc44080e901ae157c28c84d5007a03ec18b8ff4847b01bc8594019800e0c4c0f1823d0031098e03789711c5d08f626a8607047a084c03790a0847b1354303806f2142135426984cf00de08f4859806f00da08fc4408ff4847b03ec01e85fd03b2210200cc60700de01b4003823f0626078c2678d911e86261479c801910ce08f478a40198a7601bc036823f01ae00644408e9b0e023d4428c85271e82116c7aa811703a6171c2809255037108f6037806d000e181c4c28f430bfa078c07b81d91eae01b4003806f00e23d1c18986470a7608f47a2825b23521d9c7a5833f0d3e3d6211ec06d000e01bc0388f470626191c29d80a300c60b347a58735066241942cb8595049e1f2c1c282630d621c2439f823d086a0eda0e5c0e700de01b4013808d01123d240e58f148957179c26544458d721acc2d0443d8aca15fa176c5651c2d0a9602188588397) (q (ReplayFast.packedGroup 6 0x17424f5059821e4c5a7bcd1e103c936fe6df86fa914f185c453424184823a2e2098295240e1744366819f0755090674582411d63105405982911d39090674585550481389604880970a6113fe049809709fd2d161bb82d693271bc415c817d07a50f5e1e882c307ad162e8f9920884833a2c2f58241092a4162120c8a304823a2c8eb92870b8618647828a3b0b15090674582410916185c94391b70b16170a172c17307a5090674582e50bd617441208093012e145c13a847313f62d1409887c5073e1efc7bc8992968b2d141f38093012206d406f80e1085a170c75881a324ba1bcc8c586cf057246dc2d04b4584ea11cc48986e124310906745928720a6122c01b85d10daa389412085790386148c6ca42418b861c4413a8473168a14b40a28241036a15342ab80f1034a068c1b382dd06a61a8a5a2c5750e1606ac095920916893896745928720a6122c01b81450bd6443c2bc81c31b2a3894103510fa21e170a946c6c10d8604ba887ce8b250e414c2458037028a174417286d50aea05d4887928d07ce47cc6ff9209025e4ca4791528d806e15d40a2827508e617ac21480090a5a081c0d5812b168b1b4436d921916894a2e24a91d6a50f126485251ab87ce44da172c5eb0daa103c39091ab0e32475c296824b05c93a2e36a8b43082a0a441b68f470ba20cac36280a71bde3a2a941c6f105724222080c101017149f630c848d23ad49ee1738402a4e713ec2e88619093d49c636686bf07a149be0d281a305b544468a19110a4db498c3a2519183260f325a2cb45232149a632a86d0a4cf067c0ce82dca4c31a7c32f42ed90960bb4582525d8b8605ec6ff91650351496e3788660a47311848b752198dfa212c1c3921907fe48e292ac56b0ade4832929c5e902a64242928c61b05121742927d3670cba1a6417e4e359c6a330a42ec0db10b9492e30d85d0a21305d409750bf8de642fa257c4af22114926194832b06ca0bf272ec38b1cb947ae88c903b060e4532573c68315cd0aa68f582a8a48f0c0421b5245891a15b426551438d161a1461c511195c21a0c56b4c878d161a146434e3d8dde38f2752d1431d4a4442440c881228a409c1859112a47f025c91f4f738a823dca2c5c6cb0d7e186c8b785a10306162a921c7110d45443e746908ea193070c887505781b243226abd05723f5351602f91d684cf099c17d4cfd9a8a33f46ab42e585ca08141048093246e048c987805d001248fe2318036a47704540b45239980a10f45ff5237806a00c4382920d247e03b477dcefb00111cee39d8398a4270d5434d4b45a4262d128e1c5991d2538d6637841b1831162e35f86cb1c6a162c01b50f38af2177c89e85490a22070c8e15033a1e640cc691522f83821522910c5410a2547ee8fd86a2a43b1bc48f986d0a437106c1738c16a4332e7421e8baea42f036c06c842ca42736241738c6ea4131bcc71e52078ba21b341d252058ba21b3430c861b0756052c01b51fd871a0e3c01b51f3872247ca89bc07101ce44da3f2c0590fc947ee2a2855ea3e70e4c01b4e7980d239e2745ce8b10ba0bf28f7cf0307560e3401b51e3939626f42f689a4848306fc0a282410369473e379857507261b426f7c5e51bdd46ee120822ca34b1bcc902519b988a4ce45ce519198de09b45df518b82f60f328bdc151075945be70585c29d37049409386d08493092474d5165844a10b28b1c2050336081a8aac5eb0a6144f62ef84fca2770df41bd8bc8a26f01bc072842d0799443e2bc8548a2131b746aa510784ea0b52882c2b107a5440e230845099fb13e467e50f787da22fa87ad0e9074932662b285631931331e240847d198d2c5e2b28b16a1e715942b38d1e847f187411f461f8c3e00da877c489099543b6390930ca1d30a141498036a1cf1a0480b50e387ee22fa67ac6f319e932e63428cb8a1c32cec3428d7ea0371de43a74b418d121a045a04bb98dc2406a559cab30d0a2ee286bd0151b011e561bd86e70f29434e23e843c901701cc40550cf8e520432864c0ed0abd21861f88860a17f15cc3684b83955a1a145c1415b82b60a7c1d550b78bbe38b285ac3fd099142ce24391d6a16317ac716507588f2475267ac3e724092c7e3708b1e97231a145614b1fa40e10f2582cb050d161a0c58f4b0599ea1a145824aaf955e2e42596c01f006a127a176c2ed165a1a0c3428b0896172c2c83a50a5852e13ea84fc48b0999426e37086dd17f542561bd86e10769228e4b380070d0a228a849c15309952e965d785ed174942460498091040d2f5637086df17a93cde79b8530a11f150477b508d86860bda505c141141608ea845c4630a212d0e5a18b158d061a1458a4b4396861a2c68e4d1b85861322688cd111a35340e37882b90c2e1972596cb2d0d16340a840c5610d5e4202585c6850d062c2a844c6610cba152c1c45087858a197a840d1f3099541fe3708c169e773cec1cf507d80aa02d283cc68d0d4541d6685868b166541ce3448af28c3f1bc430f86d0a0d31a1455d505982a6265282ac13123d1414e30d82870ba1390637e82751c81414637786d0a0931aa47234bef8d062fba58bc567162d3ebe1ac8faea08b3e1452950338ac63512814c47d0afd408602f84a2a0370dec41e91faa02f1a245a150158d0a2cf2081c10301693ace7598584a02712cc33590130df9) (ReplayFast.packedGroup 6 0x128c75385bb137506ee7d081bb06760cbc7ac869f1e9506ee04b8f5508be024c7a0853b0b8e024478a8087094a141c28085190a3a06ec7e48f50894b086429d806b0ffa01ec3be87630e6203dc797819b1e8506ee04b8f5501223c54017801b0a3214747a884a10b6e129204dcfa100d6025c0488087005e006c04a809313f642e40ca8f4f1b1e17ec7a08f151e923d542e3853b08be026c28085190a3a3d4427684a081370ce42e384010ffe1ff403d87ad0efa1d8c3da81bb013600443d845fba17206547a7821b0c7e025c017801b012a024c29d85990bf63dac7d1840106721c9425d84b908b6133c7e184a30b4a26a2392c097012a3e8c0488f290a7601ac04387e925624b1c95a8e5f01f23e1c1668faa8bf718fc04880930f461fa493185fb1ec23c5c20081190f6917ee3d187ed0e4a166429d821b012a024c7af85c70bf53d8631f87a3256214ec10d806b010e024c19c8fb1256a03e47b082c724c13d3e31f809701263eec7b28f4f1f63085408c85990f461fb48e281689f3f486c4624f9d812a3e7a7bfc2b90cc21b341e74f1f9e3e3dfc1858f9c9f433e844fd86e907fa47c27d0cfa11f9a0ff47d84fcd93e21a044ed4fc9805e006c4bd84a509f23a9c4dd4fb1a3e2038c070802d0dda1a6c15f8f959f9a19147ca4fa193ce0ff47d84e43812a3e8404b8fc91f9a19f44f88e4313c54b9615c836d07ce0b5a8bdc28d22f523c62f3849511e237d26f4c329065637a492652e38aee13f2144c61b051237d2970c411051a0c8a96fc38102660e6a39ed35d0e794b7604a8091064e008a8cbc187004518ce08a821d02d1098641391970d5a18ca12dc25b04c20e62155c25b05554b6e37092e51f494b6631986ad0731110e22188eaa5af0dd464652d584b60cc408452d1a5a62162967c44300f94b362968d929b7f1b846df4eb58e261b5436b801b005e024406a80e31d6a128c79b855ea597014c3f152c58daa1b5c3f152c386ce0ad416e50598d324162960d12d215a0ecc8b652bf87da43b27c4c41b233210dc1708f8895db1b5c20a8aec8b17162c01b52bb810a0b62957d2af25114a7636b87052539027e0ec804301ee027c3458858941704541078a0a8203013408052b780ae38a28c7d18f256e4aea95ec52700aa38a28c9c5e9099526be1ed89aea31f076495d518da2d2191c89242ad867a0ab28a0c0f500f144fe1a782fca273150c2264407a332106c20350c187c20ae416b5061a02244fc8c686492325404680891390c864502808c6470c8a463a800d00103ae074c8085001a0020764860491fa0c23f9a465c91f0276232a830d06d03aa418295dd00d03a63ff295bc1d7217912c603584b10f0d4ace08c8168a55f4cdc1ad52998c8e1752912c4e3047944c622f8535096d422e2a0908a880b0e0c2024ffb811a022c7fd511ba2520ecc8b4510da21a191c88d862f22f94436886862f2261478e2a38469021900566ce84b7001f003c00a8766a35734fc2da8d76a26f199c32750e387ee43b239bc73723a918b631683fe86af017c1ab82a0a16f092c20790e2a12b130c8f991a49e8b1a5c32e461d87e60a5430e83a50e2226c64d885d08c3b1b342e8446787e2119a1d3d1fd006e051c1d344c38c3a130c3304467852a414c8dc85d10752119c02e8147006d393e0af8e4e9cbb1c1485b481f903e17fa4fcc6d91cb92696122842501a5263e13a896f86ea1c848f686a30a8a1a6c1a98f4487b30f648fa41f98b8e432a0fbc1f903ed24d60329224921f00f408b81d301f606e4936807891d714d422f84b48893045c10681b8887f112421f871890570874415489590b2350c2104885a55e1f72131c5db04c521de07e807890eb1b7c3b247c191d626943e0887510ee0f9c48748778f82269443a91a310921f0c42583870f9a1eec00386df12de16e44c7856323ee04f41fb89571f4a24d41da919917720cdc33c83090c521e2243ac8752346212c1c38007112a25ba43ad137121e468c42587bb0dbe01c4037806d06f6255c7d28eeb04ea04c40d4822f256e3b3242fc27505b51f062f989f8890317cc24089f88be7001c2e0896e89034a844ab8481000e4acc8f14481939617cc2ed85df0bba1b6c37e88530ec2212c1c3922b000e1afc43c887510ee16bc43e91d508e612048eb88848be71b6c47586fd10961f3400392a10d8215240d591ab0be61f0449085af12311f0620d92aa8be723ac95092bb2356272c2f986db0dfa212c3dd8fa506f60ebc3e6885f10aa1ddc42487c301ce0394039806d084e4af484a843712860cc43e09298a57b106c49a51aba356243a95dc6db13961bf495cc0a910a54ade1ac82d4a56716bc4b752af8f9a4aaa956c13b23d1217e39f885ea5570df420248958b7201bc036898f23ee04c409d81a904962252950c3f725414aa609d8584a54f166489452a584ea3cea951c07100de1b3435f83d2a54301c4036837505b94a7e1be863ca53b176c38c43b58706106c1da43718e420dc4351529b91e2133294cc5991f714a5e13782fca2ab02cc8aa517b882645ea87bc40b21ed056e209815aa52b176471b50c98bbe432293cc06724f1085e1068216a527083c91d528f8f421d246e9800502113a4e0458e92a4bb1554288521986da0a3416f4e3f882238fa904d1d720a6121a903c13b03c947862088718a21f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x31a2463caf5118b2b4420d8ae2917b018c16f48b58c1a44da11cc0fb047122b664a8a5902762de2454c687162522962ef922e9143463c833489987ce37fa440c45b1cb521ce0ca8daa90db01740b1442f885e0ca23bec215238a1df43848169136606e2434c229025d1ffe0cf8daa8fdf05c409747e980b24b123dac01309691e465ff8c450836325a2fdcc4f1806106c65044b78d162c0a203c2352405008e3da85fb00461bdc203824107e6128425b866b0f2247b413a82950f8a1fa44348f7711511fa643986851eee262225bc8a50d0a25a2203c7b50aa6101c25b83f2880f154c20347a382be1e8a3dac02313c219b43da868112d11ed64f085530d0e1a044bb47b185720b723d1c4130bd242423b1c3dd1bed1c062da82568bf70db425b41a1a33e47948cc409791ba21b446888e109f2025c0488093034217ec86281d9200917ee04b80910126068483144a18bce1254712442f803600b40b2440786da0fce4ea8eec83771c846fc416586da0a82011c02313f5038e04b80930a2d008e071802f004617042d8838881370db435140238136008c7e083db071638fc76740239272026c4e385fb004601d40dd895502ca25220ddc5fb0136008c03a8433080e05941f880e1013617ec01682bf004601d416d8295051a10ba0b2c0e101be109c01682bf01c6025c04a809307e60b6c463828d09421c6c26486b50d3641840b285c7037622b2203c0e101be026c21984270bf600b415f802300ea279c48383f308360b6c203828d116a0b9c4f145fb813627ec1f990b8880f024404a9027007603d404b809522a2226c8a743e58d861b3432d409b87ca008c04d8075080e0db425b89db0bf6279c334896d0aa61a1c4bd45fb85720f9c16e44078046026c20388bc885f3afc45e44078046026c76043e58046026c8cb895507ca24cc486836d117a3bcc1ac840687cb008c04d919707ca1c5c473890d12aa038406f8097012202540498933084e106c2178325082a09d444992ef0362145c4dd442f8836239c45e85fb04ea3e944f887b905ce4bb48cc43e58046026c8cb8955121a239c07080df1d5622f44998427083617ec13a8fa50f7227c4174d2ed24f5026e1fe809b12b63f0404d818300ea0ba437483e485d3026c07080df1f8210bc174807501c602540168093057e0b744f6836d0d3605942508f9f1271128686e864721990ba604d82e912b50f9606f80d5012200ac00d8093099216fc2dd870f0e22458c12b91a085d30ff404d80e101be10b47e0893900ca025c0488087012a060c489841b22d645a48559147206a135429a845f042a046407a803b222e0ba449a409b87ca465a011c0231f82026a0ddc92705ce26d20b2c7630c8a190c88f409b81361c0425b8165004602544f889e7117a06ec49982e707ce12820ddc09b0e0212dc45e89f112660b9c0dd87a305863e720ddc091012a0b2c0dd418b81a6062c1e64763a2ae191c890470180463f041b68ece89434474323914882cb008c7c1809a8047026c011876313f5008e3da87010136008c3d880e301c21a6c25081651c851ed61b680228f630b3c16983750ba21afc8f880e101be109c01682bf121a255449989e7083646323d6d0c3123d008e011809b096e1c023d1c091012a3c7c3d18f1b06023c823d1c303060e3e02011c0230135128607080e30d3600b415f84a11f291d8e38d872482cb05944f184a18c8e1282392c6170dd2198468d91ec88a70b648f682be8047008c22989388bf7024404a888088a7244c22984b71189114e20d89f7012202541739199204e45143e7830b23be444c7d2829511dd008e011894d096e2282011c091012a114c01144b781220254773409b813612dc2fd8fcc8e03038406f8023084d18be36187008bf71c6c07180e101be00bc00d802d07fa021426481a30dd2064c0ce85bb08620afc34d84a3232e1a8c16785fb13da19a488688f91236106c49d45fb8122024c0da8903111223d449445b79fb218bc7f244b79f823f320ddc2c51d49026e04d8fc113f5026e04d8fa103761282252c0e101c61a6a250c0e1005a0afc06f809501263e2c7ae84311f22100449c41bb8c8e274c323868113c505960c180e1005a0afc07180950d3605940dd864713d906ee7c5867d1f350596070802d057e025c7dd8f551f2e40441d989068137038406f809b02ca1bc421841658376059404d8fa101c2037c25086cb0b4210c47e0859913451286330809b01c2037c15c8430877f075411d41bb8136025c04a809303763d7c7d18f490b8e12da0ddc1bb0136037c01584a11132025c1df8fb28943026c25b8fa101be00ac25084f9094a060437883bf23e227c2252c4a5096f038406f8431012e024c37883bf0792496c365845523e226ea250cfa108be14d404d863f01be00ac25085b70a021fec9589305097612dc2c984d103020ebc1e485971f2516de22f85350c7e037c0158093094a06042db87a50fe212dc26885c71ecd129622f85350c7e038406f80930b2612ec3f792350b6e10c2250cfa108be14d404d863f01be00ac04984a50942133c25b87ef246a16dc2d781808943171404d863f1f42037c017802b0036024c25084a30bf61fbc91a85b70b4e06022fdc45f0a6a18fc25d8555139d16de1d783c90b2e171c7ae44a588be14d4017801b0a021fec95884b7099e) (ReplayFast.packedGroup 6 0x3f4c1e48113006601fc26783890b2605a48e2928f1fb6195c29f8fec909f00cc2998113019e23847e9874324d605a42c989e8908700cc2a184e7098d1e5e8e2874900f917e61e482f11fba023449a45f58a8623847e983c9006600542fc8389098e164c31f87971e26068c2fa8fd7041e0adc4218fda8f2f213c7ef80330bf20e242ba8593098e23847e98113043a05bc8e2810d0c7e23847e983c91b8637049478fdb0ca6195c0958fed1faa14fc74945f991de47143a484eb1e2621dc7ed85f91fbe13943cb8fe48bf300ac00a85f890ef13ac78988ef238a1d243b99235099e0f2443b884f1fbd21de43b8005054d23be4708fd3043a23847e9811302cd213e4708fd3022600cc4278345068e0d0c7ed8fe31fba139c1c484c70b2618fc5ee8597a482165a427c02b09ef005427b47d7858e3f6a3cbcca71fd51a563bd930504be0ecc153466f821a19248d4897a8cb30094015801501e64c5a329c6530cb21b42328c10b1e26135403f45f5804a00ac085842a87930f242fa8fed066a0cea2fac545065a00940158031002a03c417e89cf1fb916a6328926887933f6c19b8fdd065a00c417e4385867e166432483c880ef083c08980031cce071c03b435b86924c5a156c3b3070a0ab206cc9031e25005606c8fdf002a24cc78940d981b2005478988ef06b2069c16b4015802a3faa0ccc04124bd005606c8fdb002a03ec7eb8223044208947e98fd51fc60ecc4d981990ee6471400292350e9226dc31f82ac802b0d6c06c8fdb041616a47f3864709aa005419e8fe30f2e488c03f45a98b523fa404780d91fb60d6c105884f1fda17d477192891ba63f947ec8005236e18fc3b39065066e3f7c9b18fdc8beb03647ed806904161d0c2fa8e8e8b53139c2d445f586621a7c7ef45a988d203647ed80ed01d6370c6e08e3106be472431f841f1fca010426b80790e8649949138fdd23a215c494b441f8a463d321adc0ed0a7614dc7f38fe908d20d6c26784d71fca148c92e905686b7030c29d8fe706b61d0c29b8fe908d201e401c804109ce3f941af85230b52415a1add26501a203647ed835b0c7e489c0848fdd04b2107a2c8c4e706bd107e07582fc86b714dc7f4817f89ce38c206cc33b01b2043607f80fd124e3f5a06cc0eb1fc20b2c1618f131fb21a543a59275021a3f8c06c8fd304463f5c339817f1fba0bfc2c840d99fc20b2c0868fe306663c4c34a874b24ea4bec03287d705863f644ed804524d603643378fed1fae088420f8e6706b61f9c1808fe70b9e3f72086c9db24d61f5c105822b04521e5c7e98e671fce03640b48fed021a20d220fc20b0446088411289b31fa63f547338fe3083e106c0b4808b037a17d495a4797841608ac1148fd31cce1e5a4edc74313c61a567f5833b0fae03b407580fd194e01fc9448fe509aa3f647f380630cae1a547f6859f01b23f4a3ebc8e70fad26de03e84d709aa3f948db8fe68faf3f643eb833a9367088c11089b68faf26cc789803f075e03f46e9874324d6279c7f083c31fa61f5c4ed49e7845608a44dbc9b71fa516de2cc84b881b316dc11280d91fad278e4d98f128b6f26cc2db808b13b73f54110866f1fad16de7898fe3068219bc7eb82211faa14fc4ed803f1fb20b042db80fd1fbd276e29f834100ce082c92f80fd06770b1c7ef40d9936614fc1148fd50116082c0768f1301f60cec06c8fea936f175c7ea49b59e263f8c21a833301f6239c7ec92af05fe0c042c88fdc8cdf3c4c07d8fe3058e3f7c3d487b311ce4bec9448fd8858f0b1c7f045b78116082c4da93aa8677470c4db8fe681b303b406c80eb01ca3c4c060833b06820cd47ee8fe31fbe09a4784822b04523f5c7e98fd51cce0b047ec803f1ba61f5c3a1874b075e49ac39682bf0f361f9c31f85931fce1a547f285b709ae19ba4dbc08b1d264eac2c980410d2a3f92427c065067e191440bc7670e8f1e1c00289b68a8f01cc01180f11cd60cb41a883471fba3f6c7ef825f102e042407e87a50e8e213c33e85471fd10436086865713b504362c98035021a276e2cc8fe6821b152c08649cf865e226e0888fde896b135406880c1065a117c44d863f057e018c0188fd9007e01e43a19259096a164c4dd85991fa526ee11581809137030444d89b5807e2622395c4d50c8e1caa4d9c2cb1fc1210e421816c902f008c32386451fce205c7f640118436019c1d989b3256a4bd49828011055d26ce005800d21a90f2615792412061084610782111fa60f247f1491f865e247a399c73300f126a67f092c91fc51fce19783010fe64aba49cc5930b3224e24d1c4411fc126267f082c31fb125ee4778fd892ef004408441c783a2071a4b4c21106661e1a4adc08d06724ad20c6c18d1fc1255623485d28fb301c46e18dc12512374c7ec803904ca010401b87d91fc925267f083c31fa524ee0c78fd2927306047e9493385a63f82493c1a31e25247e180835c9237433c7f34913877a3f82486c08d2451241e7258fd49207069c7f048f99fca23d6291908a905b0cc403487672522096412f82ff05ea3f722a3c54700e619147358fdd04be489c416926506021d0c7ec8f4d0a463f946538f1311df0b447f048e785863f82470c1951fc1082620a80a7041122d61b692e08ea33c443a888b4918f231c34488d091bb32fc635841b182923466078cbb0836)) (q (ReplayFast.packedGroup 6 0x4340328816843f087c7f1417f831a139c7f34011831a3f9c0bf80d90c7e257406c818d1fce00947f682cb1fc60ab47ed8331021a0d7c2c980110b3e3f4a165c18d1fce150c15689031e2600542a38fea855b06347f38073002a14fc7f685371fd2139c94286991c610636108802501b23f6c19889031e2604340c6863f1fd614ec165418d804a03647ed89031e263fac32389eb0f8d036606c834b1fba0d4c7f68025021a240c7898feb11ce3f643ea891f0cfa1ecc7f492fb11ea329c7f240d980e200549428fe9031a03647f3418d80e200542a180f100463faa06cc0711fd600944818f13002a008c07885451fda190c19a82110f6d00967ef8feb0fae009401180150c8a191c7f68fe70692202a012c02500de01c47e98fdb01b2063448283b31351063601289031e2601cc7f384d500e23f6c0c683af055a3f641668fe081b3240c789802500e63f9c26a80711fb601bc0c6862f01b20ebc37883d3059a3f64156c2ab007e1cca06ccfe1004a03640738015088103664818f1300e23f6c037818d1fa6211c7f14025804a3fb40118903002a0d0c7ed82ad249a03c47ee80d9068e02349138fe3260a14fc43343438046240c78980151db20d347f382c11fb206341a1434d868a008c27b434392063c4c26a803f0a66003c00a80790e86496425c85b7129224e2156c33f12063c4c29982ad0596150c7f342cb89aa1752156c903031a3c4a012c023002a0092108c213043a24ec7eb4077842208bc1d78fdf021a003c00a89131fc610d41568fe107860f141dd8fd30fb201dc75042ad9fc63f740498fd50802245c0dec3e701a5063607d8fd7025b06947f040d99e2603ec7eb810d1fbe03cc0778349068a0d0c7f68fdb1fba191491387a50fe204b47f380d908be116c7f48fe50a46181c276855e825b3c4c07d8fd7031a3f4c0868fdf068a3f6c1a38fe307660d247f6864506863f7491392650e861e848e280bf055a059c2c9800300fa133c26b823d1fc9036626a8e5a8187084c747402582220d6a00cc7271fb5003e0618fe70a76003c7ed8019021a0cea00cc0191faa009409683af1b423f7404680d8825b003c7ed802506a223847e9821d01863f9c2cc83c9022604b497a808d26ce3f72096c0c31fce19641654025801e3f6c0618fe7004a00ac00a812d037a03cc0868fdf06b60d14165cfed069a190c7f541bd9fc6030c7f3811311c23f4c096882b24fe003c7ed821d0b32019c1e492f512b63f741a58360825b003c7ed88e11fa608740618fe70b320f241d782c71fbe3f8408682cb058604b47898fd9007e01e43a685f9126a1fc431f91ca825b0b2c7f584d51e25003e0968fdf01863f9c0de8fed0c920e144708fd3002a003c1a683af0be90e160618fe711c23f4c0898343068e3f747f183b30b2e20aa0dec12d1fbe0d240de83618062023417e8fdc837b04b47ef83490cb20362096c10d001f23847e9821d01863f9c2cc83c90062003c3248fed01b2023489f8fdc81b323847e983c9043a030c7f3859902263982007cd9d001e12ea00cc0d900323fb4012802b002a0d243a080190a8a3fb206cc8e11fa604b47ed81bd07663f8c1d78fdf01b210aa0dec0c31fce14ec7ef810d06c1036608680191fda04b47ed88e11fa608540618fe70792044c01980ef06aa0d3c7f18fdd0766100434a8361037a14d42e28ef71fd100660968fdb11c23f4c10a80c31fce0f24324853d00320e147ef810d095a0ecc06c8fe2870b00640618fe7025a3f6c4708fd306860d1c7ee8fe304be0ecc1c2401981863f9c0968fdb0c9223847e9801507ca0064086834d1fbe17d61d989a31fc500660618fe70a7a04b47ed88e11fa6085404580670792201491a85f51fbe19bc00c87471e2517d64708fd3025a3f6c7f080c31fce14f410a83c90116019c40292350c920b3482e8fd8895b030c7f3853d11c23f4c10a83c9011604b47ed86490f950f960618fe70a7a04b47ed864911c23f4c10a808b07920ebc3e5834d81863f9c4708fd302260094015801501e603c42a088631fd104b60618fe711c23f4c0898025005600c400a812d069a03cc0868fdf068a3b641ad82bf0a823fb41d78fe91fd6190c431434d869a23847e982150116030c7f383c907ca3fb47f082cb1fd63c4c321937087cb022c4708fd3042a0f24033812d069a093c8e2811300620d4c15f83af02cd0d36061853b1fcd04b60d588e1018604b40d5834d06a20f944708fd301863f9c0898025005600542a28feb01e212b432843e58186238432c812c869b0d347f5436191c23f4c045821502260f2493c434d8356030c4708025005600540968353069a14cc078810f0222042c7eb89b51fbd0d3647080c3035604b41a986590c7e23847e982150116030c7f383c91fc20b2c9b88f12825b4a341f2865b0d9604ba061c8e11fa6019c1e48dc31b82210c31f80c3069a3f6c32b8fed025a3f54045821506c21e9a215c01508610d86421834d1fb60adc012802b002a03cc215412d825604b4329434d91c23f4c10e88e11fa617d41d98fe30792210c31f80c301b20ebc00a8fe1069a11047ef434d8792043406188430c7e24347ee88e11fa617d41d98fe3075e20b41a6808b0866241a1a6c10d105a0d8400689870f6503661a3834d1fbe3f74086890c8187036442780c3019e14cc421863f11c2) (q (ReplayFast.packedGroup 6 0x76a27bc08900ca03d48ec44f18d0241ca25fcc97097304ec52d44b5a27e0c920d9c29123da06cc7a344ad8a8a103487688bf021e0042247c08d24ad123630387d288e30df41ce444d8d022bfa220c38310790e562ee8f0e85eb01ac17a426b857219542d4826b072910fe278849c8857083c11d43e58d9a0e4c1c890b281371c6c04d43dd891e13ea1ecc4fd03990f4604c83031d490f2e0188035165a37b425143c980ba0f2a1e2c41b18f50f0e29b8e74878330c447540d581aa037c12b43bb85624692093c1271da50ee61f382b50846462a1c2c38b13f2187a1b0c6870d0636021adc40d25390d466f0829b09990d3602a80b686971ca42284347868e176c6b585e11aee169c2f68d58868f176c2f385e10d06341468685ed0b4e33fa0a5c29b0e2e052c1a1ce1907550cf62bc8577235d0cee36c91fd1df61b4217ac8810a7a1ce2174c04701ee075473781b8859711c428a42c78e3e38ea156c28f1d390aae90490531bc2121c8524299882247f41d54269892e12aa132c38b07ba05541d4423987160f746f8421b882a080a104c2090dba359c3708c050dbe351c10d84bf043f0ae432f421b843e2ebc10d8d630dba359c3708c0519b619b4824827504f24b94597421f8dba359c3708c050dbe351c15c821084371b8460286dd1a06359a108c38b07ba4692104c6df0dba1b8435486db137a351c6028d67138208245d78d6b1d8e47b4782827500be0ae400a828709862cbc01b91f302fa0e641eb87b908320ba462b42098dc230141ed86dd1ace1a5c34c86e1180a270436f8d47137a1b6c1c582b9079e0f4c261817d129643a45a241cf882238420e3c411051a26ba0ccc6c10d9e0f420c6c089065e0c0c948417f827648042c2414b891a126c2c791ee825b10441c7814b1c21043636c91e082134ca421640f387e2486206cc4131b79035e3408c5c81a34aac067c1ab0a9103362f4909280ef09d46fa40399cca0902012c29902c20eaa00cc1070169005614891ec80230d54742400f8a4e38a40108f6e800b102c1ec40038a523a7a000c001000a3f6c0018fe306660cea001c0051fb60b1c00783af000a3f6c4818f130002034400880f31fbe0cbc0018fdd1fce3fac17884b50c7e3fa462888f8801f00147ed88e11fa6240c789812d00020044079800f002a00947ef832f0666000c7ee8fe31fce3fac13484d500fe00643a187f71fa9006674382f5241a177c10440059fc2000419e8fe306623f7c96480011fd623847e989031e26004407980051fb24a243a1926524d60cf47f180d1019a03746e18dc1075e0f041dc816d05561cac2c9863f123500160008331059a3f7a001c00106663f8c1978fdd066a3fb41988fdb1226173a000c011021e000448185371fd23f5c29d8fe711c23f4c78980051fb6000c3a1926b24ca139c1af8e310b2618fc4bb879a80073f5c0028fdb11c23f4c4818f130022000429d8fe701e6374c0bf84e700063f948db823d0c7e164c94791c50f3500164c489031e2600947ef8005002203cc06d801525121d2c93a80191fba19cc3f98fe280331d2c93a80251fbe004407980d8800b000406788e11fa6004407989031e260ebc002939d1fb5001600889031e26043c0888fd726ce01da000c211003200147ed8001004a3f7c4708fd3002203cc4818f1300ca497c01c8003008200fc93c8fe51fb20ebc06b400191c23f4c00880f301b6240c789800f002a370c6e0808d011e022c062800100163f747f48fd51ba609a4743874305ea483493585cb02ce082421f8822800b004407980251fbe042421981cf002203cc4818f131ba6084400080048213006400880db002a10b2002c0251fbe23847e9801101e603744818f1300ca1e1c95a925f1cf21d0c98280050b2601fc08484cf096618fc2268fe6804b0444008401991c23f4c00880f312063c4c7f1821b00320cec00880f312063c4c4708fd31fc6086c00c802511c23f4c7f1821b12063c4c032801101e604343c3874302fe3f940c68039007e3f6406bc2650022036c06b80d512063c4c00782bf0c7e00dc91f84611fd23f9c3db8fea831b23847e98fe30436240c7898065002203cc086925e82ff240c7898041002203cc4818dd31e2504367f18011021a043c7eb410d92063c4c0458fd50002003c00a81c7179d00967f18011113600940458fd500160ebc4708fd30022240c789800f002a043c7eb8435038e4d1a06cc35d05fe078a012c3af11c23f4c10d801101e6240c78980650f0e4ad43c5927f11c23f4c10d801112063c4c0078015021e04447eb8fdf0bae10d47ea81c704710046156818d1fce01cc01280d91fb60cc44818f13021a019400a854300223fac01180f1069e3f74046817f256a243497d863f194e46dc7f2417f802206347f380730a8600547f5802301e20d5410f4011831a3f9c4818f13004a0434165863f236e3f9402091c102fe06347f38543059618fc263845900223fa47f6801500e6066410f8e6b1fba19f4156800f1b86370429c85030b8a146441c821304323f5c7ea860303ce0722165c0111fd23fb40c68fe70a8600540398199043e39ac7ee867d01b23f6c156802506621cba0ccc0111fd2023c165802501b23f6c198810d00223fa404789031e260194156818d1fce18fc8db81991fc90b2e156802501b23f6c19889031e26) (ReplayFast.packedGroup 6 0x253c45681431d764aac6dc8803101a0ce4408876b0ede36940ed84710bde17c433d823304ba123a0eec5b1082202a45df416b882a0a4425a8a5e82871f3c4038eba827f25c46bc41378b4e34aa095ca9d0d022a8a054c13f01a204ac09b80a9028605ac0f287b925da20442d587650d4e08240d88db90b9219ec6bb416b83ca1efc3b0922a828704dc09584150b4e3954541413f881a04dc09585a71caa325a09cc17b113102a62d385ab025604dc0548e55187902a609b812b0b4e04e420a8e55015228e209cc5a7026e04ac2068862815308d495c86fd0d5202a41cd413788222d9420885ab176a03442088baf08021044206812b026e08d45bd4137a4061e144038ebb0b4e2e72095c66302f6104409b85af01a210543e584bf0b260f9c0958139045e068c3c481dd04fa06c484b8f63027e04540b5803d0f0a1db48e2880711821d240a1807d09ae10f213ecb7d0cda19ac5d480151755077637f884b0f0604fc0d88bae827f425c7b181dd022a05ac01e80f50fb504e620a80d10cc60f9c095817b026e10442d784bf0b2604e450e82ff231e074c18d8321212e4344863811502d6012412e827c8273198c0bd813107ce06a420a80d1025610442d38137081a1f2c25f859305fe427485e811502d61db44608703027e10643c481b1231e2dbc5cb8b7d0642402409c866d050243923c4c1370803104420a8a1c827f427408a90bd026243e41e68401058a43c4872831b0092228409f412b8256487c1148df08cc712fc208813716ad12e63418b8e826f169c2068137192e103420a84b9026f16bc3e5837d01a210542d381370276299c54885650cc62a7c3c4866b002a2a823c4c5650dfe391c4258275070e10f423984cd0c2e201474c8aa08cc719b4331902884ff1e4c13f41378b4e105454180d10b4e34943e58885046a04dc06884150b4e104417f81b1109e208c11a866d0f124ce4054c0a90f7d1e2611a81b10fb210741be88bd0dfa1a9c40f87cd102610243c485c8917b08d495c484f846a0df437f8e471096215413a87830f9a1ddc6d484090876026442748858b561054442813b152d22162d585a71a591e2633d87888fb3221421c47cb8b4e10445b287cb082a1f623e5c4151472103420889050b5630f411a84bf117a05ec37b85af18521f2c335866d188200543d247cb882a0f9c37b8411201210643e592710d02275c3d248678c16133225fc411082a12fc2d38866920b28d45ac813b0b4e307225fc0d1081a105448284110b4e12fa482c59308360e0c8cf8e771286212c42a8213022a4a4c3e6877724fe466420284370f1e023419781d3201e03fc2be85ef0475240e148836d09f61a8c25ad2510cde12d2411ccd314ce2e1c4118cda9203240444948e191c2475a427c2e1109d23e60be812e91df219c1cf48e78d022ef2411c1b10276208a470cde1053a13ea45fc5ad18e922f65a38a1f02762f12433cb65148a04ec62244bf99562dec64b84bf10cd226e141828f006d22068e9886c90ef299c3368a9e90cf480475d48639caa3072427c35906491d4636e87509087106c202482b990211e463b4805954a3e1469f417f88fa05fa3c8c6811a3916de53a8f8519f103462b8871701a2105471b8bdb1c0a139c3c880d10de6105438b8e3717b616dc1e682b91e151fde5d88a1b046a2dca3c8c3e701a116de38b8e37081a1c449aa8f2306aa1a8a068c5a7082a104420687f7100a20ac068841b14661e4409d8e55183216b45f4817f08e611f452f88d081a316ac0688805082a169c2db8d2d046a2a0a2dbc0d11056201420884150b4e1fdc2e285930b6216dc09d82351caa35e22dbc37d154e28cc72a8943233e403c2db40d1882210542d387f7105620142b8871708721f743e680d0905710444158b56905b15c445c85489057201420884150b4e1fdc20d882b1cee287411a85ab176920ae20885b1177d2016208840d100a2dea411cf7903b5205e3408cc09017385c6584805881a16c4661840d082210542d387f7100a28847c28bd2900b1b8425f87648fef2d942d887f3948a31147c28c6e8fb304ec52247d7977a1f2e521813b18851f1e19787888f6f11cc0bf439d9d5e0e723d9cd350f4f3e1454f47a596c630fc51f8f8518cd1e8636186bb0d921b3c94b47878d9a1b0c36486cf04de493a095c12b03991d1e3708c028e8333fc3438d50877f05240ab8036821f08341df4011821e004239cc20d121d143628692e280ff03f403f46538062194a399c535234d187e273861e86971adc1a5435b8e420d6a012c41100491cbe2f390ee8e570fc48bd472780764502261c6ef098511260e984488d2f0f8c4d244af8dee12ba34ac5db1ba11a460448ffa8ce7089c916466f820e4b3232dc4132409196636f90128cab1ba432e4653803a43ca328c46108d6132a30fc543091917de2fb923a8c0722f416e44e389c620e21dfc0f7077d085610a92b28bf31fc43a68dd28beb091406945e1845239aa1a7c34f1b6911a6273860908d20e2494a88388bab134444045cf8d821a421a5c6bf0d9a1b141a545cb82e606a20aec49524fa475c365861b2326057479e45b790961f3420244ad895a0dc22cbc6e923da0b0c837458f882a38b22a3c41b080a074c73b40118a8a004229fc35305b90b1e36b82c68a7312547824529881a1c846d741db8276)))) (q (q (ReplayFast.packedGroup 6 0xd543d884eb043d1ca6084925b0e524a0a132c29304c922866978bb71f0a2a6244fc12720a1226e8f48bbc9133102c95f41b584aa06d243ed23d042910164428ce2840b42dc43e83c5185e338c63d919f1e5a212c11787cd0d121a1c2028b03199206ac20a80b30bd60812442c68119d521f65f1868117c919de3918676878b21f45e8887d078a306a43ecc2f08362fa2137c26f05f512b61fb84ac88a7114c670487981b646f243ac27510bd21967d291e904ea218e098885f9c923ebc05f4329882a0ca21fac3f516fd213e13a86a986da02fa003c0070d511f2e00387ca8cc7001c33145ad800e16b22c5c0070b1520ae003889a877f001c1df417f800e05fa008c0070021178600385e082bb001c0ae44ad800e12b2225c0070895052e003814a87cb001c1f24299800e0a6219ec00706790d4600383508797001c1e54127800e049a11fc007047d208600390948677001c19d4385800e0e1240fc00725092046003921c900b001c6f04803800e4162233c00708cd0e9e00383a68557001c1554249800e092232dc0070cb51f06003923e8ecb001c8fe473b800e47ca36dc00721d1121e00384868c4f001c6e44625800e46ba078c00701e100de00380368c1b001c8ce45f38ac61b8c306830e8a2f145c2bb8f6e8bb71b7c2b183830bb61894315830e8bb71b7c2b186f910960e1c220862723a9168e58085818d0a33a2253c803089b1a2422643f587ea3952194c0b3065112069bc832688a71a04674442797d23f1c581437999a2331c6704365800e43d20dac3f701a5039e00380b3017e0d941b985eb1c92081c2a687ca81cb116c2414007a542001a06cc563088101c60af80d90d9e464a037c5db1c2501b620d92472331009e10187990369001e03783e700e2039c0368027000e0394148836d08a5039603888a2800f001c4b1868112cd02fe20a84a680e702fc03c407180de0fc439d406f80e6255c07286db1396109c2c089810dbe01bc43c8235104101be4c086df00de01b403881a9026205444698765123901c64c091a310aa1ddc117807111a61fac47e8823123901c64c091a310aa1ddc038806d072e10ec240835906f223f488383fe8b0316bc2d144278b72168a072c0730b4617cc2dc898a80e7168c2de89570be616043e088e3100a168c07380e500e601bc40887eb0b5e109c4cf90ab0b3245a2408c5f31396255c2c088050b4601bc03691bf12a216bc0d48439133e04c46b2480580e201bc20c83cd1216106c49745818b02272c36dc5bd0b4516064ab87c10b4601bc0368581045e08d42d781a9102204c46b7458180de01c42c083cd083217f43e085a312ae16bc40287eb21321b6c41048059b8e23522c0c9570b46160440f85af100a23fc37e88550eee2484411c41b087120864ab807300e201bc03691bf213a43f48758f7110ca3b3240fc58112ae1f042d1822f046a16bc408c06f00da235443e815103511606037806d2346158c42583870b0204c445592b923451f062d183970e7716bc3e0437980e201bc03683cd07a610641bc885f0e751f7e109823a821b1c7c08645a38be6255c3ef881f0b46056440f813112d6257c40889cb1042054491589d09023257c4b5881f0262001c2d58d6f12c1168e3ef881f026217cc4b588cf0b4639544af45a392ae233c3ef85f312d6168c4e5881f000e01cc03781530b4e27444b08235213a166487e45a3903e04c400385a312c221d448c47df8be625ac4ab822f000e2044038806f079a4a8c20c800700e601c421c87df109a496c37e86dd12c9204640888f6903f01bc03681a89023001c7968918901b446c85744c58ad61312402c6df0dc223fa401ccdf0d0a2bea3f9cc330d162b723f0c4950bce265233ed187230a19f48a94139872604e23edc0d106451f669b383228f97024c61347bf974a2ed23dbd03b03b243fa3c9c7210d451e2618090188f0b0344195439da55204ec1ce476b8112023c802475f81be10b23a3c6df0e8d1c0e0468089011e40aa354d19d0995162e85f858a8cf7159c64546638e0a1b442d6c5790b59086e12685e5043516b62bb803685df097c19b82ee8b071124936828089eb104444f44bf998a33cc23e8d0e896b03f43f08ca6891f17b466a44719d921be2200c213043a428219cc06700d2429a140c03d01f6374a13ec53b03b7134c0ed41dd811a0cbc95a41db90b60104967417f91c24944243416b8d861b3432e41438286344c3458b3a82871a24454413f96824382095c393048503462d884150152034409581378e2205aa068c5ab015203442d8814303ba05fc62f81371aba06c409d92070f7e1d6c09f417f82fe02a42d880d10e2235a4340816b1ac105fe0ed81dd02fe15ec20a85b103621fca104c13b1d75076e0ee817f0276050c11a80a901a216c40ed878523be201c75d920718a905fe2d380a90b6235020a1c1dd015216ac0688415081a1c5c0a18c211946294465981b10b4a32342d69207027615943dc87bf10221d6c3af8da503be160c27a809908e614c4415414381a2103420a81dd0152050c6548a4f183e16946458209194a05fc45f4209828603442068415015232a42d28c8b183e293c0ee87b714bd05ae1b6816b0d45050e2d880a9081a050c2d38c948287077405484150822103417f81430b6230940d88a58828716c42bd8c2514b2) (ReplayFast.packedGroup 6 0x1ca4451891b8dee0902487ccbd0d0a2bc245ecc110d0a2b32451c66b0cda184a394c66b01521ca4450cbbd0d0a2ad2394c0a90c5e19ac02d87291142228c3708cd707fe1bf409d884b10aa283c5208a550f9a1ddc03648a3815234dc648890f05ce3102450c98f07fd1ca65fd8f85145918be335866d114102a605480150c5d1ac65f2868317bd18be31784048c4b0a2c30645f58ade1892054c5f50c5e02a429c84b68d1722f48cf42eba33e21543bb88490f861b8420d81a11e5a0ed421b82eb244e08dc8e6462f8d1618bc00a862f089a18bc358805b0cda246c3a386fd10961eec3948275181e3e94451491d820e3e32394c05b0e8e1bf442a877710961f344688cbb181e31a439484151f111ca602d8cbb19961ca248dc5a701511ac6256862e8d1716d4054462f8d1618bc358468b8d6202a430b928b00b61a2a317d1ed04ea02a414a8617251618ba345cbf50d162b42358c66d21ad0e7637e884b070e1eec30b91d723da11cc13a86b0815302a400a80a923da0a541ce487792362e721cec0a923da0e7443b491b87fe2ffa48bc6a30582245a48ccccf0d0a2be248bd2250cbd22665f5868317f921de13a805b0f0e0ffc5ce4787958a1a145fe462f87fe2aba275c5ad038a36521cec0a923da09d478284730dee090402d8295073a13ac1ff8bbc89d71a141ff8aba873b13ac5e68bbd073a28ba275c685157a2aa44fe839d86fa0e72054c62f015213ac451844d88221e1a054c44d10ee02a402d843188622262054c44d015221de02d8803981e32ec6c08b3d18d20b9e17381a08153113402d80a90e8e42dc559805b10060dec775862f027621da054c5f50152245c3c3c6d9051a0fc445a87870749245e2fa862f114613ae02d84eb181e0db47c28a9f07fe09d405f84f0895b008c25645f5884e016c202866d181e360459e8c6905ce10c42fa81a1197510c621490f7048a10c434c8dfa913f08fc44f44279146435c02d866d084d1136336844c90072b2c3428c0c8beb0fdc01190e306ea490c06985f51005244e09b8f46921f2be43358b1c921b1bdc2e1490b8c2e41bc23090888e47390427d45e58bca1c8c8ed49078c163962482c295135d23fe14b8287006d238e30c861b029d04d60be8dfe80b7016c2de8134858f105c163465d962a185668b868b167d091e672868515f904d637b81350482016c38f89030c2905de0bb82468c2b016c2aa8b42848f091c0d444ef864613bc9b382d880b7016c09a808507ce18541b6829105bd185602d855316850af63788699057a197212bc1c3025d016e09a861500b61bdc12083e711c2238c2d384af11fe095c37e88530ec2241425bc4b7199124163358aa1245635d247fc36d026e0a44191936705ad23f65308ccd1f0a2e02471c05b0c2a238a47bccd31f0a299a471c6f70b8605ec09a88e30dee119430c923923ad238e2328a3b1c09238639083751aae37ea46ac2291001234e82b91f8919f008c460c037100a22fe24591d68c2b1bdc09a8615117e170a294c371002214a245fc023115b49f424a87e123ae186c1df46158b4e04d402d86f700461854245849920a600dc2ba91b722dd185602d81350dee475c3658619147645ba15dc5570a9a03c212bccbf0cd631ea02dc6f7026a090478291ed00b6017c30b86f10046170c93e90890e760aec30a80370c1a0efc363824281bb03740768256915715543e940bba27202ec81b48a9996e19ac63c48218cda2f1a3e9c6831a1d184e59b86851af5087e34386811a2d059e8ee91ce826b184c10f866b19c616e430987d3043e0ebc09a8bbb038e435a09ecadf0d0a319209ac6dd18d2277c4ee8d351aa20df472a8563234604f409a884b109220f440781668fa7087c33586130b5e338a10fc613043e35f2309c7d30b5e087c33386130b7234ea309c667043e184c6aa47d3843e199c3368ce68e1f15440784651800a066c87b45718ae22292320c03505ed10962af87d30222034a211c425084616da027c04f0551185636b860d102116de2a7855b01e105861b0816089e30d8468a41618b6e2e520a7c161029d087e02d821e82d71c3c351405b85721bc4011817b07ce33d4410918b09e205ac040869905b6459402d81a8843f087c45484f10c29087e27888a9043e1942275c66d1109087e45484f1043e0ae437883e70c82106427585b50346064c0ce808107a605ac34c8f230aaa18bc72a813b10ee179401348a989e216f410f44f187c20dd43d890c100a20ae4378802305ca190434b8083047e108c7a280f0843f087c27886158c2a228e5c3866d1775087e27888a3043e239a451cbbb043f0f6c10f47299ae619b466e462f99a619b469a44f18c5e13c4328cc7b0cda32ea278c3e7010a1ec41b6842d89e210b2317c7290c8210641f386f70de20ae401184eb0b8606740c9808107a618bc39d83470ca11ca6320841907ce0214275464187ce0ae4378802326463dfc1e6816b0a9605dc34c80f10896020c3d8461587ce0ae437882e500461852275c2b90f620b6c1ac827509d5185636c838b04ca4c8c1e9823f02ee1ca2309d1a310960e1c31591d4829f053c01b43858de20ae41f382e50db209941c242e587260b920b3c6410c2a184c2c38017043a47140b3414d829a001a275c973086d10b665c8aee843f0ae4378838b079e0f4c115842d26a6)) (q (ReplayFast.packedGroup 6 0x1c448d866480e3199405386e100e21be442580d9191a326c2b186831902399465786110882308206cc665014e1b8403886f910a61d84425838702fe399430a8c97071a1a144878aeb01b22b4a1c6cddb1c9105fe33280a70dc201c437c884b070e185463e86830c2631fc49f817f0ac60f3c1c6812d0f7d0e36370837b073a199a096c831053604b40e786cd071a121c26646679d323212332c80b014e1b8403886f91096320c332866708261a046478c9d0ac63f140598ef48ccf029c37086f910961eec3408b731f4a3f1413a80e68ccb0e1c30ac13102a2335c5b591f716d901c633081530cce199424a88f100e209d430a466782a6199424a88f100e201bc13a83ff16de17b45b646658dee1a0c309893f0c5519863408cba8cbb1a045f7410d8e0a176408646539ed234c2316c553048118ae2f48241015205fc2489251053a05321b9c0db06e61e841914625800a0fd414a83d30c271a1457345878d0630d22a7c4d31f6914367c48c4c8763158c37083b082b720c40ad44bd852a0f721a2c345057d0ec63088e990966193c1d88586895b2c9c46c8c4a89031a145754469892a13ea226c68317210f4e6fa84a107a510c68a18ae087a7238c478402588223c0c1a884cd0d9a00920a7c6cf029d039e20a80e686d700b41b540718f4601c21e8c5dd0a190f3e01986528797186445f41b381161daa0c6c56d0e5d04de09b81b281f303e40c643a782321df21c7c4d525310e162a1846886b30d641e8436b803e0f2a1b2c0ff12d10576250815c829720c40a5435190620d42172cb1107fd0ade3418b68855b02c41564005889a0012124c0ab06d508ae8c08fbd09a645fa002c8a7045643dc124800507b60dd40cb87b0845708ac124c43107e20922135c6cf0ade15b436d83a8849310a405388c722d908ae1c586f107b6061615c83cf07a608ac124876326a6061416a424987b61bc415c838b079e0924134c0e10ebd09261ed838b0de20ae41e783d3045604241728265070a1b6c11f846b1002199210fc6cf0e5e053e1c6814f04d21d92101c67b191107061f887650381078603a82da83830e9c018836482bf0a541c783f10752051c155407182be01c48c9829f0c49058637e8ecd10960d643c181e1065503ce5fc8b531f0a28aa054c49109f5029e05485b90c261974053872b01e5029e32e80f3082a02a402d836d037e058406d80a709020caa0dfc36d002a0a440b541618cba12b432e805b015203cc20a836d02c205ac13a81bf177a087c25c41bf80b6087c0df876f10aa1bf437086dd181506fe99c8fa51795036630880d882d74aec178832282c31c8c054854f004605840788699056e25720b0c0a901e6008c07581610bbe07020b0c0a909e602a432e80f300b60db420a862b050603ac17e83270a9e144c0b5869d085200240b082dd037e1c640f78195237506fe01186b90d761acc35b8661097a20ac0df81450fdd0586054865d01e60db420a862b050603ac17e83270a9e05ac161805b0e8e1bf442583870852144c00480eb0046092433391bb02e2080c389826b0ac20584316416b8a9e0db40b587d309d2421a3e9c41512ba016c21482c301d6008c12482030ccf089c0f481a88407080c0c491ba8c5b016c2bf8b9d113218b469a40ad882a02b415640f38cba249c079462b8fb24aea0b0c62b09e103ce309865d015202140798160843f199c10f472982fe1044394479396f63e1464b472985360e3c0a383aa8e4716bc054465d8c262d0a1c7c6cd071a0e3c24391d68cb70dd416f82dd00c60d4c3c9461587fe2dc228bc6d5236107062db81c10a2e229206bc0d718b1184e2a980a888cf0e1c8ea8b04884f154c5864247848e2b2c3408ace848f1a143448c0c820b05ac082801108ad02a612380a900460b6614a85d10d9a119a054c4050152091c21382d882b7196c2e886cd02b5109e02d83f5916a0a341b682f107e20b5a16cc0a905b219ac32e42d98c26091c011928720a6233c1c78466848f185405482471702199c5bf82d907ea249a16cc6151706091e30a86f7123e091c49386150809091e30a84b7084e091c36e82d8848f185405482468c2b02a437b866d0cd618545db82410cda19ac5db89270cd6228230ac66b0cda02a437b87290e4609046bd866b0cda016c37b824118161b8437e884b0f761f4c335866d00b6302c1b68f75017d0b9e45e86150d062c3c64282e7186d1ca639187290e3e240c45587298152249c335866d00b6302c54c88210d1622a2391c613015219ac39486e10cba0b6616c84950fc204c439147298cd6228a309c66b0cda02a4309462f882a24ba16cc62f12420b621fac6f71702199c1208b7e85b318bc66987290c5e02a402d88fd0cce0db41fa813705b124ce09d8eb2915719ac33680a9115635ea493c13706da297c148866f065518be394866b0cda02a43178415126a249c4998bb6926b1054335866d1a5e24ce1b68291125f02fc19580ad24e5249e37b8241082a19ac33680a900b6302c6bd86e10dfa212c3dd8e551f4a1a0c098827501ce343a454c4ad115118be39480a900b618bc09b836d05b30a447a382f105ae069c16c44bf88f212fa451c05b11791ca63948b830e52228c490c6f7123f0904202491997ca1a1456048a38e52228c66b8a6302762462451c05b17c23e1451147298152) (q (ReplayFast.packedGroup 6 0xa643668c4682673aec21e813108e60d0a05fc071014e02fc2d381330dc21be442587bb090104ce06c813304c71bdc3164133885a02fe37b80bf00e2036431685a70f26296a05fc263014e01c406c80bf0265098e2d38070817f169c2d580bf0d0232b46528f19191d02fe06881bf0dc215c42858627017e09d437d884b0f761a047d28b7281b303642d58070837f0254048842f064d03665a181bf00e20a2c06c8683233e212c3e680d110aa1ddc14d8f891875036606c8263037d0a2e06c89270515036639580710516169c06c82e682d70a44173836d02d50a2e03880d1037e467c42a877710961f3405386830d022e3c96d82751f120baa0dfc613037e249c641412d82a204b412041bf80e2320c37b814f8482036606881be804b0564012407180e20a7c0a784d901b101c6233828b029e1b8403880a70df6212c1c387cd0d021a1458d8a0d164e2b7c2a391f688cf0364145829f056f0fc415b86c91c7d0bae3408586853f053c06c8071014e0a2c14f82eb0dc21bec429876110961a1423384ad24561a14592848715b912b634289ff1412121e2b181a088cf2b645038f311631073e14d81ce85d720c416c429f8dc2029c37d884b0d020a7c2fa856318d2068637081a0853f30fc4598f3114f50a2e06c8e8b01b21cac3408802839f073c8ea41a1834219e422042638d02161c6838f3114dd053e2da80d902b2053c13183d30942179c24a828b053e001a131c07101b2053c1758159004a1a143418b0b140a3cc456b414f81b201c40a7827f0959053e06c81590f46098c0c6814f10c1098e586872b01b303642aa8262876316f4120426381b2098c2a9890c840b29dc53e84b314b9036606c82050762249c55743b181b2098c10286e1014e1bec42592db04ea1a1434184fb124e11cc2338b0681b3081437b862d01b10b9e14880ac81b3081417382630dc2029c37d884b0d062e245c580d907062d6a173c20504c6029c96d827523da0ec438b85df0d0a1a0c24382e7015b02b4939448784ea17443058bb9037e12e21d8c20504c6029c96d82752496246c2e8860b17720ec43428683090e12e658b8b08890f10540df43b1879e121a173c6e1014e1bec424880f10a21d643428683160a2bdc17383b1160d121e2e884fb0d9613fc24342638b6a098c1028071014e12e40ae8a1d0c2a2e7c11a8f2d16b9185624a8f050dc21bec42586150c4a2ecc5d386110ace11045b04625846a17b47968b5e8c2b1254250806f0292055c40291d6819f033c4b844b984c601c425c8a190d062e3411a8f2d16b5098e2da8071014e4b6c13a820509721b8437d884b0f7647a409888f10d06098c534868b19f5098e37080710d06029c96d8275040a47b425c86fb10961eec8f4813111e2212413186150d16342468086110ace402a30aca6d0bda29aa131c6e100e2029c96d8275040a12e437d884b0f7647a409888f104c606ac37086fb10961f344218683146e1a2c61944b9840a0bae2dc891a840b081417586150c4a1a042aa84b88c4b1554312461585d6081437080a70df6212c1c386150d022e845cc85bd16fe41d42aa8b8e8c2b0bac2aa86830dc201c405386fb10964b6c13a868110aa1ddc3e68b0d082a1852175c20500e21bdc17586370d021fdc79687a48c6f0bac10286e100e2029c37d88550eee1a043d386f71a4e29ec3de841b0f4918966788f8514dd0bae3408205014e0bac5d88ba11732158c3418fa91e1a2e3a175c681040a1b8403880a70df621543bb884b0f9a1eec1bd92db04ea1a143128b1b16622c9c2b18adf1d320baa312c683082a219430acf89186908162da8204895b1a043428a0d0d162cc2102c205095a01c22faca850d163522256c681014e12b43fb8f2d16c512b637086fb10961f343dd91e90d0212b4549854718b112b6340868b153d081603885b5014e1b842dc85f50df6212c3e682050d021a142568b3115be068417586750cf219622fac5f504ea4b6c3408bba8beb054c07386810d0634520e7d1f708e604c40e784cc89b30a5416c85bd093713ec00d802f0aaa127a240c685155628049568ae8856f1b6420884f5051a0db471f8f3502aa0cac1b980b68407326410141338dc21bec42587bb0d022dcc52992ad191d01c609980710dc2029c37c885110921d6440786610c4a0adc240868515d22b9439b83b108e63c1448743f5828e16142398350856f1984038829b23da0fd20e7c6cd039d052e24a83d3031a17d42554025829620c414d8025039e491424d876484ff05641f884f48267198403881330aa6184a099c8310e5101c615b8071014e198426c86e10df2212440788510eb2212c1c3813316da2d9c5b591d5076211cc7828b748267188c37086f91092203c428875910961eec8f48fa504ea012434291ed0c2a4ab40998c73191225046488611096609fc8054615948e293452583b114a9136633084d90d062da4342849514be2aaa26cc623014e1b8437c88510eb2212c3dd884923d23e94098827511e247b48f480490d0a1a0c638893d18fe321452486110966402c099827f8c9e15a431b825b04fd0e76259847309b10ade03880a7073a16e42a986e10df2212c15b87bb0dc20dec63e80d9255a29321cec0710b72222c3409045191d0e3647f91ec80e301c4330817f8b7a246a06cc3870ac64754483883c80e3) (ReplayFast.packedGroup 6 0x12637480e8804b01240128c16809301242d5804900da01c426c802500e201dc34280cf13fa2b145548d8b158d033e03b892700d901de024817f00d901c62da8049804a029c024807100da01dc342889d05b101de05f841105160a6c0988151028e05541a884730dfe212c1c3858517a62fdc513823502c247b484d407180ee01c40248025019e2d445fb86f71f0a0362067c07100ee012401280a70dfe214c3b080f304c6033c0538025009201c403b8263021a3e14519410d81e6098c37f88530ec248ac51340f38dee2d245e98f850c5a288206cc62d1451033e9158a1680ef01c40248025014e1bfc42588550f761ddc340824717ae301c5a980f317f23c3472a86af026221d41cc4071804a012403684a1092a179c053868500e22d445648289021a04c40a481571e76201403b4071814e009437f88530ec20124036868500e22afc0ae922b13f901c605380250dfe212c3dd87831092012425084950b4e179c144807101b20434098814902ae033c4028b4d254a37d2086c1c12535033e36f84a10bce04c40a481570b1220146fa82751e7e285c06785ed169d03660128b4917aa42047828bd90c224a7c5e04071892a179c0a99155248a01bc847406d804a1a046074049814e0094024806d00e21bdc37f8683089a212c5f5841105360e1c14c83ab24961b341b99249099a04b46c940718dee1a0c2268beb16963e145128071029e2fb2038c6ff10960e1c42486df0ac647542398f0517e2184494f8bc280db009422680250092249c37b86850d0623ec3158ac280931974012c0250aaa01b2012c10d009200944ea82d8804b04340388025009222dc16c406d804a01c40368049021a1b84053811f0df6212c42a87cd0eee036462e81691665036606c82351e5a24b416c40d9911a0b6205fc4a102b2052a036c0491d160432024c071021a188c01286e1014e2ef437d837b23fe212c09887bb1f4a09d4036813300921f5c478843080db01c40128bbd0dc2029c37d884b0f763e9413a83870f9a0dec8ff8131021a188c0b58049125a10c44788c43250e174406c80bf0d961b344028c53189a05d412b40498dc21bec42587bb1f4a21543bb87cd00da01220b5cfa504ea0dec4a68af31846321c18488f10812324c0d592870ba202fc40286cb0d9a442464f413395e6295c7c28c9311e2321a086c6e1021a029c37d88550eee212c3e6802500e204cc6328b3902d3106c8cc8305086d04ce0388025202d0436216802580e21b84053810d026610440b4829b004a0a2c098814702aa0d44239816b0df6212c42a87cd070e1ddc7c48585188505ae01280a71926484414c416982d604cc15b813302d60bfc038811f04fe05a437080a70df621543bb88490f86212c1c387cd039e34a462e83830836210c8cc83b5076e10e410b81ad05de074c3d591f71389073e05382351b7e106c63641698dc2029c37d88490f86212c3e68a9b14fe290c1c1841b108646641da85db076e085c08c82ef247a05a2024c6e10df621543bb884b0f9a4b6c1bd91ff0092106c8cc87c7086d04ce038816b021a33040e78555177a0dec37080a719821bec42a877723fe04cc09d8d290f7a106c62141338dc2029c66086fb10aa1ddc42587cd02662ef20e7cbbd039e16d45de837b0dc2029c37d884b0f9a47fc2a3868b18b9073e2da86e1014e1bec42588550eee1f34099d2db152a290c20d91991e5a10dc11b87d4821b01c40b586e1039e029c37d884b070e0a7413f829f0f9a104442a877705363e2452182e7188604340998c5285cf029c37d88530ec248ac62e429f80e205ac0e7829d1ea60a7c17382b71a150b9e11a8f2d18710a7e038816b039e0a747a98687053e0adc6b8429f8d0e08d47968c64853b01c40b5829d124e1b8405386fb10961eec5de8f53255a194a14ec5b502d6249c0b58071039e0a7437080a70df6214c3b08a712456342a14ec07102d6073c37080a70df6214c3b08687153648ac6b841cf82d6249c14e416b80e21b840538415023e1bec42587bb0f9a0bac0b585eb0166081c0d5884318d905ae14f81cf0b4e01c405384150e562ef496d827523da05aa14fc1cf0b2601c408f86e1014e1bec42588490f861f3417f82e7053e30e2173c1cf0b261b8408f80a70df621243e1884b0f9a0bfc038868718ca0a7e1c1841b108646641da894310fa0bba0e7c29f05ce047c03886e1014e1bec42588550eee0e1c3e68415039e2ef496d82751f12313405fc563017e47520e7c6e1014e1bec42a877710960e1c3e6829b039e1432175c13102a2226a173c071053e34fc20a86f724a618aa14fc07106c2347214ec0711eb5070614e8006823f01c466040d98aca2c7c05fcbb908e6219a038c6e1017e029c37d88550eee01c42c985a7053e03642d58685038223146df8b350dc21bec42487c3109608d408f89fe8383281c58c8ad9046a208a06cc0d904c6070208fc7cd0836210c796820d023d0a7e06c81c10dee06863168926823f1f343708383108606841db811f0aca20920e0c1c10d0240520e0c0710b56029c06c80bf03821a044688dbf153e08d46b941c18dc21bec42a877710961eec43286810e562eea05fc0bf0d0a2bd205fc07101b202fc068866110620a2c0aa814706a2122c0e0428b85360eac14586cd213d0a66098815507e90a2e14d88310756))))) (q (q (q (ReplayFast.packedGroup 6 0x482c17940f389a20bd2071c20d05d102fe8f680a981e608ac05484fb082a0db427740a9845602a427d822b092611cc07980a70ba2492c36686bf04721b541e785df01c602fa11cc2ed0dfd08ae48d80f2838b1b7c36e899c81e70714054896f014e08e425786f910a61d84123822b04aa11cc26680f30c32095c68685ed12fe090c68242578d063304552922b1aed095625786f910a61d8411588510eae09543418d85232a33aa123c239038a02a405384fb095e1be4428875708e6091c67f82559a324654664424b924e105a123c5fd0af61a0c8d54243877e01ba11cc5a7038908ae6a58ca124562a2a10fc567253d07164938005014e2c1455781c7038a1a147cc421187c619da0dec2550379062e1f1818a8417001455741c782763adc44786f8838b3e9c50841ad92de00920c2c73d11e5060e2fd83c5096623720bfc7170655059e5018ac1255a2ab20afc1950c090566349877282ab33dc04e8b20824f08742fb40bf900a198a024c04918021b8c60940498dca1b9c6a9400580920014008815507161bc40c2404987b60552002c0051f820552002c15507b600140b3815507b6241413f870b024d00160aa81c7000a04fc05f8049097a15542e140bf82aa012405f81c7000a04fa0a8c4990999050e68f8d3909663342024c3f100923f041f88049038e050c1f88049038e001430e8d10828f05ac1bc41438286001600281c702a10016002829502b20f4c25e8151120a1c2c1ed8df7024e15544864127828e0844158812682b300148dc8005052a05441ed8df702b2057c02e927282bf0fcc0af4005800a05fc0a883f102cf084415881671bee26bc0a3870b024d05fe0bf85b502a20fc40bf8b0d0306439c4f0418382b237dc14291f50e2206341328e4f0716004430686db02e6090c2ab88b903520b14167811f079905fe58685550dee109c2e14167850a004436c8239042205ec15a82c1058a459415481a902ce049e379838b00221b64132823902f609a42c58127006e11b42d04169838a090a0b0c2c10d45054e36f86dd1a9904160a9810482ab0fc402441539ef63d5a082cf7b1afd03e628d82a481c31a24591404980920214070829523da0552070c1610022104402485c102d10126070804901f20a5424d82d881f300440b08411009216fc0b4404982c21044082861d094e058408291f10d86054c1d4841104ce0a4c00884130e22012430e80e10b62231c214871703064c4414582cf058a068c0c985190d463a042a2817f0d3603ac07c84d122ce128c23183d116aa220c14440f9880203e20c1c161020a47c436181530752104413382930022104c38880490c3a03842d888c708521c5c0c1825706ce0ddc160831d043e06b488184a307a21a7c15d81cf041608ac0e08132845746048a98fbd208244d429e833709ed06b60d68e310a61087e24e8839035b092c115417fa10a4404857903d101a225207cd18122a641048b0833901f1054e008816108221c4408280490c3a03842d888c708520e8c0ce817f006a0dac41f916d0496129a082c16108220044082827f02d104160ce8161074604140a98155a0a605fa0a9c01102c210440b4410582c203841d18155028e0e8408287170e161b6445382db0566170c37783c91c4a227a082c1610822041413f8b0c820b058407083a302aa49cc14640e18b7616d414c816102b200442098711035a087c1d482cf0d461514082815301c21a6a0a9c15902c21c5c2d381050dea1c440d6801108260a6410f83a9059e1a8c2a28285048e09fc24b818d085209ac310833a820b058438b81590532091c38881ad0022104c10f83a9059e148c3518285092e06342d384290d32009471a81530db60aec2758104843f10a410f80251c6a054a0d6c01102c2056413f8299031a169c209870b0db206b437a818304d6087c1d486d1050a188214eca8509662a620c1c18301aa06a20d6c1610e2e056414c8247031a169c008842908261c2c38886d9107e009471a815304d6087c1d489170b5206b2123ce25048d0a660ac827f051b05842088b0c85170b3c0414289826619a454f427f852a174436683a884af1a8c29f86028497092c7db84d522f9092e26b84d11f71065e0b581970cd612fa123c26b0995085e0128d10829f3dc40a790fa839f461c8c184d51f7d07063228643226506ee6308cb50836302207cc53b01f104ce0998d74835b42ec32f41978cd619b4697417589be1d7437c416182c213d4146836d116a4d9c0ce82d482d705ac0ba8d3282c3058430e90e721ad05fe16f834505b505860088161052a05a20bac47908fa344a0b5c47b08fa33da0b4c025027d05861d286cd0ba2054409f415381aa24020a8c0110049020e04191fa81b3152406c8454829f134c87e414b87a21774071803682934d5c6b141339ace17b46aa41059af235b42f68d5a80230fb487b81050816065c00883ac825b092c22b410587da0bcc32883ed081606ec1ba812d0e420412096c40b25b9047e35185570a9a0d540ff886901e104363d68f3309a64004000810d03aa417a086d06b09a641b2079c61b099903a6074884080db01b4322864722ed01b68948643225d00461f7872108160b3c0368457089e47d44e380111bf503a60c3852881b314947b740cf99b6123c66e4077807a00ec000407185864222036c1971d71) (ReplayFast.packedGroup 6 0x3a5474b907d069a03cc885803f0c0e149c79c90eb22560c7c18d80fb042614dc0479123223a0cbc9d540f380260444023907d1d2a3a5c1908f38814301548948013033a3e3c0c485ab071a428a02ac5bd0025011e74b8e950026011c80e811100aa0284023901d002607ec74a8e971e69028605180b8808f011c86581eb00263a5474b8f38808f03cc875819d1f1e00ec07a8047224e004c0e885fd021e1e3c3c692fb24fe4b4c39380a1099e14642c6910f03121184851912902321f9a079c6070025039689783352245011e02380f5071d011e0098189214606740e885fd1f1e181c875842b074a1e3a020c72701ea24aa009c0e51d2a3a5c00990eb03ea07cc0ce91c6802744b4079901d01ca074402091270026133c023912908b606747c787270f3e1d0c17f92591cb644bc34f836f2245011e80e80f7008e074426784e91f1e1c9c3a292d30a420282079c0e50236010489380131d2a3a5c3e492bd03e207ec0f482ff21d61c6435090cb041a44b434e9123011644bc07f8335096a03cc1c540e58236044407285270699039600980e5010a3e3a072d01d00ea046c02080e50062007409190cb03c2001416e811d05ce059208ec013099e1c9c3a292d301ea010489380470a3202840ea811c81cb03940f080050b29046e0c490a3225601048938013033a139c7c791290a6a076c00984e7254d01062768013823a06747c7811b224e07f402083730025010608d9127022214641a683792039004e0c490a3002616c466a811b224e164c020845b072101062c9819d1f1e046c893804101f601e43a18779075244a41af912b019e14dc41b43a9833a3e3c08d9127008203ec03c82ab0e8507f60098e97033a3e3c07d83a903f607f471643a98236449c0ce8f8f0082074480e837901421d4c1d2d2fb07433b8c89643798222146428e905710ba207c8954013802610140ce8f8f02360dcc893401381ca0624851819d1f1e066c87585c30236449c3118373008203ec2c9811100f21d0c3a2925924d61c1c3cd8013090a146441c912902db0a6442d41458a3220e2090c4d52259046e0ce8f8f023606248518145071a44a208dc12101ca067408d849d0b6209041c9411b8b26051489481892146046c08ec19b21d5046e7c7852d203a148c895837909aa14d422f80f5108a14641d084bb11e6083c3a184b124d61de43cd816d0a06046c08e86e50c221a3c32643a19f1e03d401d85f882430484851812321960e842c982150eda4b4c07291d30a32066c0ce90eb1f1e03ec2968b2b20390e8609090a3028a44a40ce8f8f071b44b426a859919a9051602e80e51d2a3a5c3f18461093e14641c690cb028a0e4c01881250242428c1d086171c7a3a6c37485c2874311847188451098e2074895859301de14cc10a85c70eda49dc28282fd1de10e4e002886c828b0514011912c828b0514072805d0fc6118414d849e871b039402e87e30126048c230838d14750e46894845d06be44aa1c7c19d1f1d039608880e50b1a16e441c9129033a3bfc2d38cd50b320624851438ba25213a47c74383861606121bcc4430e4d039628c858d224e06747c7857b033643ac072837389ae44b2072c0fb06e6010403c87430e8a49ac38380e5090644a422c80130a860e242c9859f0f36428a1b9c041099e139c03c91290e8a1c1c072436f86060c2c88e826722150dae39c90ca86a307644929292868b064c85141118216044416e409f8e8a4b4c04f43439c1e383438c4207840e0b8478e429386fa1bfc4578e470526215219dc291017d0ce67588926864f39c4907431d8aca04ec40c429384ea1ddc431413587c2155409a8292861f03ec414430988ba14741e1901b01410c1627684fa85e30ef417842f5806e1cec88242f39a060092177c6e9099101c630b86e900e108e61c387bb04710bb637d86dd19cd0bae08a87f485d301dc03c42b38a760aca173d1d70c323dba16cc06b011e14d495a414982923542160d08d267d0ade2148008856703f4198838e855749ac92c85990a761ed43f3422588de143a0ccc0f106de08940cc40a987ba02a2154c8f101510a7e018801d05410a6629d9128852b33440868a808423172c01b41578e7600dc2c586c702ad06f638285dd1bcd05f610881bd0e160f1a0abc39302ad04d614a817d07ca0aac211813485270a4c1ba80850d2e4b0c2db429385260a6214ac29523d90a6e829928711810a5614b829485330dd46fd85450d36484c15a818b25850a5615c84c30e76264c47f417d92de37ec2a2817d079623820bec2970de623fc39d817d24260f5a149c6f11e0a0ae4485428d88d202fa145c34b2206475a02bc4151cb9006602b80188513158c371830e847b0d7c11e8530850b0ae47e8427f87220eea0abc57511f1018604080b102ae125c030426b86464d9c16a426984aa00920a6c283051e053441542659f6a061481d412d881e0fdc0964255a16e095212bd1810c9244d212ac02504ae19b431182550809095e002825684ab154c12a42578d02405c12b8bbd182e41fc63686fb25b6212c31485a7088235641ad85671ad5095e5de8d3f038e2a9212ac005014e239c343824304ea1a0496d8bf2848702fc1218d15048f02fc1b042438d0e1e4211cc13b073e18c47b6422b800a239a0adc29b02b5042608480ed08520ae49098e890592)) (q (ReplayFast.packedGroup 6 0x2e4893804b004e44ac29b8213011e3e3c07d93aa808702e4013912b00da15142a1854d018240740c98042818344a48938027225614dc009907103260404851809b14be04540b6912d0cbe065a036c093008a02e4013912b0a6e023c009907102223a5c2af85eb0a62064c0f690a3089642c408a91230b86164c2be405d93ca1122022c06d1f1e017427981110b2600fc894883f065a150c01780f1008a432c114912506660d040729122808b01b47c7805d09e6064c85180c1004e44ac05c912708ba004c83881d30b8e0e9c22487fd008a0f0c3c58519023a028a036c0c1002641c405c91270096009c89585370196133c03c874309ce01b489440cb8172449c1b980b900ea01742c9832d0026449c1178111019644a42a1883f005e03c407181a88197004c838804b018201e43a18027225614dc254806d98a20aac85180cb22461a7c036912c81c7009c895822703f2059202ec0c1002641c405c91270096009c895805d2146038c7c780f3023644a477f83c08237167c1b98cd481e7004c83880b9224e012c013912b0a6e133c03c874324b2216c273912881cb1a7c89740e380ba0d12065c11106660cbc19a9125223a44bc04a81fe80bb032c1968027225602e4893845d002641c40258213011e0454949883b01c63e3c02e901d0076448c197911d05ae0c64133403b84b20b3c885825d00764472071d1c50e9203ca05cc1e92146004c83880b9252649fc3c7811b03ae030421585fd01c6133c013912b0222017480e852d0fca157c1b6854501c9075e0f490a30172004c8388115004e44ac29b8213011e39842be80f703ad02e62c980b883d3038c0c98f8f225a135489481b78b3e4892071c11b03d6432c04980e3044e06dc013912b0a6e084c00990710222019401e80fb00f21d0c3a492590ef2030c384832d047603c42a28543225e44a422f88eb226217b4347850681c7004c83890a301c63e3c01e80fb00f21d0c93582ab03d1038e27680272256010c80e866f0a5a038c66a85a70b62090421f41eb804e44ac0099071022e171c39c84491f1e1dec93f819321461f9c0f4d293225207862c9922483af4074891836d0fc9046e009907103a20764337901c821f407404cc51d13590156968936c80831ea41b287ae80770c5417b40278236026480e805521d6004c83881d9021e449c02580270a3200ec7c78eff0081046e02a90eb0426026480e801320e2150407b811109ce16442c9859f0232428c3b6835125a617f408d855e8133149c04c41d580ce06e603290a3036f064c7c7409980aa43ac088802709ce0d7c2d5883880ab004c838810f224e012c0888e951d2e015480e85410a4e187c2469129099e13cc89681b7225e02642ea41b78a4e150434e81f71efa144204cd2cf1f1d01560d181b70132043c8938f8f01ea015408c91c50e920e8202acf8f0b26043c893801322523bfc17480550e8506de0879127002641c40c790a3022a164489482990fce16643ba87f110b61344896416d8fce16643ba87f110b5059600990710446089c1b590ea824b068c8754119802641c42c9859f0c66428a087c4ed083e15042918027091a43aa050c089002641c40888115043a398491d832d0eda1f2c969885921d5010e009907103b2010c8518115041e01742c980a10ed205042bd810f0a322164152874f0bfa1de427985c30bda1ccc89490b92271043e851805d041e004c83880e3224e147415285fd09e6028a071c593214602e691292a68147044441c92a681430174009907103b203dc08887530f1e216421585190a3a17f489384e3254d0176009907125261db4969851f10b100ee28c801320e2148c293811b224e40743a9875525a6022407b927f0e120174865803b032625548518593252501760099071022e043c07185ed042a0d12026d293214500ee894806b002641c40888299042600fc9b6923b065a428c113881e804f44a42a081111d2a3a5c013803b1f1e13cc2af805d203a013405c80a3062500ee0139129002641c403a80fb01e61d0c3a492590e1200ec0e881d9203a19bc77f82ab17b6428a01dc111024a449c89685d5225e1a7c10981192246207c050803a824b150408884ed0abe04762fe87de81e7004c1409070804f44a4117801320e2432c08b81d3041a009c7c7803d01f604743c7878d25f6498c03c81b901e63bfa08ec22f2252009c7c780fb002641c401e90cb041a074c2a08111047617f42af84cf09da01e439c91270e8617b402ad25902d9009e865854100260444279855f0c02015480e804d004e02da08dc01320e214642938859203904661a483552246028489240f38b8a46ca050c0ff133501762fe805d0c0e43aa02ec0890a7601ac00990710222084c07b81d9105208ec196878f103e49fc113863b2145015600990710086022429d806b0bfa045c10c81d70c0e43ac07b810f10ae20a43c682ff065a498c0dc81b70b8a0b8c28a86412239011e2e38730807f16641a2403b84524492009c04700263a5474b80a1007e015401d912700ba163423083930fc6443c09285e3047a28ec30b8e3c8077004c0ce8f8f007e407401d80f50c0e43ac079912b0a6e117428e81192196047408d87fa823b048c89580470a0217140e6411ba5f623ca08cc1d5061103ce00980a100aa16ac1af403f8222004c023819d1f1e) (q (ReplayFast.packedGroup 6 0x134024812903520fdc036c29107ce085a026c19f03121b142aa86d50d9a16d42de805f151a185c2d5834b0596004c02680a71f6a45e48ba9171215a14dc2cc81da809b067c09885b50aaa16f493982750b5616fc819804d1c8a348c69e8cf7028613e48b9404d8b6a15542df8d870b7a49cc03e85b50b5616fc2de85550daa180403683a3177a2eb45c98b9b174613e423c84b3231101262da85550b7a017c93982750d8a1b543668a8d0c2e16ac1a582cb0c36186430584650b7e004c303807300f200dc09580251b0e012403d807d123a043414a8aa3151e29cc02684f908f2462203ec005170901ee03d8cd119b2299418e8be680f72474086829514e628c4544847906f60a2203cc6170696008c03c81c50dfe212c3dd8005012e008c1cb8471073e232c4384079812225b4086889280e71b3430b861b0c3211940398037030e0fca039c12f0256065432d405fa14a16fc2de824100be25bc2de85b50b561b1436a860100da01ae002824a80a735142e840138b7a155436a80130ba213ec36286cd0d7e014c2da8a8c8027155413a82cf058a0b4414885bf0202499c2d585b503261c7c303905300c600142aa92210b7a004c120870300d601e403980a70f6e420a03cd0f1204a076483b4073866e097c039902f201a40e47f880ff042614dc67e85990ece18fc05d407382aa01cc04e8303172604ec83d407396022c4c55c8479130901ae03580a715462a3c5398a1309f240e48a5830322b901ae8a6915f2076094473e833707a9018e16082f680bb06c411a8da91b4a17bc2f884390876107418681ae80ab3ac419d404d951212cc53240478d9618d426540458bd6105405982070651008601a8021054100fe2728596807b00f458c8d2911661a0c19c8cee807b1a14694403b80c60d4c0b04027a31a45b200bc01309ce00fa009c03b1f1e01148938373002e004c838803b1f1e00f401f87970231005e00b8045224e00ec1b98f8e802f004c838803b1f1e00f403e8027225614dc026803f008e0e240198045224e117400b90eb0e861de428083c30b8a432c11081c9049a033a026c03f008e0e240108045224e009c89581111d2a3a5c28c851d00f64072023c543007d011602281e1007d011601d8f8f007e005c87580272256004c83881111d2a3a5c2a19225008a428c026901d01ea187c28c8537043a0464050876d2196498c023404d8a5a016403d4045836e00fe00b90eb031e00ec8519129004e44ac00990711f1e00f4022804d007e23aa026cf8f024244a2022d2a72145010e025885b007f1fb43f891c50e9a01cc91d403b824a005e10980272256004c83880b9224e012c0228017099e13cc2738f8f225203ec03c92fb05b1005e02280b9224e084c013912b002641c40358017203a03dc28e885901f21d4c3a785ed24fe030c94981b8802f011405c8213004e44ac0099071002e44a402a82d9007e49fc0268efe802f0174021857b008a009c89580b9224e11740099071009614dc109808f02223a5474b80990b26167c08c90a3238a019c08a824f002e15f407d91231f1e0d9c01d403f808a004c83880b9224e012c10980272256015416c92b125f600fa035c05d008615ec0228027225602e4893845d002641c402585370426028c80e80b72252015416c806b25624bec93b850108f200fe03c88eb007e3e3a05bc027225614dc009907102223a5474b80990b26167c08c90a30eda049c93b85fd028a1402051c45d0a3a216480d8500813320fc2358021006601ec297806d03da0f6203dc839016e1e646f7406d9e721c6438d85c280d70114013912b0a6e084c047806b00aa4db202ec043004e44ac05c912708ba004c83890cb0b8e11243bd877f24fe01ec1e185190a3a11e480e87391f1e064c18981012146086c05182148087004c83880b9224e012c013912b0086432c08b81d30b8e01740a040438172449c10980272256004c8388e951d2e010c2fe80f9203a026407d80ff1f1e448c0368f388133010c04c90a3032618042fe8045002641c405c91270096009c89585370426023c7c78065061e4ad40e892fb025201e45bb84fd1dfe15dc41f4099808618042fe8045002641c405c91270096009c89585370426023c08a8a0b1cc207442c98599225220fc019846b07b101360c9803f0099015605c9127004e44ac29b801320e203ec7c78193214644b408a84d102d9010e05c9127004e44ac00990711d2a3a5c021822720ae428c08a8099203a14bc02a80fb01fe3e3c89186a100db0db40f6931080ab004c838811500ce14640228027225602e4893845d0a6e084c0478e6126da164c2cc92772252140441f85ed031a34b2021c093008a02e48938027225614dc109808f008601b406080cb00aa3e3c03283a52569015602a901d008a009c89585370426023c189819326220aec85182ff06c6019c9489122819703fc118823325ae448a060c043017201b453c80c101fe08dc89183751495030605c806d03aa297402280272256449c22e801320e2012c29b8213011e044495a936d0ed249dc0a08113022a072485185c5032614040a28efe80ab011405c9127004e44ac29b8213011e004c83880f70a3a075402a406da24e009c895801320e2044403784c5039212ac00e8113016e043a021c0b9002601b40219255232501b6022801320e2) (ReplayFast.packedGroup 6 0x16c443f405784ea201c2b1879523aa182c3148473099a221a007cfc1001100362dd8008801700242dd808b0112264400687d10eb6077c005400d8e7e002e00288ec8013000c44880fb12a603e44e48dad0f024bb408489308007000c49880fb0006254c00288e5001222ec045808d0e7e044413687cd026209d43ee885f12f21a0c4f740098202000e07d85bf0012000c1f4808b011e022476e903900164362004c9370006256421482b70116023c04489110836437c81f81ed03de1c6c6e681188007000c0048089011a003400790270236015a007c089011a046c214400da502002e0f7800a8013000c00486d301124cbc0f181911e4a0be405680eb0386173413786eb0dda1ba40c091e313d600340078057203e192481e405792b224dc20d8910801f410c8258ff70b3217ea006c009015a177c997800b83da38b2001c00900160644004800b03c6022c04482f904ce0bec06d80ef006a09c4748865513d6478c001800d0c92003c7fc400385f609c404580890006401a006c2fb04e2022c04490030007000c266811880170024007869080130294004810d03660224047808d2056002c81f92170bc1002e047810d01120024006904f01da015c0d986731fe6002c06480c5018e04742c98959126e25f420d816f0d060562006c5b100120224047810d0366235481f80570ce63fcc4d38599208e00342e08e80801b0224047800d00160314063863f0cae408c1d98adb055d03b6047810d011200246f584152161029602b8009021a06cc0478089011a40ac07780ed0149043608f8089001202343488dd700ae105408e90b10219047e02b811f1bca02b402b80090116023c0448fff023a16944ac8937137e264420d8da5122220543b88ffd0e7e0f7c476411f80ae39c208ec9a7139a17b44df411b87d6409208cc9df02271a044fa4009882a397400482a30e362bb4059808b011e24dc4df897d1322369440a86870ee2277c39f815b11d9002638d8008821b19cc30486d30dd648cc2d0822501da072a004c1ef082a1b4c0048718815b39c4793920c8013023c044808d0e0a0a8c0048dd7015a37aa004c2a3246e1c1405992810c1e0bf400480ef0a2503ee07d85bf021902b679380ac821f1b1c151410d81f603e607c801313b103ee07d810d021e24c4047808b01f6043408789b9022626346d288150ee2042639f81088227043407d810f137217b42d389a0821f001408741119be61cfa087c9bf0b7616c408788150ee2044c39f8110822717b446b41118bda248a087c08b011e36942f68982821b03ec4e489ab0b62265c2b3808b011e00142e48bb5102a1dc439f803c81f703ec4fa86850d06230c0de897c81f71c1407d88910bbe27bc340851713b103ee07d8109800a239207dc0fb1176040634289ee81f703ec1ad898c81f7022c04481df0f024bb439f893081f31a044f740f781a200140df40f39dc20b4410040e587322ed2071d15b22d210d487e40d79c02380c38c40598946016419540b58fb602d2065d3390079030e70e857e81833db409880e704ea4b6205dc05b0df502e602d86fe816f1a04671403f8e363c14177803f007502b63828326815315e40b440a3a3da02a2050c4a1115902761f3827e813300ac08f407d80da01f4671409785220ce405f407d9f820904493807d1e0a13ec13a8099012e2c0204cc0a705da212c3dd9339185a1a1456a40979f82160203ecfc10482249c25b849511ee33b2036cce300da249c48c406d80fa2464148806c80fb05743584073a4a2026c89f891280e30dc42a2813680d73f2c558403d81ae00f403585c118bd01ae01e806b01520a4404c406b807a3994619868318b900f606b806b002a317c01e8c2b00e2316c335800516c2071c1208a3c80e30054035807d007a035c782824108e628f44c2807280d7035c035807118b501ae03e80051f822d845e48fa50f723f045e4800516c200542d8806a80fb01f413a809701332b743428c5c812f035c00a8eb1015901f60398015007a28f409d827500fa317c38d8015007a035c27d84731d663eb489d407d802a00f400280a7038e2d8200ac5bb18be035c615800516c200545e486e100fa316c33586f910961eec7ba9055055101f600282e516c1005606b807d0a72035c00a87f280fb16ec62f805b01ae30ac62d85a718920a2c25983e722e901ee0e3803c80f30ff48b64073800a2d82038c6e90e361324782859709ca11842d882ef00e247b2036c92706da0c14317406b989200f42b1900b0c22317202fc3e71dbd013e78384d31df901360598415065239c46f440498a32091a01dc6170dd21744782871b12160b0c17740138ab2004c2ec8555009213f4746803a809315ac232403b8aaa3dba017cfad0075004e02485550d7e004c1fb804e8027012435f91d70aaa16d42de8053093e00bc8e985d10b7e004c0268241000a4b0c2ae859502ee1c3a026c5ab0b6a15542de846500921af435f85d123ae474c02680250b7e0a44688404d8026181c36a80110bca165402f40498aaa16f42da84650b5616fc00986070daa01242e891d723a6013400883b10b2a0fdc02fc1a906ea06d40be89ba809f17442df806c809b01242aa85b50b7a3884009804d00120424027404d8daa16fc1d8806b1e7101262df85bd048216d42aa85bd00be49cc2df80130c0e)))) (q (q (ReplayFast.packedGroup 6 0x21641968e8f0e9d01f60c7805380fa11142738011006a014c03e844509ce00d402086d50dae3af476a87e908c212748108ddd0a320e0c741407d9c4e00d404385991dae139c912807c810f00d404386d30dae170c27384ed1dae09f476a40878daa1b5c2ac8555093a01f600880739daa014e26b8ede806b21cc6c8821d006a014c26784e709da36cc6d885990a76216c3f691c524761ffc6c640538da61b5c2e180530dae1b4c2e185550daa12746d88147002212a40398747014e05d201ac873006a1112039c05b01721d7426f40358b2636446d584e7043a019c0208da7034a067c6cb8d8d01fe48ec3b9927f24ea48d40208da70e1a1a8c01a863f0d32195c6cf833125aa489c1ae8d9b1b460bfc6da403580821c343518da7147638c401a8db707ce20d429b8d9f0662022a029c6d50dae15642aa8011093a014c6dd4045808201146ec8dcf06023752036c04101fa03d46ec405f80823b2c75180fd07ce0fdc42384291ddd016676a852d1bb9013e03a804f00a7014c23a8db280a7134426a8db080830dd40208025014e017a020c36d0da61b5409f401199d602dc0138053110a00441d7800500821a1403e8aac808301f45de40118082338c05380250482004403686e10df612dc42587bb00b21a145de898f25b5016655681671f4a47a457c8275026214e41544053910a02b467140418b4602b4229403f852e010201ccea500721e24817403ba0420162017ca430d0a27fa013c5b10b82009c1ba800500e61c6c36a802f0e0a00fc16684c90d6a00ec8f3829b2192105a01dc71b004e00fc16684c90d7e475c360803b005e3f041bb8375000a004c0608f73017644f472b88b9110206a201fc0270076414c1b38fc1007e0afc1fe82da80771c6c16782d3136100be01383751f8210a4013837520a60d9c7e0803f057e44e401780130d3e014c1e285fb007606ea029c08f230500ee2f68086805f414c01383671f8200fc15f802f24de170401383750e3600bc16684c90d820ddc009803b017622e40f38e5c8077009c167905306ce3f0401f82bf06ea004c214803a805f00bc01383751f8210a2017c3fd005d00ee0c184a9018500be829802706ce3f0401f82bf06ea1c6c26486bf00a6475c2dd802f0f82170401d829b119e025406f84a50302060c960867d121100ee009800520a6009c7e084a90e36132435f805323ae174416785bb005e17043e086c106ce00fc15f803b013206a40b1913d0187033c34f81cf011f023c0994099a0ae060201dc02706ea3f042e0803f030500be2e0871b09921afc8eb91d30056009c1b3871b09921afc2e882cf057605c411681230351009e38d80130d463f04061807509e6042c0ce91fb0fc216c41fe90b503460f2c01d85d3094a1b0436186bf053617448eb8099005e11cc291852b09fa009c06980e3192e080c2bf88090eae136c067402781a6004c0678133096617ec01340c381861c6c82986a31f8220d41fe82dc81871c6c39283fd0e360b7401782de81833dcc34a40bb81b23a3422a40ad92260db4148892726ce4aec12040a581962ed204fc4690b85017605c88550eee212c40983870f761e0c02b919b013e2ed45bd8b65143a23a402e843c813f4ce4477408f8382095a020c151017d00a604680288007000c020408d800618e2045c003256902268b8854f22e9018e0e983a680af015c6b680870b82336a02bc06300ae0224597405780ae358c0458d25011a3ac47c28a90811b015c19d8d6280af1bdc02b8d250117021c2dc8cda810f021c6b6808d0116358a046c0871ada0ff40028baf0b763f042d890b91a4a30146a38d6708fa0dec2f9408b8b62351c1fe8005175e16ec7e091f11a4a301435f856323ae174423982750185021e0448087165d02263428d6a810f00145d7808b15223e146928089010d022e37b84cf0482021a044c2910519021e6b186811ad5015e6b680570d0e341202bc57b0dee021c0028056810f09a402d85551abe1a2459786ff082a02cc4258ddf104e1eec1c386a70d5e021c5d780c10c624b9a043c7eb04d1018e0028bae80af34945488baf027639546b64045808a0c1c1858ea8808b39ec1818e7e80733a941ac83072229003e31f80a70ce1003604f828080172ed489d80e4801304c40224003822627d400180a7001220bc42686fe8013000c0048433004a00344f5800f0016000c0048433004a185c8f682bd0006029c047808d26f23dcc8ac400f800600242198025001a27ac37b80870116023c046800f0c161a9435586ad0176212c3dd87cd1026277c36a803923da043c13a80530796172440884090732015c19e88c880af001446d400f800600242198025001a27ac047808d0cfe1a344ef8003001210cc179400d8006002436e80bb13be212c342868300261e0c461897d139a3ac46d688968013044c4ef8003014e00240018097001e37ec044808d001a4adc1a7902c801b00246fd854520a6000c3908097001a023c04683cb1dee018c8ac400f8006023c04480a7017e13ec29187e52099003600288ed00121c84045808d06ea24dc39f826d0f9e09d409691df12de225c90389df132209e41ad88c280171a0c4ba400980160024425400b8006029c37f40098f9a0014466873f1229000e49b80090006002c002886b0e7e1f3c8ef800d10f6003c4378fa500ae) (q (ReplayFast.packedGroup 6 0x2e442587bb04564ce413b827b04ea4b7c2a9801110aa1ddc1d790e71a7e27cc97285b5011a36146bb879d09661ef418b8750803b1774382802521cd003611582690172212c3dd884900ae005c99c800d0c5200ca006c00d0b4e1a046ac400d84d202e442587bb0456005c0f28131001a0e1c2a9801100ae434c3118d2107ce05ec01081a8802f1a04636400d833a003413480b910960e1c2a9801100ae434c115807510a21d5c3dd805b09c21a04318933918850036134800d003a00ac0188553045602e442887571096016c87380070ade11cc0d182611c9209d41f381730256487c11483cd05920112006c075001a11cc1348553002202e4428875700b61382006c2690172212c1c385530022015c869822b0f76439c006827500a20a0c3409339000e310a006d0e7001a02cc0e690e704d20ebc02d80b910961eec115855300220e5c05983e7007e015c42887570f9a012c1709367002e096c8c88419080601341cd905b070200a2026c3e70326173c25586810fad00a603a84e100d211dc23f808d00521db419885d7032642a2025c2690aa6439c05580b3016202e442583870022434c02d80b507ce420c86d82d705720ac40d19139000e43fc8ba81d3040900fe18a82c9002e44648b8908321b64534034825b04f611dc08b833700510036873800d06da05fa006d0e704560e5c2a982690172212c1c3801100ae434c3e68f370a620634284810b009a00fc19282e10019001e2f38e25000d01162f383e700220b7c03a8081033a001c020c47309c100fe1b690e680671b7c10f40218b56008c01083e70572462c22381a30f61008601e8033004600142d3803f004209d402e402180460f9c01081a306da0344135403f807a00cc43c916501ba010401080d1004600fc12182490bba20b201fc139105616bc1e8848c8067008c04e802100660a3c1b4824301621e12019c023008a00cc2ba85af007d01160118041006e15cc1228253077203c42608e0a808303dc010c023000a169c01e8021005a006c01582a10486052c02040218b4e008c01e8021072a010602b804100871ecc5dd40418172212c1c38689142a2aec1048b228043169c011817b0de6016c121835707ce0a7c01082f5010216bc00880410b3a0222020c023007f28ec705403d804600fc3f5824d176a00f405c884b0f9a1eec02086890d0e2cd40048d0c808309346b9803f845e4ae405c4025881a1c84012403b8172002a004d33903ca09d400440018002055a01ac001235900960008718803320cc285881a801b2e745418f2b1889002e011802512de09d40118013006a029c37f884b0f76001437b800b001a185c012861914761afc36588530ec237ec1ba8545242617fc117815f01a500360118013006a004405386ff10a21d5c4258387000a1bdc0568241007e17448eb828704ea11cc00c84e1008200ec02b80a70dfe214c3b085ff11ea11cc00683ff0f8a2abc2d6852b09f9003605386ff10960e1c01287870b0a00341fb903a80831bfc42587bb00d63e9403d8a28807710f443b4035804a008c050802307ee004c6fd872106ea15148fd92150849008e012825521ae0fdc074401f88fa0042007c3610f223452001c0051775000600080410e1a1a8a000c003034e0002001c001010a3b7c00186d30022000438986d50e2a1c3436b800f1dae134476a819d0b86068c0c9843f01ae164c7318e270a3201649498d4310b1003e00186d300823af400087130e2a1c3436b854b001e3b540ce85c30346064c08580d70b26398c713855f009603fc1098067022a4a4c28c876d0ee649fc969927510b237742938edb0f52117429b8ed1011a077412c860f1d59003e00086d50dae4b2a001c6d50da61b5c2ac855500223b7c24e8ed5014e05aa000c00f0dae1b5400180530d721acc369849d0aaa057c23090210a5a1f8c00f80410e2a00ec0d2819f05f6011401a80770b86164c0ca806d0a32008c1098dd3030a1d0c6e2800124d648ea011c1851b95000e029800f006a000c01186d70daa1b4c008855502d6135c0ca8e3904860b0c02f4023801e004401a80530006135c0d28e7300a6003c0cf8011006a000c26b87130e2a1c341a18213001e1b4c36b85c30b26014c0ca8011006a000c26b82810e8649ac91d8e388007069402086d30dae3b0c73480fd000615542e181950b26067c71791b51c0d000e0d28e690d661b4c36b86b90006057c41c819f020e381c0068de28007010c00185371e9a3be2001c1a51cd2010c2a8855d00823b0c032804f1e023bf401180031dca0d5407882291c9a0e1477c85c70b06067c703404f80821c3483c4043809e0042007c053006a010438686a309da139c2678195033e069403980fd008601fc01187490e9649d4396800f00fa38cc7048e6d0f523ba41aa85b70452018c728407d80fe1d2c93a92fb0e8603f4032853b05660aac70d8e1504261ea40ee8e2b05e2387a021c7130e2a1c347838efd1c72010c1a1407380823b0c7628e231bfa010e29d85990085014e01a805300fa398c039855b00823af4032870d09ce1a8c76f8ed7004614ec0ff80031da101ce03e8e6300a600d436a86d70022021c2aa849d00e5021e008821300823af407e80650e261b5438a870d0da61b5c2e181890b3e05e475a80d71dae134c76a849d0a46146402c82bb1db6) (ReplayFast.packedGroup 6 0x561fc865a802312cc00840138bbe015a007c027015900262df80130003002434080011b0500360008fee80170004082400980023622003c0011a21000e334801080030064007824308d20064007800d07ce000c16d8019001e090c00384970912000c00d800d07ce16e401d88510eae016c00885e700020ae415885a700520efc1084007803200341f3800300b616e400885a7000e0ae489c8088800f00640078003001a0f9c16d40038032003c121800d07ce02040ce8193000612ac00a80068007064c00c800b001e090c00683e7010206740c685b500061cec14285a700124c4403a801b0b7200ec428875700b60044000847309ba0a743db80248007006c00b800b000600044448945046a270a00dc1a30032002c0078243001a0f9c004801b092e040c02d804924de09940f191ea8037002c00782430032179c712800d07ce000c2ab87010a9a066c07581990955005e00c800d07ce016c87f400f801e005c02d80050012002c001801901e60b1a00bc0170031003e0078023001e002405c884b0f7600aa007c0190036003c8eb8347008d003e007800907e60064248802104ea02e442587bb003a0e6402d83e70016002400780bd2076006c73e8381073e49f41d780030af623fc0b990ad005a234c87f402d83b20c44210402580b60f9c841401b801e008405c884b0f7609d4098839f0012082a007c0a10031002600482430522003a004c025003216d4005800d0b72169c00d829105060f9c14782750172212c3dd8011000a0004052802f031a00b439d81ab17b60a140048a1b267228fa004c00102a6001405c884b0f76029442987610f0600c401993390732312c63186ad0d5e0dfc00440338006000400580050fee17fa018c003000a00041cf897116e500be00c800d0172212c3dd87830016000c002800102620efc1cf83d116e6286c5b1840700ad00b600d828f05060064012860d001a0634095882a804b00642da800d07ce006c14882750172212c3dd800b0006001400080930122222446f839f01aa463a00dc0190bce025c00680b910a21d5c02d85b90b4e0044000801b0052018401240299c4a26641ce89d2804b00642dc85a7003644e404b8025003216d400683e70172212c3dd85b90022002c0018005000204c42c6819b033a053c3fb81e518d1009600c80250b6a006400682b1031a00dc39d82b5012e169c00082bb01520522012c019001a0f9c2f380b910a21d5c02d85b900220db416a8075033a064c2e780410995006e00c92e50019005615885ce8017009400c85a7002a000c0178001005a006c005805b000a32745d08d4f0d0a2c9c1498c4a802b0064018802d0052125c00a80390c1600bc00d800b01722124002800113c22eec11f80332192015a01cc0190036002c2c9802d0052122494140158032006c00580310b2600b40148489250600c40178001003200b40148497003624a411f90c900ae17b400a4031805e00046be801b001600a405c88510eae11cc008805b232900a60148019019a15b42b5802d0bd23cdc01680190bd2389400d86a90d9e1b0400580af0c1a0ac4991923104e500a601680190bd23894014814d0ada0332014c275005e000400d800b0172212c3dd8005005100be131802d80361bdc120802e803716e400c40178b66002a001c01b00ae008400180b910961eec00b80050032000409e8ab703ca04c403788f50d2900ae002800104ea00a609e9339156d006e0148017803600840018005026a005a014c5c5004a006400085a70291006e01083e1000600640028001005a025400d809107e6128415088b106ea00e2012c5b50031000e0018021801a0062001c40d06d202e41f0884b0f9a000c13a8021064609ac17093670316106420180248007025c05c884b0f76000401293390005009604b800118d1006600c8097005200640158025026200bc01e8e48805f0004278402b8002001402140298032025c0008d34803300a400c83af035a09d41ff80208033029c01f80b910961eec010801904ea4ce401480450dee0e7c09d8031005d006601484fb0052028c05f802b0dee027c01480bf0056028c02284730ff2015c05c884b070e15fc2b0849923da1bdc00c916e808b3fd4591403f95a21a1460b40318482154c888402b802600a600090d6804b3954010401d803a249c0028fce804300145de9069003a00044938002803b0014000800300aa3f3a00bcaaf00e202e442587bb017e09d499c9110801b16e400540098172212440788510eb2016c1d784b30c96193c2cd833f054e4904175400184d2001400480b9109609d434386810f7600045de93391871002612180018aa6004411582690172212c3e687bb00b6439c00b86810002002462685a7109e310c23e8260800300743408017001a08ac13480b910961eec873862307a2290c4468a872672079406882750262027415692e50c42000200ec681045609a405c884b003a169c11c8d3e803b1a046ac80178d02005c11582690172212c3dd90e70042251c0f2801c8043005c13480b910960e1c2a980111b32003411587bb00b6439c098802526720082012c131002e439c13a80e715490086621801d00de11cc130401d909e290a00bc0170d0209a405c884b0f7608ac99c837d0aa600441c38d990dbe003442486290c7a15a400e881704d2))) (q (ReplayFast.packedGroup 3 0x1400480151ca604ec1bd801b00021af400b8a9f001a004c01290d6800b00144738bba8037006c6be86811b0900362f6800c800347c400040258b1e0002011c6eb000100861fe8000803b1c6c000401ba1720002006c0010e36009c6b9800d000635d437490b4801b00340008fc1037610a403c40119a6a03840008593013642e47408d3b0022000c8ba40198b620002007cfc10001003600085c1001e00042df871d06ea020c00640158b820002007c00107f642e40068375034637ec069854d242500360008fc100021cd400a400b8b760002003c027000300040038001001e002a000c0010342003200bc01f0be5) (q (ReplayFast.packedGroup 1 0x5400d8009001a000c00e80010046002c6908c03003e0dec3448ee116521d0401a89331515003600c8d508013002c0048c0f0d02305a004c0150022) (ReplayFast.packedGroup 0 0x840078007000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36869 : (runProg 6 (evenMask 217) (s36869,get4 s36869 0) p36869).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1.H1 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4717 := (m.poolC true [52, 62] [2] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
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
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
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
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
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
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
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
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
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
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h47 h54 h63 h64 h76 h84 h93 h104 h108 h116 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u40 := (R u104 Z2030 104)
  have u44 := (R u108 Z2242 108)
  have u111 := (R u47 Z2401 47)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have good : Claims4 f s36869 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3670,Z6924,(R u1 Z4 1)⟩,⟨Z700,Z4924,Z700,Z700⟩,⟨Z1461,Z5479,Z1461,Z1461⟩,⟨(R u108 (R u104 Z2491 104) 108),(R Z6130 u28 28),(R u108 (R u104 Z2491 104) 108),(R u108 (R u104 Z2491 104) 108)⟩⟩,⟨⟨(R u84 (R u76 Z181 76) 84),Z4090,(R Z7130 u28 28),(R u84 (R u76 Z181 76) 84)⟩,⟨(R Z890 u20 20),Z5019,(R Z890 u20 20),(R Z890 u20 20)⟩,⟨Z1729,Z5601,Z1729,Z1729⟩,⟨(R u62 (R u54 Z2777 54) 62),Z6360,(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩⟩,⟨⟨(R u71 Z361 71),Z4340,Z7454,(R u71 Z361 71)⟩,⟨Z1077,Z5256,Z1077,Z1077⟩,⟨Z1893,Z5725,Z1893,Z1893⟩,⟨(R u108 Z3116 108),Z6626,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z545,Z4554,(R Z7780 u116 116),Z545⟩,⟨(R u57 Z1245 57),Z5358,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z5859 u63 63) u117 117) u127 127),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3451,Z6795,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3760,Z6964,(R u65 Z23 65)⟩,⟨(R u71 Z733 71),Z4953,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1578 u63 63),(R Z5514 u93 93),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R Z2556 u117 117),Z6188,(R Z2556 u117 117),(R Z2556 u117 117)⟩⟩,⟨⟨Z269,Z4204,(R Z7200 u116 116),Z269⟩,⟨Z915,(R (R Z5050 u63 63) u127 127),Z915,Z915⟩,⟨Z1761,(R (R Z5624 u63 63) u127 127),Z1761,Z1761⟩,⟨(R u120 (R u104 Z2924 104) 120),Z6428,(R u120 (R u104 Z2924 104) 120),(R u120 (R u104 Z2924 104) 120)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4386 u93 93),Z7577,(R u65 Z415 65)⟩,⟨Z1119,Z5275,Z1119,Z1119⟩,⟨(R u54 Z1943 54),(R (R Z5760 u63 63) u127 127),(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨(R u126 (R u120 Z3305 120) 126),Z6720,(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨(R u76 Z589 76),Z4615,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1320,Z5384,Z1320,Z1320⟩,⟨(R Z2241 u111 111),Z5980,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3503,Z6822,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3839,(R Z7007 u116 116),(R u1 Z39 1)⟩,⟨(R u76 Z785 76),(R Z4974 u93 93),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1637,(R Z5546 u93 93),Z1637,Z1637⟩,⟨Z2616,Z6240,Z2616,Z2616⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4250 u63 63) u127 127),Z7299,(R u7 Z305 7)⟩,⟨(R u84 Z997 84),Z5210,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1802,(R (R (R Z5649 u63 63) u117 117) u127 127),Z1802,Z1802⟩,⟨(R u121 Z2956 121),Z6500,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z462 u12 12),Z4431,Z7622,(R Z462 u12 12)⟩,⟨(R u7 Z1149 7),(R Z5308 u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u104 (R u71 Z2007 71) 104),(R (R Z5788 u63 63) u127 127),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨Z3341,Z6748,Z3341,Z3341⟩⟩,⟨⟨Z629,(R (R Z4648 u63 63) u127 127),Z629,Z629⟩,⟨Z1374,(R Z5418 u93 93),Z1374,Z1374⟩,⟨(R u108 (R u76 Z2288 76) 108),Z6030,(R u108 (R u76 Z2288 76) 108),(R u108 (R u76 Z2288 76) 108)⟩,⟨Z3570,Z6856,Z3570,Z3570⟩⟩⟩,⟨⟨⟨Z87,Z3931,Z7061,Z87⟩,⟨(R u1 Z825 1),Z4997,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u65 Z1689 65),(R (R (R Z5571 u63 63) u93 93) u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2663 u116 116),Z6308,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4300 u117 117),Z7370,(R u71 Z325 71)⟩,⟨Z1023,(R (R Z5231 u93 93) u117 117),Z1023,Z1023⟩,⟨(R (R Z1844 u40 40) u44 44),Z5696,(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨(R u57 Z3022 57),(R (R Z6564 u28 28) u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z486,Z4478,(R Z7703 u116 116),Z486⟩,⟨(R (R Z1207 u20 20) u56 56),(R Z5333 u93 93),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨Z2083,Z5826,Z2083,Z2083⟩,⟨Z3388,Z6768,Z3388,Z3388⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z4692 u63 63) u127 127),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u84 Z1425 84),Z5444,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u126 Z2386 126),Z6068,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3619,(R Z6891 u28 28),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3712,Z6934,(R u1 Z10 1)⟩,⟨Z704,Z4928,Z704,Z704⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5493 u63 63) u127 127),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u104 Z2500 104),Z6142,(R u104 Z2500 104),(R u104 Z2500 104)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4100,(R Z7150 u116 116),(R u7 (R u1 Z195 1) 7)⟩,⟨Z897,Z5027,Z897,Z897⟩,⟨Z1743,Z5608,Z1743,Z1743⟩,⟨(R u62 (R u54 Z2790 54) 62),Z6372,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4356 u117 117),(R Z7472 u116 116),(R u71 Z366 71)⟩,⟨(R u54 Z1083 54),Z5260,(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨Z1898,Z5733,Z1898,Z1898⟩,⟨(R u126 Z3198 126),(R Z6648 u116 116),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u108 (R u76 Z576 76) 108),(R Z4576 u117 117),Z7797,(R u108 (R u76 Z576 76) 108)⟩,⟨(R u57 Z1254 57),Z5363,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u108 Z2166 108),(R (R (R Z5871 u63 63) u117 117) u127 127),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3458,(R Z6804 u116 116),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3784,Z6975,(R u65 Z27 65)⟩,⟨(R u71 Z745 71),Z4959,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z5522 u93 93),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R u54 Z2567 54),(R Z6196 u28 28),(R u54 Z2567 54),(R u54 Z2567 54)⟩⟩,⟨⟨Z288,Z4216,(R Z7238 u28 28),Z288⟩,⟨(R Z940 u20 20),Z5193,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1765,Z5630,Z1765,Z1765⟩,⟨(R u57 Z2941 57),Z6450,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4400 u93 93),(R Z7590 u28 28),(R u65 Z424 65)⟩,⟨(R Z1127 u118 118),(R (R Z5284 u63 63) u127 127),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z1957,(R Z5770 u117 117),Z1957,Z1957⟩,⟨Z3319,Z6725,Z3319,Z3319⟩⟩,⟨⟨(R u76 Z593 76),(R (R Z4620 u63 63) u127 127),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1338,Z5391,Z1338,Z1338⟩,⟨(R u108 Z2273 108),Z5988,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3519,Z6832,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3858,(R Z7020 u116 116),(R u1 Z43 1)⟩,⟨(R u76 Z795 76),Z4980,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1642,(R Z5552 u93 93),Z1642,Z1642⟩,⟨Z2632,(R Z6256 u28 28),Z2632,Z2632⟩⟩,⟨⟨(R u7 Z310 7),(R Z4259 u93 93),Z7313,(R u7 Z310 7)⟩,⟨(R u84 Z1002 84),Z5215,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1815,(R (R Z5662 u63 63) u127 127),Z1815,Z1815⟩,⟨(R u121 Z2960 121),Z6512,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u76 Z470 76),Z4452,(R Z7645 u28 28),(R u76 Z470 76)⟩,⟨(R u71 Z1165 71),Z5314,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2019 71),Z5796,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3355,Z6752,Z3355,Z3355⟩⟩,⟨⟨Z647,Z4667,Z647,Z647⟩,⟨Z1384,(R Z5424 u93 93),Z1384,Z1384⟩,⟨(R (R Z2320 u46 46) u61 61),Z6040,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3579,Z6863,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4056,Z7073,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u65 Z849 65),Z5003,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1698 65),(R (R (R Z5576 u63 63) u93 93) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2669,Z6318,Z2669,Z2669⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4309 u63 63) u127 127),(R Z7409 u116 116),(R u71 Z329 71)⟩,⟨Z1034,Z5237,Z1034,Z1034⟩,⟨(R u104 Z1851 104),(R Z5703 u117 117),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u121 Z3046 121),Z6574,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z515 u12 12),(R Z4500 u117 117),(R Z7734 u28 28),(R Z515 u12 12)⟩,⟨(R u84 Z1219 84),Z5341,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u57 Z2097 57),(R Z5833 u117 117),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3415,Z6772,Z3415,Z3415⟩⟩,⟨⟨Z683,(R (R Z4706 u63 63) u127 127),Z683,Z683⟩,⟨(R u84 Z1429 84),(R (R Z5453 u63 63) u127 127),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u126 Z2393 126),Z6076,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3644,Z6895,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3733,Z6938,(R u1 Z15 1)⟩,⟨(R u7 Z713 7),(R Z4933 u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u126 Z1544 126),(R Z5499 u117 117),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u57 Z2518 57),Z6168,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4115,(R Z7161 u116 116),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z903 84),(R (R Z5035 u63 63) u127 127),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1752,Z5612,Z1752,Z1752⟩,⟨(R Z2848 u56 56),Z6404,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R (R Z4367 u63 63) u127 127),(R Z7502 u28 28),(R u104 (R u71 Z370 71) 104)⟩,⟨Z1103,(R Z5264 u117 117),Z1103,Z1103⟩,⟨(R Z1920 u117 117),(R Z5739 u117 117),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u126 Z3203 126),(R Z6712 u116 116),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u76 Z580 76),(R (R Z4587 u63 63) u127 127),(R Z7832 u116 116),(R u76 Z580 76)⟩,⟨(R u121 Z1276 121),(R Z5369 u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2187,Z5962,Z2187,Z2187⟩,⟨Z3472,Z6809,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3821,Z6983,(R u65 Z31 65)⟩,⟨Z772,Z4964,Z772,Z772⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5534 u93 93),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u54 Z2579 54),Z6204,(R u54 Z2579 54),(R u54 Z2579 54)⟩⟩,⟨⟨Z292,Z4232,Z7265,Z292⟩,⟨(R u84 Z945 84),Z5201,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1771,(R Z5634 u117 117),Z1771,Z1771⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6460,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z440,(R Z4415 u93 93),Z7597,Z440⟩,⟨(R u7 Z1135 7),Z5292,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z1975 u118 118),(R Z5775 u117 117),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z3323,Z6732,Z3323,Z3323⟩⟩,⟨⟨Z609,Z4632,Z609,Z609⟩,⟨Z1355,Z5397,Z1355,Z1355⟩,⟨(R u108 (R u76 Z2278 76) 108),Z5998,(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨Z3546,(R Z6841 u28 28),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3862,Z7037,(R u65 Z64 65)⟩,⟨Z800,Z4984,Z800,Z800⟩,⟨Z1655,(R Z5561 u93 93),Z1655,Z1655⟩,⟨Z2652,Z6266,Z2652,Z2652⟩⟩,⟨⟨(R u7 Z316 7),Z4272,(R Z7333 u28 28),(R u7 Z316 7)⟩,⟨(R u84 Z1010 84),(R (R Z5221 u63 63) u127 127),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1821,Z5670,Z1821,Z1821⟩,⟨(R u121 Z2964 121),(R Z6534 u28 28),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u76 Z478 76),Z4462,Z7654,(R u76 Z478 76)⟩,⟨(R u71 Z1172 71),Z5320,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u120 (R u104 Z2064 104) 120),(R (R Z5806 u63 63) u127 127),(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,⟨Z3373,Z6756,Z3373,Z3373⟩⟩,⟨⟨Z652,Z4674,Z652,Z652⟩,⟨Z1390,Z5431,Z1390,Z1390⟩,⟨(R Z2344 u111 111),Z6048,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3595,(R Z6883 u116 116),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4068 u93 93),(R Z7097 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u65 Z856 65),(R Z5008 u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1704 65),Z5587,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2691 u20 20) u56 56),Z6328,(R (R Z2691 u20 20) u56 56),(R (R Z2691 u20 20) u56 56)⟩⟩,⟨⟨(R u71 Z333 71),Z4318,(R Z7424 u28 28),(R u71 Z333 71)⟩,⟨Z1047,Z5242,Z1047,Z1047⟩,⟨(R u108 Z1859 108),Z5711,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u121 Z3059 121),(R Z6596 u116 116),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u76 Z520 76),Z4514,(R (R Z7746 u28 28) u116 116),(R u76 Z520 76)⟩,⟨(R u120 Z1223 120),Z5345,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u121 Z2121 121),(R Z5839 u117 117),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3427,(R Z6783 u28 28),Z3427,Z3427⟩⟩,⟨⟨Z689,(R Z4716 u117 117),Z689,Z689⟩,⟨(R u84 (R u76 Z1434 76) 84),Z5459,(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨(R u47 Z2405 47),Z6104,(R u47 Z2405 47),(R u47 Z2405 47)⟩,⟨Z3651,(R Z6907 u28 28),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3754,(R Z6949 u28 28),(R u65 Z19 65)⟩,⟨(R u47 (R u7 Z720 7) 47),Z4941,(R u47 (R u7 Z720 7) 47),(R u47 (R u7 Z720 7) 47)⟩,⟨Z1553,(R (R Z5508 u63 63) u127 127),Z1553,Z1553⟩,⟨(R u121 Z2541 121),Z6180,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z247,(R (R Z4120 u63 63) u127 127),Z7179,Z247⟩,⟨Z907,Z5042,Z907,Z907⟩,⟨Z1757,Z5617,Z1757,Z1757⟩,⟨(R u120 Z2858 120),Z6416,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4374 u93 93),(R (R Z7529 u28 28) u116 116),(R u1 Z398 1)⟩,⟨Z1108,Z5270,Z1108,Z1108⟩,⟨Z1924,(R (R Z5746 u63 63) u127 127),Z1924,Z1924⟩,⟨(R u126 (R Z3210 u118 118) 126),Z6716,(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩⟩,⟨⟨(R u76 Z584 76),Z4600,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5376,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u47 Z2207 47),Z5972,(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨Z3495,(R Z6816 u116 116),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z35,Z3830,(R Z6995 u28 28),Z35⟩,⟨(R Z779 u12 12),(R Z4969 u93 93),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5538 u93 93) u117 117),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2608 u116 116) u118 118),(R Z6226 u116 116),(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩⟩,⟨⟨Z296,Z4246,Z7294,Z296⟩,⟨(R u84 Z952 84),Z5206,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1790,(R Z5639 u117 117),Z1790,Z1790⟩,⟨(R u121 Z2952 121),(R Z6488 u116 116),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z458,(R (R (R Z4420 u63 63) u93 93) u127 127),Z7612,Z458⟩,⟨(R u7 Z1143 7),(R Z5299 u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1993 7),Z5781,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3328,Z6740,Z3328,Z3328⟩⟩,⟨⟨Z621,Z4643,Z621,Z621⟩,⟨Z1368,(R Z5404 u117 117),Z1368,Z1368⟩,⟨(R u108 (R u76 Z2283 76) 108),Z6008,(R u108 (R u76 Z2283 76) 108),(R u108 (R u76 Z2283 76) 108)⟩,⟨Z3563,Z6849,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3868,Z7056,(R u65 Z68 65)⟩,⟨Z811,Z4989,Z811,Z811⟩,⟨Z1659,(R Z5566 u93 93),Z1659,Z1659⟩,⟨Z2659,Z6292,Z2659,Z2659⟩⟩,⟨⟨(R u71 Z320 71),Z4282,(R Z7356 u28 28),(R u71 Z320 71)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5225 u93 93),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R (R Z1839 u40 40) u44 44),Z5685,(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6544 u28 28),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u76 Z482 76),(R (R Z4467 u63 63) u127 127),(R Z7676 u116 116),(R u76 Z482 76)⟩,⟨Z1182,(R Z5327 u93 93),Z1182,Z1182⟩,⟨(R u120 (R u104 Z2073 104) 120),(R (R (R Z5813 u63 63) u117 117) u127 127),(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,⟨Z3382,Z6763,Z3382,Z3382⟩⟩,⟨⟨Z663,Z4687,Z663,Z663⟩,⟨Z1421,Z5438,Z1421,Z1421⟩,⟨(R u126 Z2377 126),Z6058,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3613,Z6887,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4082,(R Z7116 u116 116),(R Z163 u12 12)⟩,⟨Z882,Z5014,Z882,Z882⟩,⟨Z1723,Z5592,Z1723,Z1723⟩,⟨(R u54 Z2726 54),Z6352,(R u54 Z2726 54),(R u54 Z2726 54)⟩⟩,⟨⟨(R u7 Z337 7),Z4324,(R Z7444 u28 28),(R u7 Z337 7)⟩,⟨(R (R Z1073 u93 93) u117 117),Z5248,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z1879,(R (R Z5716 u63 63) u127 127),Z1879,Z1879⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),Z6606,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u76 Z526 76),Z4547,(R (R Z7757 u28 28) u116 116),(R u76 Z526 76)⟩,⟨Z1235,Z5350,Z1235,Z1235⟩,⟨(R u121 Z2128 121),(R (R Z5852 u63 63) u127 127),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3443,Z6787,Z3443,Z3443⟩⟩,⟨⟨Z693,(R (R Z4730 u63 63) u127 127),Z693,Z693⟩,⟨(R u84 Z1438 84),Z5467,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R (R u47 Z2425 47) u63 63),Z6120,(R (R u47 Z2425 47) u63 63),(R (R u47 Z2425 47) u63 63)⟩,⟨Z3663,Z6919,Z3663,Z3663⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3707,Z6925,(R u1 Z5 1)⟩,⟨Z701,Z4925,Z701,Z701⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5480 u63 63) u127 127),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u104 Z2495 104),(R Z6132 u28 28),(R u104 Z2495 104),(R u104 Z2495 104)⟩⟩,⟨⟨(R u84 (R u76 Z184 76) 84),Z4092,(R (R Z7135 u28 28) u116 116),(R u84 (R u76 Z184 76) 84)⟩,⟨(R u84 Z891 84),(R (R Z5020 u63 63) u127 127),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1734,Z5602,Z1734,Z1734⟩,⟨(R u62 (R u54 Z2780 54) 62),(R Z6362 u28 28),(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩⟩,⟨⟨(R u71 Z362 71),Z4348,(R Z7459 u116 116),(R u71 Z362 71)⟩,⟨Z1079,(R (R Z5257 u63 63) u127 127),Z1079,Z1079⟩,⟨Z1894,(R Z5728 u117 117),Z1894,Z1894⟩,⟨(R Z3119 u116 116),Z6628,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u76 Z573 76),Z4555,Z7781,(R u76 Z573 76)⟩,⟨(R u57 Z1248 57),(R Z5359 u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R Z5862 u63 63) u127 127),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3452,(R Z6796 u28 28),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3762,Z6965,(R u65 Z24 65)⟩,⟨(R u71 Z736 71),Z4954,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1584,(R (R Z5517 u93 93) u117 117),Z1584,Z1584⟩,⟨Z2560,Z6190,Z2560,Z2560⟩⟩,⟨⟨Z270,Z4206,(R Z7217 u28 28),Z270⟩,⟨Z917,(R Z5052 u117 117),Z917,Z917⟩,⟨Z1762,Z5625,Z1762,Z1762⟩,⟨(R u120 (R (R Z2926 u116 116) u118 118) 120),(R Z6442 u116 116),(R u120 (R (R Z2926 u116 116) u118 118) 120),(R u120 (R (R Z2926 u116 116) u118 118) 120)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4387 u93 93),(R Z7578 u28 28),(R u65 Z418 65)⟩,⟨(R Z1124 u118 118),(R (R Z5276 u63 63) u127 127),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u104 Z1951 104),Z5766,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u126 Z3306 126),(R Z6721 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u108 (R u76 Z590 76) 108),Z4616,(R u108 (R u76 Z590 76) 108),(R u108 (R u76 Z590 76) 108)⟩,⟨Z1331,Z5388,Z1331,Z1331⟩,⟨(R u108 Z2269 108),Z5982,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3505,Z6823,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3840,Z7008,(R u1 Z40 1)⟩,⟨Z787,(R (R Z4975 u93 93) u117 117),Z787,Z787⟩,⟨Z1638,(R (R Z5547 u93 93) u117 117),Z1638,Z1638⟩,⟨Z2619,Z6244,Z2619,Z2619⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4251 u63 63) u127 127),Z7300,(R u7 Z306 7)⟩,⟨(R u84 Z998 84),Z5211,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1805,(R (R Z5652 u63 63) u127 127),Z1805,Z1805⟩,⟨(R u121 Z2957 121),Z6502,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z464 u12 12),Z4440,(R Z7633 u28 28),(R Z464 u12 12)⟩,⟨(R u71 Z1158 71),(R (R (R Z5309 u63 63) u117 117) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u104 (R u71 Z2010 71) 104),(R Z5792 u117 117),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨Z3351,Z6749,Z3351,Z3351⟩⟩,⟨⟨Z632,Z4652,Z632,Z632⟩,⟨Z1375,(R Z5420 u93 93),Z1375,Z1375⟩,⟨(R u108 Z2289 108),Z6032,(R u108 Z2289 108),(R u108 Z2289 108)⟩,⟨Z3572,Z6857,Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z88,Z3935,Z7062,Z88⟩,⟨(R u1 Z827 1),(R Z4998 u117 117),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u65 Z1692 65),(R Z5572 u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2664 u116 116),(R Z6310 u28 28),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u71 Z326 71),Z4306,Z7377,(R u71 Z326 71)⟩,⟨Z1025,(R (R (R Z5234 u63 63) u93 93) u127 127),Z1025,Z1025⟩,⟨(R u104 Z1845 104),(R (R Z5697 u63 63) u127 127),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u57 Z3032 57),(R Z6568 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z491,Z4490,Z7705,Z491⟩,⟨(R u84 Z1209 84),(R Z5334 u93 93),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u57 Z2086 57),(R (R Z5827 u63 63) u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3390,(R Z6769 u28 28),Z3390,Z3390⟩⟩,⟨⟨Z679,(R Z4696 u117 117),Z679,Z679⟩,⟨(R u76 Z1426 76),Z5448,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u126 Z2388 126),Z6070,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3620,Z6892,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3713,Z6935,(R u1 Z12 1)⟩,⟨Z705,Z4929,Z705,Z705⟩,⟨(R u126 Z1539 126),Z5494,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2507,Z6148,Z2507,Z2507⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4102,Z7152,(R u7 (R u1 Z205 1) 7)⟩,⟨Z899,(R (R Z5028 u63 63) u127 127),Z899,Z899⟩,⟨Z1744,Z5609,Z1744,Z1744⟩,⟨(R u62 (R u54 Z2792 54) 62),Z6376,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z4362,(R Z7491 u28 28),(R u104 (R u71 Z367 71) 104)⟩,⟨Z1088,Z5261,Z1088,Z1088⟩,⟨Z1899,(R Z5734 u117 117),Z1899,Z1899⟩,⟨(R u126 Z3199 126),Z6652,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u76 Z577 76),Z4582,Z7802,(R u76 Z577 76)⟩,⟨(R u121 Z1265 121),Z5364,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u108 Z2173 108),Z5956,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3469,Z6806,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3789,Z6976,(R u65 Z28 65)⟩,⟨(R u71 Z748 71),Z4960,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z5525 u93 93),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R u54 Z2572 54),Z6198,(R u54 Z2572 54),(R u54 Z2572 54)⟩⟩,⟨⟨Z289,Z4220,(R Z7248 u28 28),Z289⟩,⟨(R Z941 u20 20),Z5195,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1767,(R (R Z5631 u63 63) u127 127),Z1767,Z1767⟩,⟨(R u57 Z2945 57),Z6452,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4404 u93 93),(R Z7591 u28 28),(R u65 Z430 65)⟩,⟨(R Z1128 u118 118),Z5287,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u104 Z1961 104),Z5772,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨Z3320,(R Z6729 u116 116),Z3320,Z3320⟩⟩,⟨⟨Z599,Z4623,Z599,Z599⟩,⟨Z1339,Z5392,Z1339,Z1339⟩,⟨(R u108 (R u76 Z2275 76) 108),(R Z5990 u28 28),(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨Z3521,Z6833,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3859,Z7021,(R u1 Z44 1)⟩,⟨(R u76 Z796 76),Z4981,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1649,(R Z5553 u93 93),Z1649,Z1649⟩,⟨Z2634,Z6260,Z2634,Z2634⟩⟩,⟨⟨(R u7 Z312 7),(R Z4260 u93 93),(R Z7322 u28 28),(R u7 Z312 7)⟩,⟨(R u84 Z1004 84),Z5216,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1816,Z5666,Z1816,Z1816⟩,⟨(R u121 Z2961 121),(R Z6526 u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z472,(R Z4453 u117 117),(R Z7646 u28 28),Z472⟩,⟨(R u71 Z1167 71),Z5316,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2022 71),(R (R Z5801 u63 63) u127 127),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3357,Z6753,Z3357,Z3357⟩⟩,⟨⟨(R Z649 u93 93),(R (R Z4670 u63 63) u127 127),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1386,(R Z5425 u93 93),Z1386,Z1386⟩,⟨Z2330,Z6042,Z2330,Z2330⟩,⟨Z3589,(R Z6867 u116 116),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4059,Z7074,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u65 Z851 65),Z5004,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1700 65),(R (R (R Z5580 u63 63) u93 93) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2674,Z6320,Z2674,Z2674⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4310 u63 63) u127 127),(R Z7413 u28 28),(R u71 Z330 71)⟩,⟨Z1038,Z5238,Z1038,Z1038⟩,⟨(R u108 Z1853 108),(R (R (R Z5704 u63 63) u117 117) u127 127),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u121 Z3047 121),Z6576,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R Z517 u12 12),Z4506,(R Z7735 u28 28),(R Z517 u12 12)⟩,⟨(R u84 Z1220 84),Z5342,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u121 Z2115 121),(R (R (R Z5834 u63 63) u117 117) u127 127),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3422,Z6773,Z3422,Z3422⟩⟩,⟨⟨Z684,(R (R Z4707 u63 63) u127 127),Z684,Z684⟩,⟨(R u76 Z1430 76),Z5454,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u126 Z2394 126),Z6080,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3645,(R Z6899 u116 116),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3735,Z6939,(R u1 Z16 1)⟩,⟨(R u47 (R u7 Z714 7) 47),Z4935,(R u47 (R u7 Z714 7) 47),(R u47 (R u7 Z714 7) 47)⟩,⟨(R u126 Z1545 126),Z5501,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u57 Z2521 57),Z6172,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4116,(R Z7172 u116 116),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z904 84),Z5036,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1754,(R Z5613 u117 117),Z1754,Z1754⟩,⟨(R (R Z2849 u56 56) u63 63),Z6408,(R (R Z2849 u56 56) u63 63),(R (R Z2849 u56 56) u63 63)⟩⟩,⟨⟨Z387,(R (R Z4368 u63 63) u127 127),Z7503,Z387⟩,⟨Z1104,Z5266,Z1104,Z1104⟩,⟨(R Z1921 u117 117),Z5741,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u126 Z3205 126),Z6713,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u108 (R u76 Z581 76) 108),(R (R Z4588 u63 63) u127 127),(R Z7842 u116 116),(R u108 (R u76 Z581 76) 108)⟩,⟨(R u121 Z1277 121),Z5371,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2189,Z5964,Z2189,Z2189⟩,⟨Z3488,Z6810,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3823,Z6985,(R u65 Z32 65)⟩,⟨Z773,(R (R Z4965 u63 63) u127 127),Z773,Z773⟩,⟨Z1606,(R Z5535 u93 93),Z1606,Z1606⟩,⟨(R Z2584 u58 58),Z6206,(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨Z293,Z4234,(R Z7270 u116 116),Z293⟩,⟨(R u84 Z947 84),Z5202,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1773,Z5636,Z1773,Z1773⟩,⟨(R u121 Z2949 121),Z6464,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z446,(R Z4416 u93 93),Z7598,Z446⟩,⟨(R u7 Z1137 7),(R Z5294 u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1977,Z5777,Z1977,Z1977⟩,⟨Z3324,Z6733,Z3324,Z3324⟩⟩,⟨⟨Z615,(R Z4634 u117 117),Z615,Z615⟩,⟨Z1358,Z5398,Z1358,Z1358⟩,⟨(R u108 Z2279 108),Z6002,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3547,(R Z6842 u28 28),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3863,Z7046,(R u65 Z65 65)⟩,⟨(R u76 Z801 76),Z4985,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1656,(R (R Z5562 u93 93) u117 117),Z1656,Z1656⟩,⟨Z2655,Z6268,Z2655,Z2655⟩⟩,⟨⟨(R u7 Z317 7),Z4274,Z7336,(R u7 Z317 7)⟩,⟨(R u84 Z1013 84),(R Z5222 u93 93),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1822,(R (R Z5671 u63 63) u127 127),Z1822,Z1822⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6536 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u76 Z479 76),Z4463,(R Z7658 u116 116),(R u76 Z479 76)⟩,⟨(R u71 Z1174 71),Z5321,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u120 (R u104 Z2068 104) 120),Z5809,(R u120 (R u104 Z2068 104) 120),(R u120 (R u104 Z2068 104) 120)⟩,⟨Z3375,Z6757,Z3375,Z3375⟩⟩,⟨⟨Z653,Z4676,Z653,Z653⟩,⟨Z1391,Z5433,Z1391,Z1391⟩,⟨(R Z2345 u111 111),Z6052,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3596,Z6884,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4072,Z7100,(R u71 (R u65 Z127 65) 71)⟩,⟨Z859,Z5010,Z859,Z859⟩,⟨Z1712,Z5588,Z1712,Z1712⟩,⟨(R u54 Z2722 54),(R Z6342 u116 116),(R u54 Z2722 54),(R u54 Z2722 54)⟩⟩,⟨⟨Z334,Z4319,(R Z7432 u116 116),Z334⟩,⟨Z1049,(R Z5243 u117 117),Z1049,Z1049⟩,⟨(R u108 (R u104 Z1862 104) 108),Z5712,(R u108 (R u104 Z1862 104) 108),(R u108 (R u104 Z1862 104) 108)⟩,⟨(R u121 Z3060 121),Z6600,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u76 Z522 76),Z4530,(R Z7748 u28 28),(R u76 Z522 76)⟩,⟨(R u120 Z1224 120),Z5346,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u121 Z2123 121),(R (R Z5842 u63 63) u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3428,Z6784,Z3428,Z3428⟩⟩,⟨⟨Z690,(R (R (R Z4717 u63 63) u117 117) u127 127),Z690,Z690⟩,⟨(R u84 Z1435 84),(R Z5460 u117 117),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u47 Z2406 47),Z6108,(R u47 Z2406 47),(R u47 Z2406 47)⟩,⟨Z3656,Z6911,Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3756,Z6950,(R u65 Z20 65)⟩,⟨(R u7 Z722 7),Z4946,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1554,(R Z5509 u93 93),Z1554,Z1554⟩,⟨(R u121 Z2542 121),Z6182,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z261,Z4192,Z7181,Z261⟩,⟨Z908,(R Z5043 u117 117),Z908,Z908⟩,⟨Z1758,Z5618,Z1758,Z1758⟩,⟨(R (R Z2877 u117 117) u127 127),Z6420,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4376 u93 93),Z7532,(R u1 Z401 1)⟩,⟨Z1110,Z5271,Z1110,Z1110⟩,⟨(R u54 Z1930 54),(R Z5748 u117 117),(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨(R u126 (R u120 Z3301 120) 126),Z6717,(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R u108 (R u76 Z585 76) 108),Z4603,(R u108 (R u76 Z585 76) 108),(R u108 (R u76 Z585 76) 108)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5380,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R Z2213 u44 44),Z5974,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3498,Z6817,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3833,(R (R Z6999 u28 28) u116 116),(R u1 Z36 1)⟩,⟨(R Z780 u12 12),(R Z4971 u93 93),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z5541 u63 63) u93 93) u127 127),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2611 u118 118),(R Z6228 u116 116),(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨Z297,Z4247,Z7295,Z297⟩,⟨Z958,(R (R Z5207 u63 63) u127 127),Z958,Z958⟩,⟨Z1791,(R (R Z5642 u63 63) u127 127),Z1791,Z1791⟩,⟨(R u121 Z2953 121),Z6492,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z459,Z4424,(R Z7616 u116 116),Z459⟩,⟨(R u7 Z1145 7),Z5301,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u47 (R u7 Z1995 7) 47),(R (R Z5782 u63 63) u127 127),(R u47 (R u7 Z1995 7) 47),(R u47 (R u7 Z1995 7) 47)⟩,⟨Z3333,Z6741,Z3333,Z3333⟩⟩,⟨⟨Z623,Z4644,Z623,Z623⟩,⟨Z1369,(R (R Z5407 u63 63) u127 127),Z1369,Z1369⟩,⟨(R u108 (R u76 Z2284 76) 108),(R Z6022 u116 116),(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,⟨Z3564,Z6850,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3875,(R Z7058 u28 28),(R u65 Z69 65)⟩,⟨(R u1 Z814 1),(R (R Z4990 u63 63) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u1 Z1663 1),(R Z5567 u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2660 u116 116),Z6296,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u71 Z321 71),Z4283,(R (R Z7360 u28 28) u116 116),(R u71 Z321 71)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z5227 u93 93),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R (R Z1840 u40 40) u44 44),(R (R Z5686 u63 63) u127 127),(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨Z3018,(R Z6546 u28 28),Z3018,Z3018⟩⟩,⟨⟨Z483,(R (R Z4468 u63 63) u127 127),(R Z7690 u28 28),Z483⟩,⟨(R Z1203 u20 20),(R Z5329 u93 93),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u120 (R u104 Z2075 104) 120),(R (R Z5816 u63 63) u127 127),(R u120 (R u104 Z2075 104) 120),(R u120 (R u104 Z2075 104) 120)⟩,⟨Z3384,Z6764,Z3384,Z3384⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4688,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u84 Z1422 84),(R Z5439 u117 117),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u126 Z2380 126),Z6060,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3614,Z6888,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4083,(R Z7118 u28 28),(R Z164 u20 20)⟩,⟨Z884,Z5015,Z884,Z884⟩,⟨Z1724,(R (R Z5597 u63 63) u127 127),Z1724,Z1724⟩,⟨(R u54 Z2729 54),Z6354,(R u54 Z2729 54),(R u54 Z2729 54)⟩⟩,⟨⟨(R u7 Z339 7),Z4328,(R Z7445 u28 28),(R u7 Z339 7)⟩,⟨(R (R Z1074 u93 93) u117 117),Z5252,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z1883,Z5718,Z1883,Z1883⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6608,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u76 Z529 76),Z4548,(R (R Z7768 u28 28) u116 116),(R u76 Z529 76)⟩,⟨(R u57 Z1239 57),(R (R Z5351 u63 63) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2136,(R Z5853 u117 117),Z2136,Z2136⟩,⟨Z3445,(R Z6791 u116 116),Z3445,Z3445⟩⟩,⟨⟨Z695,(R (R Z4732 u63 63) u127 127),Z695,Z695⟩,⟨(R u76 Z1439 76),Z5468,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R (R u47 Z2427 47) u63 63),Z6124,(R (R u47 Z2427 47) u63 63),(R (R u47 Z2427 47) u63 63)⟩,⟨Z3665,Z6920,Z3665,Z3665⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3708,Z6926,(R u1 Z6 1)⟩,⟨Z702,Z4926,Z702,Z702⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5487 u63 63) u127 127),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u108 (R u104 Z2497 104) 108),Z6136,(R u108 (R u104 Z2497 104) 108),(R u108 (R u104 Z2497 104) 108)⟩⟩,⟨⟨(R u84 (R u76 Z187 76) 84),Z4098,Z7138,(R u84 (R u76 Z187 76) 84)⟩,⟨(R u84 Z892 84),Z5023,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1735,Z5603,Z1735,Z1735⟩,⟨(R u62 (R u54 Z2781 54) 62),(R Z6364 u28 28),(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩⟩,⟨⟨(R u71 Z363 71),Z4350,Z7461,(R u71 Z363 71)⟩,⟨(R u54 Z1080 54),Z5258,(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨Z1895,(R (R Z5731 u63 63) u127 127),Z1895,Z1895⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6632,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u76 Z574 76),Z4558,(R Z7785 u116 116),(R u76 Z574 76)⟩,⟨(R u57 Z1250 57),Z5361,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z5865 u63 63) u117 117) u127 127),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3454,Z6798,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3763,(R Z6972 u28 28),(R u65 Z25 65)⟩,⟨(R u71 Z739 71),Z4955,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1585,(R Z5519 u93 93),Z1585,Z1585⟩,⟨(R u54 Z2561 54),Z6192,(R u54 Z2561 54),(R u54 Z2561 54)⟩⟩,⟨⟨Z271,Z4208,Z7220,Z271⟩,⟨Z928,(R (R (R Z5053 u63 63) u117 117) u127 127),Z928,Z928⟩,⟨Z1763,Z5626,Z1763,Z1763⟩,⟨(R u57 Z2939 57),(R Z6444 u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4390 u93 93),(R Z7588 u28 28),(R u65 Z421 65)⟩,⟨(R Z1125 u118 118),Z5278,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u104 Z1952 104),(R (R Z5767 u63 63) u127 127),(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨Z3317,Z6723,Z3317,Z3317⟩⟩,⟨⟨(R u108 (R u76 Z591 76) 108),(R (R Z4618 u63 63) u127 127),(R u108 (R u76 Z591 76) 108),(R u108 (R u76 Z591 76) 108)⟩,⟨Z1336,(R (R Z5389 u63 63) u127 127),Z1336,Z1336⟩,⟨(R u108 Z2271 108),Z5984,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3506,(R Z6829 u28 28),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3841,Z7009,(R u1 Z41 1)⟩,⟨(R u76 Z790 76),(R (R (R Z4978 u63 63) u93 93) u127 127),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1639,(R (R (R Z5550 u63 63) u93 93) u127 127),Z1639,Z1639⟩,⟨Z2620,Z6248,Z2620,Z2620⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4252 u63 63) u127 127),Z7301,(R u7 Z308 7)⟩,⟨(R u84 Z999 84),Z5212,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1813,Z5658,Z1813,Z1813⟩,⟨(R u121 Z2958 121),Z6506,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u76 Z467 76),Z4448,Z7634,(R u76 Z467 76)⟩,⟨(R u71 Z1161 71),(R (R Z5312 u63 63) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u104 (R u71 Z2013 71) 104),Z5794,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨Z3352,Z6750,Z3352,Z3352⟩⟩,⟨⟨Z638,Z4654,Z638,Z638⟩,⟨Z1376,(R Z5421 u93 93),Z1376,Z1376⟩,⟨Z2295,Z6034,Z2295,Z2295⟩,⟨Z3574,(R Z6861 u116 116),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3939,Z7070,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u65 Z840 65),Z5000,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1694 65),(R (R Z5573 u93 93) u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2665,(R Z6312 u28 28),Z2665,Z2665⟩⟩,⟨⟨(R u71 Z327 71),Z4307,(R Z7401 u28 28),(R u71 Z327 71)⟩,⟨Z1027,Z5235,Z1027,Z1027⟩,⟨(R u108 Z1846 108),(R Z5698 u117 117),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u57 Z3033 57),Z6570,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z493,Z4494,(R Z7716 u116 116),Z493⟩,⟨(R u120 Z1212 120),(R (R (R Z5339 u63 63) u93 93) u127 127),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u57 Z2089 57),(R Z5828 u117 117),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3412,Z6770,Z3412,Z3412⟩⟩,⟨⟨Z680,Z4702,Z680,Z680⟩,⟨Z1427,(R Z5450 u117 117),Z1427,Z1427⟩,⟨(R u126 Z2390 126),Z6072,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3633,Z6893,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3715,(R Z6936 u28 28),(R u1 Z13 1)⟩,⟨(R u7 Z707 7),Z4931,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u126 Z1541 126),(R Z5495 u117 117),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u57 Z2509 57),(R Z6162 u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4108 u117 117),(R Z7156 u116 116),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z901 84),(R Z5032 u117 117),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1746,Z5610,Z1746,Z1746⟩,⟨Z2825,Z6380,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z368 71),Z4364,Z7492,(R u71 Z368 71)⟩,⟨(R u54 Z1092 54),Z5262,(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨Z1902,(R (R Z5737 u63 63) u127 127),Z1902,Z1902⟩,⟨(R u126 Z3200 126),(R Z6668 u116 116),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u76 Z578 76),Z4583,(R Z7821 u116 116),(R u76 Z578 76)⟩,⟨(R u121 Z1270 121),Z5366,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u108 Z2177 108),Z5958,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3470,Z6807,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3799,(R Z6980 u116 116),(R u65 Z29 65)⟩,⟨(R Z754 u111 111),Z4961,(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R (R Z1603 u93 93) u127 127),(R (R Z5528 u93 93) u117 117),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R u54 Z2573 54),Z6200,(R u54 Z2573 54),(R u54 Z2573 54)⟩⟩,⟨⟨Z290,Z4224,(R (R Z7255 u28 28) u116 116),Z290⟩,⟨(R Z942 u20 20),Z5196,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1768,Z5632,Z1768,Z1768⟩,⟨(R u57 Z2946 57),(R Z6454 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4408 u93 93) u117 117),(R (R Z7595 u28 28) u116 116),(R u65 Z431 65)⟩,⟨Z1129,(R Z5288 u117 117),Z1129,Z1129⟩,⟨(R u104 Z1963 104),(R (R Z5773 u63 63) u127 127),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z3321,Z6730,Z3321,Z3321⟩⟩,⟨⟨Z605,Z4626,Z605,Z605⟩,⟨Z1340,Z5395,Z1340,Z1340⟩,⟨(R u108 Z2276 108),(R Z5992 u28 28),(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨Z3524,(R Z6837 u116 116),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3860,(R Z7025 u116 116),(R u65 Z62 65)⟩,⟨(R u76 Z797 76),Z4982,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1653,(R (R Z5555 u93 93) u117 117),Z1653,Z1653⟩,⟨Z2635,Z6262,Z2635,Z2635⟩⟩,⟨⟨(R u7 Z314 7),Z4263,Z7323,(R u7 Z314 7)⟩,⟨(R u84 Z1007 84),Z5217,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1817,Z5667,Z1817,Z1817⟩,⟨(R u121 Z2962 121),(R Z6528 u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z473,(R Z4456 u117 117),(R (R Z7650 u28 28) u116 116),Z473⟩,⟨(R u71 Z1169 71),Z5318,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u120 (R u104 Z2059 104) 120),Z5802,(R u120 (R u104 Z2059 104) 120),(R u120 (R u104 Z2059 104) 120)⟩,⟨Z3359,(R Z6754 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R Z650 u93 93),(R (R Z4671 u63 63) u127 127),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1388,(R (R Z5427 u93 93) u117 117),Z1388,Z1388⟩,⟨Z2339,Z6044,Z2339,Z2339⟩,⟨Z3591,Z6868,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4060,Z7075,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u65 Z853 65),Z5005,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1701 65),(R (R (R (R Z5583 u63 63) u93 93) u117 117) u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2680,Z6322,Z2680,Z2680⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4311 u63 63) u127 127),Z7416,(R u71 Z331 71)⟩,⟨Z1044,Z5239,Z1044,Z1044⟩,⟨(R u108 (R u104 Z1855 104) 108),(R (R Z5707 u63 63) u127 127),(R u108 (R u104 Z1855 104) 108),(R u108 (R u104 Z1855 104) 108)⟩,⟨(R u121 Z3048 121),Z6580,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z518 u12 12),Z4508,(R (R Z7739 u28 28) u116 116),(R Z518 u12 12)⟩,⟨(R u120 (R u84 Z1221 84) 120),Z5343,(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨(R u121 Z2117 121),(R (R Z5837 u63 63) u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3424,Z6780,Z3424,Z3424⟩⟩,⟨⟨Z686,(R (R Z4708 u63 63) u127 127),Z686,Z686⟩,⟨(R u84 Z1431 84),Z5455,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u47 Z2402 47),(R Z6096 u116 116),(R u47 Z2402 47),(R u47 Z2402 47)⟩,⟨Z3647,Z6900,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3741,Z6940,(R u1 Z17 1)⟩,⟨(R u7 Z716 7),(R (R Z4936 u63 63) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u126 Z1546 126),(R (R Z5502 u63 63) u127 127),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u57 Z2522 57),Z6174,(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4118 u63 63) u127 127),Z7173,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z905 84),(R Z5038 u117 117),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1755,Z5615,Z1755,Z1755⟩,⟨(R (R Z2850 u56 56) u63 63),(R Z6410 u28 28),(R (R Z2850 u56 56) u63 63),(R (R Z2850 u56 56) u63 63)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4371 u93 93),(R Z7512 u28 28),(R u1 Z389 1)⟩,⟨Z1105,(R (R Z5267 u63 63) u127 127),Z1105,Z1105⟩,⟨(R Z1922 u117 117),(R (R Z5742 u63 63) u127 127),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u126 Z3206 126),Z6714,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u108 (R u76 Z582 76) 108),Z4590,(R u108 (R u76 Z582 76) 108),(R u108 (R u76 Z582 76) 108)⟩,⟨(R Z1282 u93 93),(R (R Z5372 u63 63) u127 127),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u47 Z2200 47),Z5968,(R u47 Z2200 47),(R u47 Z2200 47)⟩,⟨Z3489,Z6811,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3824,(R Z6992 u28 28),(R u65 Z33 65)⟩,⟨Z774,(R Z4966 u93 93),Z774,Z774⟩,⟨Z1614,(R Z5536 u93 93),Z1614,Z1614⟩,⟨Z2596,Z6208,Z2596,Z2596⟩⟩,⟨⟨Z294,Z4236,(R Z7276 u116 116),Z294⟩,⟨(R u84 Z948 84),Z5203,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1787,(R (R Z5637 u63 63) u127 127),Z1787,Z1787⟩,⟨(R u121 Z2950 121),Z6468,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z450,(R (R (R Z4418 u63 63) u93 93) u127 127),(R Z7603 u116 116),Z450⟩,⟨(R u7 Z1139 7),(R (R Z5297 u63 63) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1990 7),(R (R Z5778 u63 63) u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3325,Z6735,Z3325,Z3325⟩⟩,⟨⟨Z618,(R Z4636 u117 117),Z618,Z618⟩,⟨(R Z1363 u28 28),(R (R Z5402 u63 63) u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u108 (R u76 Z2281 76) 108),Z6004,(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,⟨Z3548,(R (R Z6846 u28 28) u116 116),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3864,(R Z7051 u116 116),(R u65 Z66 65)⟩,⟨(R u76 Z803 76),Z4986,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1657,(R Z5564 u93 93),Z1657,Z1657⟩,⟨Z2657,Z6272,Z2657,Z2657⟩⟩,⟨⟨(R u71 Z318 71),Z4278,(R Z7353 u28 28),(R u71 Z318 71)⟩,⟨(R u84 Z1017 84),(R Z5223 u93 93),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1828,(R (R Z5679 u63 63) u127 127),Z1828,Z1828⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6538 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u76 Z480 76),Z4464,(R Z7671 u116 116),(R u76 Z480 76)⟩,⟨(R u71 Z1175 71),(R Z5323 u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u120 (R u104 Z2070 104) 120),(R (R Z5810 u63 63) u127 127),(R u120 (R u104 Z2070 104) 120),(R u120 (R u104 Z2070 104) 120)⟩,⟨Z3376,Z6758,Z3376,Z3376⟩⟩,⟨⟨Z654,(R Z4680 u117 117),Z654,Z654⟩,⟨Z1392,Z5434,Z1392,Z1392⟩,⟨Z2346,Z6054,Z2346,Z2346⟩,⟨Z3609,Z6885,Z3609,Z3609⟩⟩⟩,⟨⟨⟨Z141,Z4074,(R Z7105 u116 116),Z141⟩,⟨Z864,(R (R Z5011 u63 63) u127 127),Z864,Z864⟩,⟨Z1713,Z5590,Z1713,Z1713⟩,⟨(R u54 Z2723 54),(R Z6344 u116 116),(R u54 Z2723 54),(R u54 Z2723 54)⟩⟩,⟨⟨(R u7 Z335 7),Z4320,Z7437,(R u7 Z335 7)⟩,⟨(R Z1070 u93 93),(R (R Z5246 u63 63) u127 127),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z1871,(R Z5713 u117 117),Z1871,Z1871⟩,⟨(R Z3069 u127 127),Z6602,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u76 Z523 76),Z4531,(R (R Z7752 u28 28) u116 116),(R u76 Z523 76)⟩,⟨(R u120 (R u84 Z1226 84) 120),Z5347,(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩,⟨(R u121 Z2125 121),(R (R Z5846 u63 63) u127 127),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3430,Z6785,Z3430,Z3430⟩⟩,⟨⟨Z691,(R (R (R Z4719 u63 63) u117 117) u127 127),Z691,Z691⟩,⟨(R u76 Z1436 76),(R (R Z5463 u63 63) u127 127),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R u47 Z2412 47),Z6112,(R u47 Z2412 47),(R u47 Z2412 47)⟩,⟨Z3658,(R Z6915 u116 116),Z3658,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3757,(R Z6961 u28 28),(R u65 Z21 65)⟩,⟨(R u47 (R u7 Z723 7) 47),(R (R Z4951 u63 63) u127 127),(R u47 (R u7 Z723 7) 47),(R u47 (R u7 Z723 7) 47)⟩,⟨Z1555,(R Z5511 u93 93),Z1555,Z1555⟩,⟨(R u121 Z2547 121),Z6184,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z267,Z4196,(R Z7192 u28 28),Z267⟩,⟨Z909,Z5045,Z909,Z909⟩,⟨Z1759,Z5619,Z1759,Z1759⟩,⟨(R u120 (R u104 Z2912 104) 120),Z6422,(R u120 (R u104 Z2912 104) 120),(R u120 (R u104 Z2912 104) 120)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4382 u93 93),(R Z7568 u28 28),(R u1 Z402 1)⟩,⟨Z1114,Z5272,Z1114,Z1114⟩,⟨Z1931,(R (R (R Z5749 u63 63) u117 117) u127 127),Z1931,Z1931⟩,⟨(R u126 Z3303 126),Z6718,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u108 (R u76 Z587 76) 108),Z4604,(R u108 (R u76 Z587 76) 108),(R u108 (R u76 Z587 76) 108)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5381 u63 63) u127 127),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u108 Z2217 108),Z5976,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3500,Z6818,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3835,Z7002,(R u1 Z37 1)⟩,⟨Z782,(R Z4972 u93 93),Z782,Z782⟩,⟨Z1633,(R Z5544 u93 93),Z1633,Z1633⟩,⟨(R (R Z2612 u116 116) u118 118),Z6232,(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩⟩,⟨⟨Z298,Z4248,(R Z7297 u28 28),Z298⟩,⟨Z961,(R Z5208 u93 93),Z961,Z961⟩,⟨Z1794,(R Z5643 u117 117),Z1794,Z1794⟩,⟨(R u121 Z2954 121),(R Z6494 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z460,Z4427,Z7617,Z460⟩,⟨(R u7 Z1146 7),(R (R Z5302 u63 63) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1996 7),(R Z5784 u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3337,Z6742,Z3337,Z3337⟩⟩,⟨⟨Z625,(R (R Z4646 u63 63) u127 127),Z625,Z625⟩,⟨Z1372,(R (R (R Z5414 u63 63) u117 117) u127 127),Z1372,Z1372⟩,⟨(R u108 (R u76 Z2286 76) 108),(R Z6024 u116 116),(R u108 (R u76 Z2286 76) 108),(R u108 (R u76 Z2286 76) 108)⟩,⟨Z3566,(R Z6854 u116 116),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3881,Z7059,(R u65 Z70 65)⟩,⟨(R u1 Z817 1),Z4992,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u1 Z1666 1),(R (R Z5568 u93 93) u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2661 u116 116),Z6300,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u71 Z322 71),Z4284,Z7363,(R u71 Z322 71)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z5228 u93 93),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R Z1842 u44 44),(R (R Z5692 u63 63) u127 127),(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R u57 Z3020 57),(R Z6548 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z484,Z4470,(R Z7691 u28 28),Z484⟩,⟨(R (R Z1205 u20 20) u56 56),(R Z5331 u93 93),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u120 (R u104 Z2076 104) 120),Z5821,(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,⟨Z3385,Z6766,Z3385,Z3385⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z4689 u63 63) u127 127),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u76 Z1423 76),(R (R Z5442 u63 63) u127 127),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R u126 Z2382 126),(R Z6062 u28 28),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3615,Z6889,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z4086,Z7121,(R (R Z165 u12 12) u20 20)⟩,⟨(R Z885 u20 20),Z5016,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1726,Z5598,Z1726,Z1726⟩,⟨Z2735,Z6356,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z340 7),Z4330,(R Z7446 u28 28),(R u7 Z340 7)⟩,⟨(R (R Z1075 u93 93) u117 117),Z5253,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z1885,Z5723,Z1885,Z1885⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z6622 u116 116),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z535,(R (R Z4551 u63 63) u127 127),Z7769,Z535⟩,⟨(R u57 Z1242 57),Z5355,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2145,(R (R Z5856 u63 63) u127 127),Z2145,Z2145⟩,⟨Z3446,Z6792,Z3446,Z3446⟩⟩,⟨⟨Z696,Z4922,Z696,Z696⟩,⟨(R u84 (R u76 Z1440 76) 84),(R Z5469 u117 117),(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨Z2454,Z6126,Z2454,Z2454⟩,⟨Z3666,(R Z6922 u28 28),Z3666,Z3666⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3710,Z6931,(R u1 Z7 1)⟩,⟨Z703,Z4927,Z703,Z703⟩,⟨(R (R Z1471 u30 30) u61 61),Z5488,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u108 (R u104 Z2498 104) 108),Z6138,(R u108 (R u104 Z2498 104) 108),(R u108 (R u104 Z2498 104) 108)⟩⟩,⟨⟨Z194,Z4099,Z7145,Z194⟩,⟨(R u84 Z894 84),(R Z5025 u117 117),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1741,(R Z5604 u117 117),Z1741,Z1741⟩,⟨(R u62 (R u54 Z2789 54) 62),Z6368,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z4352,(R Z7466 u116 116),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1082,Z5259,Z1082,Z1082⟩,⟨Z1897,Z5732,Z1897,Z1897⟩,⟨(R u126 Z3195 126),(R Z6646 u116 116),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u76 Z575 76),Z4566,(R Z7796 u116 116),(R u76 Z575 76)⟩,⟨(R u57 Z1253 57),(R (R Z5362 u63 63) u127 127),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u108 Z2164 108),(R (R Z5868 u63 63) u127 127),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3456,Z6800,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3776,Z6973,(R u65 Z26 65)⟩,⟨(R u71 Z742 71),Z4956,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1600 u93 93),(R (R (R Z5520 u63 63) u93 93) u127 127),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u54 Z2566 54),(R Z6194 u28 28),(R u54 Z2566 54),(R u54 Z2566 54)⟩⟩,⟨⟨Z287,Z4212,(R Z7225 u116 116),Z287⟩,⟨(R Z938 u20 20),(R (R Z5056 u63 63) u127 127),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1764,(R Z5628 u117 117),Z1764,Z1764⟩,⟨(R u57 Z2940 57),Z6448,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4392 u93 93),(R Z7589 u28 28),(R u65 Z422 65)⟩,⟨(R Z1126 u118 118),Z5279,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u104 Z1954 104),Z5768,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z3318,Z6724,Z3318,Z3318⟩⟩,⟨⟨(R u108 (R u76 Z592 76) 108),(R (R Z4619 u63 63) u127 127),(R u108 (R u76 Z592 76) 108),(R u108 (R u76 Z592 76) 108)⟩,⟨Z1337,Z5390,Z1337,Z1337⟩,⟨(R u108 (R u76 Z2272 76) 108),Z5986,(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨Z3517,Z6831,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3854,Z7016,(R u1 Z42 1)⟩,⟨(R u76 Z791 76),Z4979,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1640,(R Z5551 u93 93),Z1640,Z1640⟩,⟨Z2623,Z6252,Z2623,Z2623⟩⟩,⟨⟨(R u7 Z309 7),Z4256,(R Z7310 u28 28),(R u7 Z309 7)⟩,⟨(R u84 Z1001 84),Z5213,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1814,Z5661,Z1814,Z1814⟩,⟨(R u121 Z2959 121),Z6508,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u76 Z469 76),Z4450,(R Z7643 u28 28),(R u76 Z469 76)⟩,⟨(R u71 Z1163 71),(R Z5313 u93 93),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2016 71),(R (R Z5795 u63 63) u127 127),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3353,Z6751,Z3353,Z3353⟩⟩,⟨⟨(R Z646 u93 93),(R Z4660 u117 117),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1379,(R Z5423 u93 93),Z1379,Z1379⟩,⟨(R u47 Z2310 47),Z6036,(R u47 Z2310 47),(R u47 Z2310 47)⟩,⟨Z3575,Z6862,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3955,(R Z7072 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u65 Z843 65),(R (R Z5001 u63 63) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1695 65),(R Z5575 u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2668,Z6316,Z2668,Z2668⟩⟩,⟨⟨(R u71 Z328 71),Z4308,Z7404,(R u71 Z328 71)⟩,⟨Z1032,Z5236,Z1032,Z1032⟩,⟨(R u108 (R u104 Z1849 104) 108),(R (R Z5701 u63 63) u127 127),(R u108 (R u104 Z1849 104) 108),(R u108 (R u104 Z1849 104) 108)⟩,⟨(R u57 Z3034 57),Z6572,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z514 u12 12),(R Z4498 u117 117),(R Z7733 u28 28),(R Z514 u12 12)⟩,⟨(R u120 (R u84 Z1215 84) 120),Z5340,(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,⟨(R u57 Z2095 57),(R (R Z5831 u63 63) u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3413,Z6771,Z3413,Z3413⟩⟩,⟨⟨Z681,Z4704,Z681,Z681⟩,⟨(R u84 (R u76 Z1428 76) 84),Z5452,(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨(R u126 Z2391 126),Z6074,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3642,Z6894,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3716,Z6937,(R u1 Z14 1)⟩,⟨(R u7 Z710 7),Z4932,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u126 Z1542 126),(R (R Z5498 u63 63) u127 127),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u57 Z2512 57),(R Z6164 u116 116),(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4114,Z7157,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z902 84),Z5034,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1750,Z5611,Z1750,Z1750⟩,⟨Z2838,Z6400,Z2838,Z2838⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R (R Z4366 u63 63) u127 127),Z7494,(R u104 (R u71 Z369 71) 104)⟩,⟨(R u54 Z1095 54),Z5263,(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨Z1919,Z5738,Z1919,Z1919⟩,⟨(R u126 Z3202 126),Z6672,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u108 (R u76 Z579 76) 108),(R (R Z4586 u63 63) u127 127),Z7822,(R u108 (R u76 Z579 76) 108)⟩,⟨(R u121 Z1271 121),Z5367,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2180,Z5960,Z2180,Z2180⟩,⟨Z3471,(R Z6808 u28 28),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3805,(R Z6982 u28 28),(R u65 Z30 65)⟩,⟨Z758,(R Z4962 u117 117),Z758,Z758⟩,⟨(R Z1604 u127 127),(R (R (R Z5531 u63 63) u93 93) u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2576,Z6202,Z2576,Z2576⟩⟩,⟨⟨Z291,Z4228,Z7258,Z291⟩,⟨Z943,Z5197,Z943,Z943⟩,⟨Z1770,Z5633,Z1770,Z1770⟩,⟨(R u57 Z2947 57),(R Z6456 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z436,(R Z4414 u93 93),(R Z7596 u28 28),Z436⟩,⟨(R u7 Z1132 7),(R (R Z5291 u63 63) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u104 Z1965 104),Z5774,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨Z3322,Z6731,Z3322,Z3322⟩⟩,⟨⟨Z606,Z4630,Z606,Z606⟩,⟨Z1341,(R (R Z5396 u63 63) u127 127),Z1341,Z1341⟩,⟨(R u108 (R u76 Z2277 76) 108),Z5996,(R u108 (R u76 Z2277 76) 108),(R u108 (R u76 Z2277 76) 108)⟩,⟨Z3545,(R Z6840 u28 28),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3861,Z7026,(R u65 Z63 65)⟩,⟨Z798,Z4983,Z798,Z798⟩,⟨Z1654,(R (R (R Z5558 u63 63) u93 93) u127 127),Z1654,Z1654⟩,⟨Z2637,Z6264,Z2637,Z2637⟩⟩,⟨⟨(R u7 Z315 7),Z4266,Z7325,(R u7 Z315 7)⟩,⟨(R u84 Z1008 84),(R Z5218 u117 117),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1818,(R Z5668 u117 117),Z1818,Z1818⟩,⟨(R u121 Z2963 121),Z6532,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z476,Z4461,Z7653,Z476⟩,⟨(R u71 Z1171 71),Z5319,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u120 (R u104 Z2062 104) 120),(R Z5803 u117 117),(R u120 (R u104 Z2062 104) 120),(R u120 (R u104 Z2062 104) 120)⟩,⟨Z3372,Z6755,Z3372,Z3372⟩⟩,⟨⟨(R Z651 u93 93),(R (R Z4672 u63 63) u127 127),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1389,(R (R (R Z5430 u63 63) u93 93) u127 127),Z1389,Z1389⟩,⟨(R Z2342 u111 111),Z6046,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3593,(R Z6872 u116 116),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4063,Z7076,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u65 Z854 65),Z5006,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1703 65),(R (R (R Z5586 u63 63) u93 93) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2689 u20 20) u56 56),Z6324,(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4312 u63 63) u127 127),(R Z7421 u116 116),(R u71 Z332 71)⟩,⟨Z1046,Z5241,Z1046,Z1046⟩,⟨(R u104 Z1857 104),Z5710,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u121 Z3058 121),(R Z6594 u116 116),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z519,(R (R Z4510 u63 63) u127 127),(R Z7741 u28 28),Z519⟩,⟨Z1222,Z5344,Z1222,Z1222⟩,⟨(R u121 Z2119 121),Z5838,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3425,Z6782,Z3425,Z3425⟩⟩,⟨⟨Z687,(R Z4715 u117 117),Z687,Z687⟩,⟨(R u76 Z1432 76),Z5458,(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R u47 Z2403 47),Z6100,(R u47 Z2403 47),(R u47 Z2403 47)⟩,⟨Z3649,Z6901,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3753,(R Z6944 u116 116),(R u1 Z18 1)⟩,⟨(R u7 Z719 7),Z4937,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1547 u93 93),(R (R (R Z5505 u63 63) u117 117) u127 127),(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨(R u121 Z2535 121),Z6176,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4119 u63 63) u127 127),(R Z7178 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z906 84),(R (R Z5041 u63 63) u127 127),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1756,(R (R Z5616 u63 63) u127 127),Z1756,Z1756⟩,⟨(R u120 Z2857 120),(R Z6412 u28 28),(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4372 u93 93),Z7513,(R u1 Z392 1)⟩,⟨Z1107,Z5268,Z1107,Z1107⟩,⟨(R Z1923 u117 117),(R Z5743 u117 117),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u126 Z3209 126),Z6715,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u76 Z583 76),Z4595,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1288,Z5374,Z1288,Z1288⟩,⟨(R u47 Z2206 47),Z5970,(R u47 Z2206 47),(R u47 Z2206 47)⟩,⟨Z3491,Z6812,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3825,(R Z6994 u28 28),(R u65 Z34 65)⟩,⟨Z778,(R Z4968 u93 93),Z778,Z778⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5537 u93 93),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2607 u116 116) u118 118),Z6212,(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩⟩,⟨⟨Z295,(R Z4240 u117 117),(R Z7292 u116 116),Z295⟩,⟨(R u84 Z950 84),(R Z5204 u117 117),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1788,Z5638,Z1788,Z1788⟩,⟨(R u121 Z2951 121),Z6472,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z457,(R (R (R Z4419 u63 63) u93 93) u127 127),Z7605,Z457⟩,⟨(R u7 Z1141 7),Z5298,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u47 (R u7 Z1992 7) 47),(R Z5779 u117 117),(R u47 (R u7 Z1992 7) 47),(R u47 (R u7 Z1992 7) 47)⟩,⟨Z3326,(R Z6738 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z620,Z4642,Z620,Z620⟩,⟨(R Z1364 u28 28),Z5403,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u108 Z2282 108),Z6006,(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z3550,Z6848,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3866,Z7055,(R u65 Z67 65)⟩,⟨Z808,(R Z4987 u117 117),Z808,Z808⟩,⟨Z1658,(R (R (R Z5565 u63 63) u93 93) u127 127),Z1658,Z1658⟩,⟨Z2658,(R Z6288 u116 116),Z2658,Z2658⟩⟩,⟨⟨(R u71 Z319 71),Z4279,(R Z7355 u28 28),(R u71 Z319 71)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z5224 u93 93),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1834,(R Z5683 u117 117),Z1834,Z1834⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6542 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u76 Z481 76),(R (R Z4466 u63 63) u127 127),Z7672,(R u76 Z481 76)⟩,⟨Z1177,(R (R Z5326 u63 63) u127 127),Z1177,Z1177⟩,⟨(R u120 (R u104 Z2072 104) 120),(R Z5812 u117 117),(R u120 (R u104 Z2072 104) 120),(R u120 (R u104 Z2072 104) 120)⟩,⟨Z3378,(R Z6762 u116 116),Z3378,Z3378⟩⟩,⟨⟨Z657,Z4686,Z657,Z657⟩,⟨Z1393,Z5437,Z1393,Z1393⟩,⟨(R Z2347 u111 111),Z6056,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3610,Z6886,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z4078,(R Z7108 u28 28),(R (R Z162 u12 12) u20 20)⟩,⟨Z873,Z5012,Z873,Z873⟩,⟨Z1715,Z5591,Z1715,Z1715⟩,⟨(R u54 Z2725 54),Z6348,(R u54 Z2725 54),(R u54 Z2725 54)⟩⟩,⟨⟨(R u7 Z336 7),Z4322,(R Z7442 u116 116),(R u7 Z336 7)⟩,⟨(R Z1072 u117 117),Z5247,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1874,Z5715,Z1874,Z1874⟩,⟨Z3071,Z6604,Z3071,Z3071⟩⟩,⟨⟨(R u76 Z525 76),(R Z4540 u117 117),(R Z7753 u28 28),(R u76 Z525 76)⟩,⟨(R u120 (R u84 Z1227 84) 120),(R Z5348 u117 117),(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩,⟨(R u121 Z2126 121),(R (R (R Z5849 u63 63) u117 117) u127 127),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3441,Z6786,Z3441,Z3441⟩⟩,⟨⟨Z692,(R (R (R Z4720 u63 63) u117 117) u127 127),Z692,Z692⟩,⟨(R u84 (R u76 Z1437 76) 84),Z5466,(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨(R u47 Z2423 47),Z6116,(R u47 Z2423 47),(R u47 Z2423 47)⟩,⟨Z3661,Z6916,Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3759,Z6962,(R u65 Z22 65)⟩,⟨(R u47 (R u7 Z725 7) 47),(R Z4952 u93 93),(R u47 (R u7 Z725 7) 47),(R u47 (R u7 Z725 7) 47)⟩,⟨Z1558,(R Z5513 u93 93),Z1558,Z1558⟩,⟨(R u121 Z2548 121),Z6186,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z268,(R Z4200 u93 93),Z7195,Z268⟩,⟨Z910,(R (R Z5046 u63 63) u127 127),Z910,Z910⟩,⟨Z1760,(R Z5621 u117 117),Z1760,Z1760⟩,⟨(R u120 (R u104 Z2914 104) 120),Z6424,(R u120 (R u104 Z2914 104) 120),(R u120 (R u104 Z2914 104) 120)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4384 u93 93),Z7571,(R u1 Z405 1)⟩,⟨Z1116,(R Z5273 u117 117),Z1116,Z1116⟩,⟨(R u54 Z1934 54),Z5759,(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u126 (R u120 Z3304 120) 126),Z6719,(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R u108 (R u76 Z588 76) 108),Z4614,(R u108 (R u76 Z588 76) 108),(R u108 (R u76 Z588 76) 108)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5383,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u108 Z2224 108),Z5978,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3501,(R Z6819 u28 28),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3837,Z7003,(R u1 Z38 1)⟩,⟨(R Z783 u12 12),(R Z4973 u93 93),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1635,(R Z5545 u93 93),Z1635,Z1635⟩,⟨Z2613,Z6236,Z2613,Z2613⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4249 u63 63) u127 127),Z7298,(R u7 Z304 7)⟩,⟨Z969,Z5209,Z969,Z969⟩,⟨Z1799,(R (R Z5646 u63 63) u127 127),Z1799,Z1799⟩,⟨(R u121 Z2955 121),(R Z6496 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z461 u12 12),Z4428,(R Z7621 u116 116),(R Z461 u12 12)⟩,⟨(R u7 Z1148 7),(R Z5303 u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u47 (R u7 Z1997 7) 47),(R (R (R Z5785 u63 63) u117 117) u127 127),(R u47 (R u7 Z1997 7) 47),(R u47 (R u7 Z1997 7) 47)⟩,⟨Z3339,(R Z6746 u116 116),Z3339,Z3339⟩⟩,⟨⟨Z626,(R (R Z4647 u63 63) u127 127),Z626,Z626⟩,⟨Z1373,(R (R Z5417 u63 63) u127 127),Z1373,Z1373⟩,⟨(R u108 (R u76 Z2287 76) 108),Z6028,(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,⟨Z3569,Z6855,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3919 u93 93),Z7060,(R u65 Z71 65)⟩,⟨(R u1 Z823 1),Z4996,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u1 Z1672 1),(R Z5570 u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2662 u116 116),Z6304,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u71 Z324 71),Z4292,Z7364,(R u71 Z324 71)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z5229 u93 93),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R (R Z1843 u40 40) u44 44),(R Z5694 u117 117),(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R u57 Z3021 57),(R (R Z6562 u28 28) u116 116),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z485,Z4474,(R (R Z7695 u28 28) u116 116),Z485⟩,⟨(R Z1206 u56 56),(R Z5332 u93 93),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u104 Z2078 104),(R (R Z5822 u63 63) u127 127),(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨Z3386,Z6767,Z3386,Z3386⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4691 u63 63) u127 127),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1424,Z5443,Z1424,Z1424⟩,⟨(R u126 Z2384 126),(R Z6064 u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3616,Z6890,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z4087,(R Z7126 u116 116),(R (R Z166 u12 12) u20 20)⟩,⟨(R Z887 u20 20),(R Z5017 u117 117),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1728,Z5599,Z1728,Z1728⟩,⟨(R Z2745 u61 61),Z6358,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u7 Z342 7),Z4334,(R (R Z7451 u28 28) u116 116),(R u7 Z342 7)⟩,⟨Z1076,(R Z5254 u117 117),Z1076,Z1076⟩,⟨Z1888,(R (R Z5724 u63 63) u127 127),Z1888,Z1888⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R Z6624 u116 116),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z538,(R (R Z4552 u63 63) u127 127),(R Z7774 u116 116),Z538⟩,⟨(R u57 Z1244 57),Z5357,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z5858 u117 117),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3449,Z6794,Z3449,Z3449⟩⟩,⟨⟨Z699,(R Z4923 u93 93),Z699,Z699⟩,⟨Z1458,(R (R Z5472 u63 63) u127 127),Z1458,Z1458⟩,⟨(R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64),Z6128,(R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64),(R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64)⟩,⟨Z3668,Z6923,Z3668,Z3668⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36869 ok36869)
