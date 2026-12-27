import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1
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
private def s29135 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16644104312) (lf 57349) (lf 57349)) (node (lf 15369412773) (lf 8456421434) (lf 15369412773) (lf 15369412773)) (node (lf 126457663250566) (lf 1130534363252768862) (lf 126457663250566) (lf 126457663250566)) (lf 2007219)) (node (node (lf 221195) (lf 7084360466799689891884) (lf 221195) (lf 221195)) (node (lf 130303739125901) (lf 15033172054) (lf 130303739125901) (lf 130303739125901)) (node (lf 6107619411) (lf 1071957878195994672) (lf 6107619411) (lf 6107619411)) (lf 3260681)) (node (node (lf 14161240211) (lf 819754092120686644) (lf 14161240211) (lf 14161240211)) (node (lf 12282388643) (lf 125352782151780) (lf 12282388643) (lf 12282388643)) (lf 9224371956933029609626) (lf 3227973)) (node (node (lf 1810587) (lf 8412580088802280210486) (lf 1810587) (lf 1810587)) (node (lf 34638576148527) (lf 1130496975293464602) (lf 34638576148527) (lf 34638576148527)) (lf 131407143526599) (lf 3375481))) (node (node (node (lf 1597573) (lf 8456585227) (lf 1597573) (lf 1597573)) (node (lf 15503646887) (lf 136347898544186) (lf 15503646887) (lf 15503646887)) (node (lf 981897982156300426) (lf 6124985642184786214924) (lf 981897982156300426) (lf 981897982156300426)) (lf 8523817079)) (node (node (lf 253969) (lf 954857684640153644) (lf 253969) (lf 253969)) (node (lf 7449468971) (lf 15301689444) (lf 7449468971) (lf 7449468971)) (lf 119311307530437) (lf 3227925)) (node (node (lf 7822230218758660702340) (lf 1116991671687921716) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 11437512780695877238806) (lf 1130496974085505032) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 69825498701911) (lf 3211601)) (node (node (lf 1826975) (lf 12214845494) (lf 1826975) (lf 1826975)) (node (lf 1581121) (lf 1130514568150859812) (lf 1581121) (lf 1581121)) (lf 2040049) (lf 1105931))) (node (node (node (lf 4630585349) (lf 83569997725720) (lf 4630585349) (lf 4630585349)) (node (lf 12416589961) (lf 105560230510656) (lf 12416589961) (lf 12416589961)) (node (lf 990904631520952460) (lf 1071957875780075532) (lf 990904631520952460) (lf 990904631520952460)) (lf 206716307161176)) (node (node (lf 1695879) (lf 8486367059599694495788) (lf 1695879) (lf 1695879)) (node (lf 35737416622125) (lf 954875278302806092) (lf 35737416622125) (lf 35737416622125)) (lf 103367511432038939215151174) (lf 3178789)) (node (node (lf 48929945346069) (lf 125356405981236) (lf 48929945346069) (lf 48929945346069)) (node (lf 12416639157) (lf 1130500272888872972) (lf 12416639157) (lf 12416639157)) (lf 123709958095064) (lf 3162463)) (node (node (lf 15101075609) (lf 954868679756480570) (lf 15101075609) (lf 15101075609)) (node (lf 15235326147) (lf 1130511270018580522) (lf 15235326147) (lf 15235326147)) (lf 69826572574827) (lf 1116991672963498036))) (node (node (node (lf 13221798021) (lf 7822338305145354944536) (lf 13221798021) (lf 13221798021)) (node (lf 94569476931722) (lf 119860458373196) (lf 94569476931722) (lf 94569476931722)) (node (lf 13893198023) (lf 972878685588357156) (lf 13893198023) (lf 13893198023)) (lf 3219847)) (node (node (lf 11879456905) (lf 8043699245025388494892) (lf 11879456905) (lf 11879456905)) (node (lf 12953460909) (lf 1008922873220038740) (lf 12953460909) (lf 12953460909)) (lf 136904298930389) (lf 3211569)) (node (node (lf 12416393353) (lf 12214288438) (lf 12416393353) (lf 12416393353)) (node (lf 4228341787) (lf 1130525562193559572) (lf 4228341787) (lf 4228341787)) (lf 9003074083391570215076) (lf 3391851)) (node (node (lf 1351717) (lf 15435874362) (lf 1351717) (lf 1351717)) (node (lf 125907840311429) (lf 138003608961118) (lf 125907840311429) (lf 125907840311429)) (lf 131407076245678) (lf 7114014731)))) (node (node (node (node (lf 548869) (lf 126450683002891) (lf 548869) (lf 548869)) (node (lf 125906229436549) (lf 1080983764853276730) (lf 125906229436549) (lf 125906229436549)) (node (lf 58829979623499) (lf 7969669054559328321544) (lf 58829979623499) (lf 58829979623499)) (lf 2056419)) (node (node (lf 1269899) (lf 8264952087519248678956) (lf 1269899) (lf 1269899)) (node (lf 792728653582860428) (lf 1032278) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14698586323) (lf 1071961177267748926) (lf 14698586323) (lf 14698586323)) (lf 3195149)) (node (node (lf 46732801155093) (lf 8264961099116549947444) (lf 46732801155093) (lf 46732801155093)) (node (lf 3557072917) (lf 1080990362862747750) (lf 3557072917) (lf 3557072917)) (lf 14832853205) (lf 3211591)) (node (node (lf 1810573) (lf 9150449851752004452406) (lf 1810573) (lf 1810573)) (node (lf 69823216672815) (lf 1130511268944838682) (lf 69823216672815) (lf 69823216672815)) (lf 135805726941351) (lf 3473785))) (node (node (node (lf 1597575) (lf 7822194189957278826520) (lf 1597575) (lf 1597575)) (node (lf 1368229) (lf 119859653066816) (lf 1368229) (lf 1368229)) (node (lf 5167996997) (lf 7010429357724455305228) (lf 5167996997) (lf 5167996997)) (lf 8523800679)) (node (node (lf 385055) (lf 1026915279751823404) (lf 385055) (lf 385055)) (node (lf 11879702699) (lf 15435907174) (lf 11879702699) (lf 11879702699)) (lf 119311307415701) (lf 3211543)) (node (node (lf 47832447000599) (lf 7822284277342989189172) (lf 47832447000599) (lf 47832447000599)) (node (lf 105015642841255) (lf 1130512367248523272) (lf 105015642841255) (lf 105015642841255)) (lf 105785658228184424664121374) (lf 3375445)) (node (node (lf 12819095703) (lf 981884780365398070) (lf 12819095703) (lf 12819095703)) (node (lf 12953575601) (lf 1130500274633703462) (lf 12953575601) (lf 12953575601)) (lf 1630363545429098570) (lf 810742500255236140))) (node (node (node (lf 2483200005) (lf 864774697110732824) (lf 2483200005) (lf 2483200005)) (node (lf 828759099600830600) (lf 1026926275271098432) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1062970472097415308) (lf 7969732112650693017622) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 2056411)) (node (node (lf 7600842271574581133446) (lf 864785694911365164) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 62126769446929) (lf 981896877409255500) (lf 62126769446929) (lf 62126769446929)) (lf 53332287348821) (lf 3162407)) (node (node (lf 1261056275853262856) (lf 136351522422836) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 136902151184567) (lf 1130514566540247052) (lf 136902151184567) (lf 136902151184567)) (lf 7181492323) (lf 3440993)) (node (node (lf 2617548835) (lf 1026926274868150330) (lf 2617548835) (lf 2617548835)) (node (lf 14161633475) (lf 1130534359763107882) (lf 14161633475) (lf 14161633475)) (lf 69826438324327) (lf 981884783653765174))) (node (node (node (lf 581639) (lf 8486457120597125791768) (lf 581639) (lf 581639)) (node (lf 3288703019) (lf 131955086458956) (lf 3288703019) (lf 3288703019)) (node (lf 16040714439) (lf 828759099599880230) (lf 16040714439) (lf 16040714439)) (lf 3285391)) (node (node (lf 1812111379) (lf 8855392013067104190508) (lf 1812111379) (lf 1812111379)) (node (lf 12953460881) (lf 126450951569494) (lf 12953460881) (lf 12953460881)) (lf 136354006204568) (lf 3473717)) (node (node (lf 1269787) (lf 981884780365168694) (lf 1269787) (lf 1269787)) (node (lf 11584834533905444192282) (lf 1130494776001740822) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 65428391780423) (lf 3285391)) (node (node (lf 10773348927599370608674) (lf 1032250) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 1026932878448541828) (lf 1130514569895690302) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 16175194349) (lf 12886007872)))) (node (node (node (node (lf 548875) (lf 119855828156506) (lf 548875) (lf 548875)) (node (lf 56628540203047) (lf 125351439925306) (lf 56628540203047) (lf 56628540203047)) (node (lf 99740291179273090748661770) (lf 1071957875511640072) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 1859763)) (node (node (lf 9887652990688889487364) (lf 819749694074175532) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1062946280693858444) (lf 14630600794) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14698569875) (lf 972888582535184458) (lf 14698569875) (lf 14698569875)) (lf 3162383)) (node (node (lf 14295408787) (lf 918833285130829876) (lf 14295408787) (lf 14295408787)) (node (lf 1098979476296319124) (lf 136347898544234) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 15101305037) (lf 3342663)) (node (node (lf 4228112411) (lf 12214517814) (lf 4228112411) (lf 4228112411)) (node (lf 106115691372719) (lf 1130525562596212762) (lf 106115691372719) (lf 106115691372719)) (lf 16711999717) (lf 3219847))) (node (node (node (lf 1335443) (lf 774702707247513624) (lf 1335443) (lf 1335443)) (node (lf 12416508041) (lf 12885770304) (lf 12416508041) (lf 12416508041)) (node (lf 1495237412451287052) (lf 7969660049559096819724) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 7986798647)) (node (node (lf 1302673) (lf 1116987273641410604) (lf 1302673) (lf 1302673)) (node (lf 11745452199) (lf 16643981418) (lf 11745452199) (lf 11745452199)) (lf 9003002017000365523092) (lf 3326231)) (node (node (lf 84023517546408279781031942) (lf 8486367063997741006900) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 135802505322647) (lf 1130534357481406472) (lf 135802505322647) (lf 135802505322647)) (lf 123160269373598) (lf 3359063)) (node (node (lf 1843359) (lf 1008906379203444790) (lf 1843359) (lf 1843359)) (node (lf 4765294659) (lf 1130512369261789222) (lf 4765294659) (lf 4765294659)) (lf 16175177933) (lf 94567328825388))) (node (node (node (lf 10000343173) (lf 116558433779736) (lf 10000343173) (lf 10000343173)) (node (lf 58827831894059) (lf 1035933475868033088) (lf 58827831894059) (lf 58827831894059)) (node (lf 778319) (lf 7969786155846221561878) (lf 778319) (lf 778319)) (lf 137455329968348)) (node (node (lf 139277) (lf 119858310889516) (lf 139277) (lf 139277)) (node (lf 91882494649641645491191824) (lf 1117004865827848268) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 53332287348761) (lf 3309863)) (node (node (lf 10268893321) (lf 8486457135990288580660) (lf 10268893321) (lf 10268893321)) (node (lf 136902151184565) (lf 1130488178797658132) (lf 136902151184565) (lf 136902151184565)) (lf 1876069) (lf 3391845)) (node (node (lf 12013838499) (lf 1116998268757737530) (lf 12013838499) (lf 12013838499)) (node (lf 55531042086981) (lf 1130514568956166192) (lf 55531042086981) (lf 55531042086981)) (lf 69826438291535) (lf 475147))) (node (node (node (lf 1630343) (lf 981868287690981400) (lf 1630343) (lf 1630343)) (node (lf 3020251149) (lf 119860995244116) (lf 3020251149) (lf 3020251149)) (node (lf 6510190609) (lf 909828290939273254) (lf 6510190609) (lf 6510190609)) (lf 3449251)) (node (node (lf 10134659219) (lf 981879283881033772) (lf 10134659219) (lf 10134659219)) (node (lf 1466419) (lf 1026940568922259546) (lf 1466419) (lf 1466419)) (lf 52232909840411) (lf 3522871)) (node (node (lf 10404224882845061103626) (lf 100062672142390) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 532533) (lf 1130507970141470742) (lf 532533) (lf 532533)) (lf 13208400242012121219110) (lf 3408241)) (node (node (lf 12148056227) (lf 112158642372666) (lf 12148056227) (lf 12148056227)) (node (lf 56630687883331) (lf 1130525565414785092) (lf 56630687883331) (lf 56630687883331)) (lf 974947) (lf 14228185172)))) (node (node (node (node (lf 77978150488493595035746308) (lf 126450951569419) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88859811120685952352403462) (lf 126452293746746) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 120410282221763) (lf 8781623031379431981064) (lf 120410282221763) (lf 120410282221763)) (lf 2007269)) (node (node (lf 11610988677) (lf 819749698637578284) (lf 11610988677) (lf 11610988677)) (node (lf 4228259887) (lf 125359358771296) (lf 4228259887) (lf 4228259887)) (node (lf 1531272257522516036) (lf 8781623061066245931070) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3293455)) (node (node (lf 12147925125) (lf 1008905279020417076) (lf 12147925125) (lf 12147925125)) (node (lf 34638307680295) (lf 1130485978969063432) (lf 34638307680295) (lf 34638307680295)) (lf 1810637) (lf 3342667)) (node (node (lf 6375858207) (lf 126456051843126) (lf 6375858207) (lf 6375858207)) (node (lf 105565935550622) (lf 1130500274499485732) (lf 105565935550622) (lf 105565935550622)) (lf 2040039) (lf 3408255))) (node (node (node (lf 1089541) (lf 10201022488) (lf 1089541) (lf 1089541)) (node (lf 1450149) (lf 954868679890862144) (lf 1450149) (lf 1450149)) (node (lf 121509793849485) (lf 828753600296828940) (lf 121509793849485) (lf 121509793849485)) (lf 16577781943)) (node (node (lf 1433739) (lf 7822284272944942678060) (lf 1433739) (lf 1433739)) (node (lf 16040452263) (lf 16644030584) (lf 16040452263) (lf 16040452263)) (lf 52232775720983) (lf 3244315)) (node (node (lf 819742003801809030) (lf 116560312827956) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 9076626847213796245654) (lf 1130488178260787212) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1843297) (lf 3391835)) (node (node (lf 1843353) (lf 1080963974583681078) (lf 1843353) (lf 1843353)) (node (lf 6644359235) (lf 1130534359494672422) (lf 6644359235) (lf 6644359235)) (lf 15906480301) (lf 12080701492))) (node (node (node (lf 11074117765) (lf 10201415704) (lf 11074117765) (lf 11074117765)) (node (lf 90068884532267569981440010) (lf 1080969472141819968) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7449731147) (lf 828753601236353050) (lf 7449731147) (lf 7449731147)) (lf 1720444884563509310)) (node (node (lf 9731940489) (lf 11543593004) (lf 9731940489) (lf 9731940489)) (node (lf 132503030849709) (lf 116555346788436) (lf 132503030849709) (lf 132503030849709)) (lf 66526426865689) (lf 3244331)) (node (node (lf 119309428007063) (lf 8855473082258443518004) (lf 119309428007063) (lf 119309428007063)) (node (lf 12953526425) (lf 138001058529300) (lf 12953526425) (lf 12953526425)) (lf 195719848296484) (lf 3408231)) (node (node (lf 15235080355) (lf 704570) (lf 15235080355) (lf 15235080355)) (node (lf 125907840311491) (lf 138001461477438) (lf 125907840311491) (lf 125907840311491)) (lf 131957436235982) (lf 123154631229498))) (node (node (node (lf 1188959098322862084) (lf 981868290106933272) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 97318390292645) (lf 131955623329876) (lf 97318390292645) (lf 97318390292645)) (node (lf 1513271053890732048) (lf 7969849215037097885734) (lf 1513271053890732048) (lf 1513271053890732048)) (lf 3383707)) (node (node (lf 10403111059) (lf 1080958476085968940) (lf 10403111059) (lf 10403111059)) (node (lf 3959873587) (lf 1080983764853407834) (lf 3959873587) (lf 3959873587)) (lf 122610245066955) (lf 3350935)) (node (node (lf 14698111123) (lf 105565330604086) (lf 14698111123) (lf 14698111123)) (node (lf 35738356244535) (lf 1130525562327777302) (lf 35738356244535) (lf 35738356244535)) (lf 16040911047) (lf 3359091)) (node (node (lf 12148121765) (lf 119852807929914) (lf 12148121765) (lf 12148121765)) (node (lf 98531217821735768159698950) (lf 1130534361642156102) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 811059) (lf 15033491552))))) (node (node (node (node (node (lf 90117) (lf 1138814) (lf 90117) (lf 90117)) (node (lf 15369281669) (lf 1008926169741606970) (lf 15369281669) (lf 15369281669)) (node (lf 1035941177349128326) (lf 5460866824533992112136) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 2056439)) (node (node (lf 352267) (lf 98967589650476) (lf 352267) (lf 352267)) (node (lf 97318390243469) (lf 15301640278) (lf 97318390243469) (lf 97318390243469)) (node (lf 5839151171) (lf 7969849220534656024624) (lf 5839151171) (lf 5839151171)) (lf 3293449)) (node (node (lf 1220629) (lf 7084369478396991160372) (lf 1220629) (lf 1220629)) (node (lf 12282388627) (lf 1080990361923174502) (lf 12282388627) (lf 12282388627)) (lf 9224362949183415074970) (lf 3260741)) (node (node (lf 10403094669) (lf 8486367065097252634678) (lf 10403094669) (lf 10403094669)) (node (lf 69823216705591) (lf 1130500273828397082) (lf 69823216705591) (lf 69823216705591)) (lf 131407143526567) (lf 3408249))) (node (node (node (lf 1138823) (lf 9329164394) (lf 1138823) (lf 1138823)) (node (lf 8486322024707295297670) (lf 112163071557696) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 981896882577490058) (lf 6272559594774731063308) (lf 981896882577490058) (lf 981896882577490058)) (lf 8121147495)) (node (node (lf 253963) (lf 94563771826220) (lf 253963) (lf 253963)) (node (lf 4228243495) (lf 131956697071716) (lf 4228243495) (lf 4228243495)) (lf 119311307530389) (lf 3277077)) (node (node (lf 1237015) (lf 98964502691892) (lf 1237015) (lf 1237015)) (node (lf 105015777091751) (lf 1130500272620437512) (lf 105015777091751) (lf 105015777091751)) (lf 53332690001951) (lf 3244369)) (node (node (lf 10671579287) (lf 918834385313693750) (lf 10671579287) (lf 10671579287)) (node (lf 4362592305) (lf 1130525563267301412) (lf 4362592305) (lf 4362592305)) (lf 136355549855972) (lf 83572212318232))) (node (node (node (lf 1409392645) (lf 83571339903000) (lf 1409392645) (lf 1409392645)) (node (lf 1515697) (lf 1116998268757917760) (lf 1515697) (lf 1515697)) (node (lf 1062962225558880396) (lf 828744804740546580) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 25233924184)) (node (node (lf 1433759) (lf 864785693569187884) (lf 1433759) (lf 1433759)) (node (lf 35737416605713) (lf 9150539935839179931724) (lf 35737416605713) (lf 35737416605713)) (lf 103367511432038939215151126) (lf 3195173)) (node (node (lf 48929945346057) (lf 126455917625396) (lf 48929945346057) (lf 48929945346057)) (node (lf 101717107974297) (lf 138001058463756) (lf 101717107974297) (lf 101717107974297)) (lf 1859683) (lf 3277151)) (node (node (lf 15101075601) (lf 105558888153146) (lf 15101075601) (lf 15101075601)) (node (lf 13624729795) (lf 1130512369530224682) (lf 13624729795) (lf 13624729795)) (lf 69826572574823) (lf 100064886734902))) (node (node (node (lf 73735) (lf 8265060162915189489688) (lf 73735) (lf 73735)) (node (lf 95668988559498) (lf 123158993305676) (lf 95668988559498) (lf 95668988559498)) (node (lf 14966972619) (lf 7969849213937586257956) (lf 14966972619) (lf 14966972619)) (lf 3227907)) (node (node (lf 1450129) (lf 954857684774584364) (lf 1450129) (lf 1450129)) (node (lf 16174686381) (lf 1035947767908483158) (lf 16174686381) (lf 16174686381)) (lf 136354476007636) (lf 3244337)) (node (node (lf 14563877001) (lf 918834384642457654) (lf 14563877001) (lf 14563877001)) (node (lf 3959775259) (lf 1130534358286712852) (lf 3959775259) (lf 3959775259)) (lf 1892455) (lf 3441003)) (node (node (lf 55528894275619) (lf 868410) (lf 55528894275619) (lf 55528894275619)) (node (lf 125908377182341) (lf 138004682702958) (lf 125908377182341) (lf 125908377182341)) (lf 1974385) (lf 9329000506)))) (node (node (node (node (lf 286727) (lf 1008926172627337306) (lf 286727) (lf 286727)) (node (lf 8412526040113556504708) (lf 119855223881786) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 58829979639883) (lf 828753600028393480) (lf 58829979639883) (lf 58829979639883)) (lf 2056403)) (node (node (lf 1400971) (lf 8855247897879028072492) (lf 1400971) (lf 1400971)) (node (lf 1062946280693907620) (lf 123159932829786) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14295916739) (lf 909834889216999492) (lf 14295916739) (lf 14295916739)) (lf 3244301)) (node (node (lf 10182836929063844724740) (lf 8855256909476329340980) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1387137825643986964) (lf 1117019159881777254) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 14832853197) (lf 3227975)) (node (node (lf 120956615032972) (lf 864791192469504054) (lf 120956615032972) (lf 120956615032972)) (node (lf 96114251527134608856825886) (lf 1130512368456482842) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (lf 131407143297191) (lf 3506553))) (node (node (node (lf 1204363) (lf 774702704563159064) (lf 1204363) (lf 1204363)) (node (lf 12416589991) (lf 123158187999296) (lf 12416589991) (lf 12416589991)) (node (lf 5167996941) (lf 7231790286609372577804) (lf 5167996941) (lf 5167996941)) (lf 8523800663)) (node (node (lf 81605370723245044590002182) (lf 1035922479140782124) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11879702695) (lf 131956831289446) (lf 11879702695) (lf 11879702695)) (lf 9003002018649834406084) (lf 3227927)) (node (node (lf 84022336846697872777953286) (lf 864790090273521716) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 105015642841239) (lf 1130514566271811592) (lf 105015642841239) (lf 105015642841239)) (lf 105785658223678075989245982) (lf 3391829)) (node (node (lf 14966579351) (lf 8265123229802647207990) (lf 14966579351) (lf 14966579351)) (node (lf 12953526449) (lf 134702523793446) (lf 12953526449) (lf 12953526449)) (lf 1630363545429098538) (lf 819749699509993516))) (node (node (node (lf 4630683653) (lf 864774698452910104) (lf 4630683653) (lf 4630683653)) (node (lf 1400875) (lf 1026926276613275712) (lf 1400875) (lf 1400875)) (node (lf 1695823) (lf 828753600967917590) (lf 1695823) (lf 1695823)) (lf 2056429)) (node (node (lf 1187857) (lf 112161729380396) (lf 1187857) (lf 1187857)) (node (lf 11215908654132681342992) (lf 8486511192379956658252) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 66526426882133) (lf 3211559)) (node (node (lf 10268893333) (lf 12080627764) (lf 10268893333) (lf 10268893333)) (node (lf 12416639129) (lf 1130525561656688652) (lf 12416639129) (lf 12416639129)) (lf 15369789635) (lf 3490145)) (node (node (lf 2885984291) (lf 1035933474257109050) (lf 2885984291) (lf 2885984291)) (node (lf 15235375299) (lf 138001058758704) (lf 15235375299) (lf 15235375299)) (lf 61030076833871) (lf 100062672109579))) (node (node (node (lf 1122439) (lf 954846691000483864) (lf 1122439) (lf 1122439)) (node (lf 26941055131661) (lf 136353133035596) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040845519) (lf 855785095410728998) (lf 16040845519) (lf 16040845519)) (lf 3293443)) (node (node (lf 1812127763) (lf 1008900880974135340) (lf 1812127763) (lf 1812127763)) (node (lf 16174817457) (lf 131948912394326) (lf 16174817457) (lf 16174817457)) (lf 136354476007576) (lf 3522869)) (node (node (lf 50029859659795) (lf 1008906378532044854) (lf 50029859659795) (lf 50029859659795)) (node (lf 532539) (lf 1130496975025029142) (lf 532539) (lf 532539)) (lf 65428391780391) (lf 3309935)) (node (node (lf 10773348923200854310916) (lf 981896874993221690) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1026937276495052932) (lf 1130525565012131902) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 16175194289) (lf 105560230330379)))) (node (node (node (node (lf 286739) (lf 119856096591962) (lf 286739) (lf 286739)) (node (lf 10846928735012479320070) (lf 125352782102586) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 99740291233317385855918090) (lf 7969849198544423469064) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 1728691)) (node (node (lf 9887797105876965343236) (lf 7084369473998944649260) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1433647) (lf 131956025983066) (lf 1433647) (lf 1433647)) (node (lf 1744981) (lf 999917876880851032) (lf 1744981) (lf 1744981)) (lf 3211535)) (node (node (lf 117110136283283) (lf 954862082686664756) (lf 117110136283283) (lf 117110136283283)) (node (lf 1098977826827436180) (lf 1117024657439916144) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 1843421) (lf 3162443)) (node (node (lf 6375596059) (lf 119858981978166) (lf 6375596059) (lf 6375596059)) (node (lf 106115691372703) (lf 1130534358689366042) (lf 106115691372703) (lf 106115691372703)) (lf 1892581) (lf 3416479))) (node (node (node (lf 1597587) (lf 98966247473176) (lf 1597587) (lf 1597587)) (node (lf 1515687) (lf 131954281152576) (lf 1515687) (lf 1515687)) (node (lf 121509793849541) (lf 8191020978444014092300) (lf 121509793849541) (lf 121509793849541)) (lf 7986667575)) (node (node (lf 1433745) (lf 94566456180780) (lf 1433745) (lf 1433745)) (node (lf 12819226795) (lf 1032298) (lf 12819226795) (lf 12819226795)) (lf 9003002018649834291348) (lf 3490073)) (node (node (lf 6715326495144419672198) (lf 8855301945472603127860) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 7010591510958326464662) (lf 1103463281961631756) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1008928926708908190) (lf 3277145)) (node (node (lf 12953313433) (lf 1026920779055136822) (lf 12953313433) (lf 12953313433)) (node (lf 5033730115) (lf 1130514568285077542) (lf 5033730115) (lf 5033730115)) (lf 16175177901) (lf 94567328989228))) (node (node (node (lf 11074084997) (lf 10201251864) (lf 11074084997) (lf 11074084997)) (node (lf 90067113590792198824411146) (lf 1080969471202246720) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 909391) (lf 891813891356016662) (lf 909391) (lf 909391)) (lf 69826438225983)) (node (node (lf 3288473609) (lf 123156845821996) (lf 3288473609) (lf 3288473609)) (node (lf 11216124835161333678096) (lf 1117004866230616140) (lf 11216124835161333678096) (lf 11216124835161333678096)) (lf 66526426882073) (lf 3326247)) (node (node (lf 12416393367) (lf 8855392017465150701620) (lf 12416393367) (lf 12416393367)) (node (lf 12416622745) (lf 1130494775867523092) (lf 12416622745) (lf 12416622745)) (lf 195719848542276) (lf 3424613)) (node (node (lf 15235063971) (lf 105561572507706) (lf 15235063971) (lf 15235063971)) (node (lf 11953868503918561476612) (lf 1130522265537675312) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 110620845065368920025317422) (lf 1138746))) (node (node (node (lf 1122313) (lf 1008889885857857560) (lf 1122313) (lf 1122313)) (node (lf 3288703013) (lf 123159530176596) (lf 3288703013) (lf 3288703013)) (node (lf 1513262256589733904) (lf 972878685722574886) (lf 1513262256589733904) (lf 1513262256589733904)) (lf 3482023)) (node (node (lf 10403094675) (lf 9150566939844758159404) (lf 10403094675) (lf 10403094675)) (node (lf 3691421747) (lf 1035947768177016922) (lf 3691421747) (lf 3691421747)) (lf 50033349713947) (lf 3391803)) (node (node (lf 10404368998033136959498) (lf 1080963973643714614) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 532525) (lf 1130511268676403222) (lf 532525) (lf 532525)) (lf 16040911075) (lf 3441009)) (node (node (lf 15369281699) (lf 116554004594746) (lf 15369281699) (lf 15369281699)) (node (lf 12027664488512300269574) (lf 1130534361507938372) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 974931) (lf 14228217940)))) (node (node (node (node (lf 1138821) (lf 126452293746699) (lf 1138821) (lf 1138821)) (node (lf 12282290339) (lf 131948912394298) (lf 12282290339) (lf 12282290339)) (node (lf 120410416439491) (lf 5534689831825006821388) (lf 120410416439491) (lf 120410416439491)) (lf 2007253)) (node (node (lf 13758472325) (lf 864785690750566444) (lf 13758472325) (lf 13758472325)) (node (lf 7449485359) (lf 15033253984) (lf 7449485359) (lf 7449485359)) (node (lf 1531272257522515988) (lf 8781650082664010203198) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3326223)) (node (node (lf 14295408773) (lf 1026919677798334516) (lf 14295408773) (lf 14295408773)) (node (lf 34638307581975) (lf 1130488177992351752) (lf 34638307581975) (lf 34638307581975)) (lf 1826911) (lf 3375437)) (node (node (lf 1302683) (lf 12214681654) (lf 1302683) (lf 1302683)) (node (lf 105565935485086) (lf 138001058660388) (lf 105565935485086) (lf 105565935485086)) (lf 16712081637) (lf 3441023))) (node (node (node (lf 872488965) (lf 954846689523875864) (lf 872488965) (lf 872488965)) (node (lf 12416491657) (lf 954868681233039424) (lf 12416491657) (lf 12416491657)) (node (lf 130305886871693) (lf 882806691430170636) (lf 130305886871693) (lf 130305886871693)) (lf 2039929)) (node (node (lf 1695883) (lf 864785692227010604) (lf 1695883) (lf 1695883)) (node (lf 16040583343) (lf 954875276960628812) (lf 16040583343) (lf 16040583343)) (lf 48934106488855) (lf 3277083)) (node (node (lf 819742003734659206) (lf 12080300084) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 9076653869361651826838) (lf 1130493675819008012) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 6510338137) (lf 3440987)) (node (node (lf 1581201) (lf 1116992771602710582) (lf 1581201) (lf 1581201)) (node (lf 13356277955) (lf 1130500274902138922) (lf 13356277955) (lf 13356277955)) (lf 1080994217999302828) (lf 12080021515))) (node (node (node (lf 13221601413) (lf 131951596797976) (lf 13221601413) (lf 13221601413)) (node (lf 783720904639398026) (lf 1116998269160849472) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 6375989319) (lf 972878684917268506) (lf 6375989319) (lf 6375989319)) (lf 3162371)) (node (node (lf 1187981) (lf 131952938975276) (lf 1187981) (lf 1187981)) (node (lf 12953460911) (lf 1080980466318360660) (lf 12953460911) (lf 12953460911)) (lf 66526963769369) (lf 3260715)) (node (node (lf 10268876937) (lf 98964503085108) (lf 10268876937) (lf 10268876937)) (node (lf 16711688377) (lf 1130507970007253012) (lf 16711688377) (lf 16711688377)) (lf 15369789637) (lf 3424615)) (node (node (lf 12013887651) (lf 14630469690) (lf 12013887651) (lf 12013887651)) (node (lf 125908377182403) (lf 138001998348358) (lf 125908377182403) (lf 125908377182403)) (lf 131957436235950) (lf 126452897726522))) (node (node (node (lf 1188963496839159814) (lf 1008889887871205400) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 97318390292621) (lf 136353669906516) (lf 97318390292621) (lf 97318390292621)) (node (lf 1728595) (lf 972878685991010346) (lf 1728595) (lf 1728595)) (lf 3178761)) (node (node (lf 12013723795) (lf 94566456573996) (lf 12013723795) (lf 12013723795)) (node (lf 12282405043) (lf 1117012562409242714) (lf 12282405043) (lf 12282405043)) (lf 122610245001371) (lf 3547567)) (node (node (lf 981871590588432522) (lf 7527136373262611120182) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 35738356244511) (lf 1130534358420930582) (lf 35738356244511) (lf 35738356244511)) (lf 16040911015) (lf 3391859)) (node (node (lf 11611185285) (lf 126450683002938) (lf 11611185285) (lf 11611185285)) (node (lf 113263053914246) (lf 1130525565817438282) (lf 113263053914246) (lf 113263053914246)) (lf 679987) (lf 15033524320))))) (node (node (node (node (node (lf 155653) (lf 981896878281670732) (lf 155653) (lf 155653)) (node (lf 99517413499013) (lf 1035947767908483130) (lf 99517413499013) (lf 99517413499013)) (node (lf 1663051) (lf 828743704423596040) (lf 1663051) (lf 1663051)) (lf 2023635)) (node (node (lf 614411) (lf 7527082324569524437036) (lf 614411) (lf 614411)) (node (lf 130304007577741) (lf 868438) (lf 130304007577741) (lf 130304007577741)) (node (lf 6107586627) (lf 972881985465417790) (lf 6107586627) (lf 6107586627)) (lf 3326217)) (node (node (lf 29138736029715) (lf 100067638165556) (lf 29138736029715) (lf 29138736029715)) (node (lf 1482805) (lf 1117019159479009382) (lf 1482805) (lf 1482805)) (lf 9224371956382669815962) (lf 3342661)) (node (node (lf 1220749) (lf 864791191127326774) (lf 1220749) (lf 1220749)) (node (lf 69823216705583) (lf 138001058578458) (lf 69823216705583) (lf 69823216705583)) (lf 127008828350631) (lf 3424633))) (node (node (node (lf 1204359) (lf 131949851967499) (lf 1204359) (lf 1204359)) (node (lf 12416508069) (lf 116561118134336) (lf 12416508069) (lf 12416508069)) (node (lf 981897982089117834) (lf 6493920523659648335884) (lf 981897982089117834) (lf 981897982089117834)) (lf 8121147479)) (node (node (lf 385035) (lf 981879282807029804) (lf 385035) (lf 385035)) (node (lf 7449468967) (lf 136354743648356) (lf 7449468967) (lf 7449468967)) (lf 117112149942421) (lf 3326229)) (node (node (lf 30238650343447) (lf 105565196386356) (lf 30238650343447) (lf 30238650343447)) (node (lf 105015777091735) (lf 138001058430984) (lf 105015777091735) (lf 105015777091735)) (lf 69825364451415) (lf 3293521)) (node (node (lf 12819095707) (lf 8043699250522946633782) (lf 12819095707) (lf 12819095707)) (node (lf 106115691389105) (lf 1130534359360454692) (lf 106115691389105) (lf 106115691389105)) (lf 61030076604459) (lf 10201653272))) (node (node (node (lf 2483134469) (lf 105563317338136) (lf 2483134469) (lf 2483134469)) (node (lf 1450121) (lf 981890280339488832) (lf 1450121) (lf 1450121)) (node (lf 1062970472097464460) (lf 828753600833699860) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 16711884985)) (node (node (lf 1695903) (lf 8855301941074556616748) (lf 1695903) (lf 1695903)) (node (lf 62126769446957) (lf 981896874993303628) (lf 62126769446957) (lf 62126769446957)) (lf 103367511405016791359471638) (lf 3227941)) (node (node (lf 48929945329673) (lf 12080463924) (lf 48929945329673) (lf 48929945329673)) (node (lf 136901614297269) (lf 1130507969470382092) (lf 136901614297269) (lf 136901614297269)) (lf 6913040483) (lf 3318163)) (node (node (lf 1008911880251703440) (lf 981890277923356730) (lf 1008911880251703440) (lf 1008911880251703440)) (node (lf 14161600707) (lf 1130514568553513002) (lf 14161600707) (lf 14161600707)) (lf 62129856897071) (lf 12214951990))) (node (node (node (lf 188423) (lf 9150503878454858579992) (lf 188423) (lf 188423)) (node (lf 1417261) (lf 126457528238156) (lf 1417261) (lf 1417261)) (node (lf 16040714443) (lf 8781505953182282924068) (lf 16040714443) (lf 16040714443)) (lf 3252619)) (node (node (lf 1204243) (lf 8265096202707324796972) (lf 1204243) (lf 1204243)) (node (lf 132504104607917) (lf 119853881704534) (lf 132504104607917) (lf 132504104607917)) (lf 123159866671256) (lf 3309873)) (node (node (lf 14564139161) (lf 954863182198292534) (lf 14564139161) (lf 14564139161)) (node (lf 34638576050203) (lf 1130488178931875862) (lf 34638576050203) (lf 34638576050203)) (lf 61029808365639) (lf 3457387)) (node (node (lf 55528894341157) (lf 16107044922) (lf 55528894341157) (lf 55528894341157)) (node (lf 1026937276964839618) (lf 1130511271360757822) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 7584210993) (lf 136348770959418)))) (node (node (node (node (lf 155659) (lf 1080983766665396314) (lf 155659) (lf 155659)) (node (lf 1368103) (lf 123152416636986) (lf 1368103) (lf 1368103)) (node (lf 58829979607107) (lf 7969759126551875895304) (lf 58829979607107) (lf 58829979607107)) (lf 2056371)) (node (node (lf 1663115) (lf 9150395803058917769260) (lf 1663115) (lf 1663115)) (node (lf 1062946280693907596) (lf 125358956118106) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14295916691) (lf 972885284000301124) (lf 14295916691) (lf 14295916691)) (lf 3293453)) (node (node (lf 10182981044251920580612) (lf 864790088797077556) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 101716973625493) (lf 1117024657037197418) (lf 101716973625493) (lf 101716973625493)) (lf 1810651) (lf 3260743)) (node (node (lf 1302559) (lf 112162400469046) (lf 1302559) (lf 1302559)) (node (lf 96114251527134608588390430) (lf 1130514567479771162) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 135805189808295) (lf 3539321))) (node (node (node (lf 1335435) (lf 8043555118842196099096) (lf 1335435) (lf 1335435)) (node (lf 11879637129) (lf 125357211287616) (lf 11879637129) (lf 11879637129)) (node (lf 42336231399437) (lf 7305577262904345001996) (lf 42336231399437) (lf 42336231399437)) (lf 8523800631)) (node (node (lf 1187979) (lf 94565114003500) (lf 1187979) (lf 1187979)) (node (lf 12819243183) (lf 15436071014) (lf 12819243183) (lf 12819243183)) (lf 9003002018649834406036) (lf 3277079)) (node (node (lf 84023517438318590189256710) (lf 8043645206227906461748) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 105015642742935) (lf 1130522262853320712) (lf 105015642742935) (lf 105015642742935)) (lf 123160269373646) (lf 3424597)) (node (node (lf 14966841503) (lf 981884781439172662) (lf 14966841503) (lf 14966841503)) (node (lf 106115624272048) (lf 138001058676774) (lf 106115624272048) (lf 106115624272048)) (lf 1630361895557480490) (lf 94567328596012))) (node (node (node (lf 4630814725) (lf 9150449835259330035736) (lf 4630814725) (lf 4630814725)) (node (lf 58827026571307) (lf 1035933474525855808) (lf 58827026571307) (lf 58827026571307)) (node (lf 647243) (lf 7969741119849947774998) (lf 647243) (lf 647243)) (lf 2056413)) (node (node (lf 1140957193) (lf 116559775957036) (lf 1140957193) (lf 1140957193)) (node (lf 11216124835161333678124) (lf 9150593979034708475980) (lf 11216124835161333678124) (lf 11216124835161333678124)) (lf 48934106603545) (lf 3227943)) (node (node (lf 84122774184073) (lf 8486421107193269551156) (lf 84122774184073) (lf 84122774184073)) (node (lf 16711622839) (lf 1130534357749841932) (lf 16711622839) (lf 16711622839)) (lf 15369789603) (lf 3514795)) (node (node (lf 2886000675) (lf 105560230330426) (lf 2886000675) (lf 2886000675)) (node (lf 8338874188302428700867) (lf 1130507971886301232) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 61030076833839) (lf 100064887128118))) (node (node (node (lf 1237127) (lf 8855392002071987912728) (lf 1237127) (lf 1237127)) (node (lf 3020251173) (lf 13691240524) (lf 3020251173) (lf 3020251173)) (node (lf 1071978770998051014) (lf 882806693175001126) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 3318163)) (node (node (lf 3422773267) (lf 94565114232876) (lf 3422773267) (lf 3422773267)) (node (lf 132504104607889) (lf 131949851967574) (lf 132504104607889) (lf 132504104607889)) (lf 1117015867454554264) (lf 3359031)) (node (node (lf 50031738740763) (lf 1026920777309962294) (lf 50031738740763) (lf 50031738740763)) (node (lf 483381) (lf 1130500273559961622) (lf 483381) (lf 483381)) (lf 61029808136231) (lf 3342703)) (node (node (lf 10773348927599370608644) (lf 1035940071326974010) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 1026937276964839556) (lf 1130534361105285182) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 16175177905) (lf 105562445267008)))) (node (node (node (node (lf 548883) (lf 123154631475296) (lf 548883) (lf 548883)) (node (lf 10847144907794593103878) (lf 126450951569466) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 99740291233317385788735498) (lf 8781505937789120135176) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 9224480056518695862450)) (node (node (lf 81000834017446539126980612) (lf 100067101294636) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3288719403) (lf 136354072559706) (lf 3288719403) (lf 3288719403)) (node (lf 46734814781461) (lf 1071975470918910040) (lf 46734814781461) (lf 46734814781461)) (lf 3244303)) (node (node (lf 12147957909) (lf 98961818337332) (lf 12147957909) (lf 12147957909)) (node (lf 1098979476296204436) (lf 1130480481410842632) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 14832804045) (lf 3195211)) (node (node (lf 4228112407) (lf 123157516910646) (lf 4228112407) (lf 4228112407)) (node (lf 864796144030826654) (lf 1130494776941264932) (lf 864796144030826654) (lf 864796144030826654)) (lf 16712081639) (lf 3359103))) (node (node (node (lf 1597603) (lf 810731501582188568) (lf 1597603) (lf 1597603)) (node (lf 1368201) (lf 136352327729216) (lf 1368201) (lf 1368201)) (node (lf 130305886871749) (lf 8781316788803793485836) (lf 130305886871749) (lf 130305886871749)) (lf 16712130791)) (node (node (lf 1695889) (lf 105564659515436) (lf 1695889) (lf 1695889)) (node (lf 16040452267) (lf 136355548954736) (lf 16040452267) (lf 16040452267)) (lf 48934106587207) (lf 3162395)) (node (node (lf 711652314142883974) (lf 864790092957876276) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 9076653869361651925158) (lf 1130484879725854732) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 123160269275294) (lf 3342681)) (node (node (lf 15101075615) (lf 1035927978309894198) (lf 15101075615) (lf 15101075615)) (node (lf 5033746499) (lf 1130522264866586662) (lf 5033746499) (lf 5033746499)) (lf 15906676941) (lf 819754097556504628))) (node (node (node (lf 13221568645) (lf 123155503644696) (lf 13221568645) (lf 13221568645)) (node (lf 90068884478223274941366282) (lf 1116998268758081600) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5302214727) (lf 972878684648833046) (lf 5302214727) (lf 5302214727)) (lf 1720444884563640414)) (node (node (lf 139273) (lf 125355869110316) (lf 139273) (lf 139273)) (node (lf 11216124835161333661712) (lf 1026937269984608340) (lf 11216124835161333661712) (lf 11216124835161333661712)) (lf 66526963769429) (lf 3162411)) (node (node (lf 14563877015) (lf 981883681927544884) (lf 14563877015) (lf 14563877015)) (node (lf 16711622837) (lf 1130496974890811412) (lf 16711622837) (lf 16711622837)) (lf 195719848542244) (lf 3457381)) (node (node (lf 11476983971) (lf 13690830906) (lf 11476983971) (lf 11476983971)) (node (lf 11953940561512599404548) (lf 1130525564072607792) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 110621361578709332567638062) (lf 112159514787898))) (node (node (node (lf 9739988966106397196292) (lf 83571340132376) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 26941055082509) (lf 126458065109076) (lf 26941055082509) (lf 26941055082509)) (node (lf 1513271052682756112) (lf 999900283486847014) (lf 1513271052682756112) (lf 1513271052682756112)) (lf 3514795)) (node (node (lf 12013707411) (lf 981879285223211052) (lf 12013707411) (lf 12013707411)) (node (lf 3959857203) (lf 8855473103149164445786) (lf 3959857203) (lf 3959857203)) (lf 1558297154224275530) (lf 3244351)) (node (node (lf 10404369013426501148682) (lf 1116992771199549494) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 434221) (lf 1130512368188047382) (lf 434221) (lf 434221)) (lf 15504007367) (lf 3457393)) (node (node (lf 99517413499043) (lf 1008922871206674490) (lf 99517413499043) (lf 99517413499043)) (node (lf 12027736546106338197510) (lf 1130514570432561222) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 974899) (lf 1106006)))) (node (node (node (node (lf 1204357) (lf 131948912394247) (lf 1204357) (lf 1204357)) (node (lf 12282355879) (lf 8456585274) (lf 12282355879) (lf 12282355879)) (node (lf 8043708269824413548682) (lf 5682263784414951669772) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 2007221)) (node (node (lf 13758734477) (lf 11543199788) (lf 13758734477) (lf 13758734477)) (node (lf 3154468903) (lf 136354475212896) (lf 3154468903) (lf 3154468903)) (lf 1531270608053633044) (lf 3178773)) (node (node (lf 14295670933) (lf 98963160514612) (lf 14295670933) (lf 14295670933)) (node (lf 11437512784544503578662) (lf 1130493675550572552) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 53332690034775) (lf 3391821)) (node (node (lf 1302679) (lf 131953610063926) (lf 1302679) (lf 1302679)) (node (lf 864796144030826654) (lf 1130507971080994852) (lf 864796144030826654) (lf 864796144030826654)) (lf 1974501) (lf 3473791))) (node (node (node (lf 1409359877) (lf 83568655548440) (lf 1409359877) (lf 1409359877)) (node (lf 1515685) (lf 8855392024062220468288) (lf 1515685) (lf 1515685)) (node (lf 130305886822541) (lf 909828289194442764) (lf 130305886822541) (lf 130305886822541)) (lf 206716307161176)) (node (node (lf 1302663) (lf 8265006130714777223212) (lf 1302663) (lf 1302663)) (node (lf 8781505959783715651750) (lf 8265096220299510841420) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 52232641470535) (lf 3293467)) (node (node (lf 1253401) (lf 119858847760436) (lf 1253401) (lf 1253401)) (node (lf 9076653868811560468630) (lf 1130494775330652172) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 193520556818520) (lf 3473755)) (node (node (lf 1843393) (lf 12885426234) (lf 1843393) (lf 1843393)) (node (lf 13624713411) (lf 138001058709546) (lf 13624713411) (lf 13624713411)) (lf 1957999) (lf 1026919680415924276))) (node (node (node (lf 11074183301) (lf 136349643374616) (lf 11074183301) (lf 11074183301)) (node (lf 783720904639398026) (lf 116561923440716) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 7449731143) (lf 999900282681540634) (lf 7449731143) (lf 7449731143)) (lf 3187075)) (node (node (lf 11879456909) (lf 136350985551916) (lf 11879456909) (lf 11879456909)) (node (lf 16174686383) (lf 1117009263874195540) (lf 16174686383) (lf 16174686383)) (lf 12691792317210438565912) (lf 3309867)) (node (node (lf 14563877013) (lf 1080962875072053300) (lf 14563877013) (lf 14563877013)) (node (lf 9150449853405433594008) (lf 1130512368053829652) (lf 9150449853405433594008) (lf 9150449853405433594008)) (lf 15906676933) (lf 3457383)) (node (node (lf 15235113123) (lf 15033172026) (lf 15235113123) (lf 15235113123)) (node (lf 125908377247941) (lf 138002266783818) (lf 125908377247941) (lf 125908377247941)) (lf 131957436039342) (lf 7114014727))) (node (node (node (lf 684626317392527492) (lf 6715425585324827770924) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 130304007577771) (lf 14228111444) (lf 130304007577771) (lf 130304007577771)) (node (lf 5839167571) (lf 1071957877793341482) (lf 5839167571) (lf 5839167571)) (lf 3211529)) (node (node (lf 14161207443) (lf 1080958477025542188) (lf 14161207443) (lf 14161207443)) (node (lf 12148170915) (lf 119855224012890) (lf 12148170915) (lf 12148170915)) (lf 9224371956933029675210) (lf 3178821)) (node (node (lf 1269909) (lf 864791189785149494) (lf 1269909) (lf 1269909)) (node (lf 69823350956091) (lf 1130493676758532122) (lf 69823350956091) (lf 69823350956091)) (lf 16577781959) (lf 3424627)) (node (node (lf 15369347237) (lf 7114244154) (lf 15369347237) (lf 15369347237)) (node (lf 1035941177349128326) (lf 1130534361910591562) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 1666396739890462770) (lf 15435874315))))) (node (node (node (node (node (lf 286725) (lf 1035940071326973959) (lf 286725) (lf 286725)) (node (lf 125906229502117) (lf 119853881704506) (lf 125906229502117) (lf 125906229502117)) (node (lf 50032947060803) (lf 828744803935240200) (lf 50032947060803) (lf 50032947060803)) (lf 2023603)) (node (node (lf 1155211) (lf 7822230229749414133804) (lf 1155211) (lf 1155211)) (node (lf 130303739076749) (lf 16643981398) (lf 130303739076749) (lf 130303739076749)) (node (lf 6107586579) (lf 999903583229689918) (lf 6107586579) (lf 6107586579)) (lf 3178765)) (node (node (lf 29138736029701) (lf 7527091336166825705524) (lf 29138736029701) (lf 29138736029701)) (node (lf 3557187621) (lf 9150666050922397696102) (lf 3557187621) (lf 3557187621)) (lf 15101305051) (lf 3162439)) (node (node (lf 1810581) (lf 8855301946572114755638) (lf 1810581) (lf 1810581)) (node (lf 69823216705567) (lf 1130507970409906202) (lf 69823216705567) (lf 69823216705567)) (lf 135805726941383) (lf 3449251))) (node (node (node (lf 1335431) (lf 94568200896536) (lf 1335431) (lf 1335431)) (node (lf 11208532105) (lf 12885606464) (lf 11208532105) (lf 11208532105)) (node (lf 1679437) (lf 828743704692031500) (lf 1679437) (lf 1679437)) (lf 8121147447)) (node (node (lf 253959) (lf 1008900880973905964) (lf 253959) (lf 253959)) (node (lf 7449600047) (lf 15301853284) (lf 7449600047) (lf 7449600047)) (lf 121510599237781) (lf 3162391)) (node (node (lf 47830836387863) (lf 7527136372163099492404) (lf 47830836387863) (lf 47830836387863)) (node (lf 101717107859607) (lf 1130507969201946632) (lf 101717107859607) (lf 101717107859607)) (lf 105785658228184424664186958) (lf 3342673)) (node (node (lf 14966579355) (lf 918834387998048310) (lf 14966579355) (lf 14966579355)) (node (lf 12953575609) (lf 1130496976098770982) (lf 12953575609) (lf 12953575609)) (lf 58830516477995) (lf 83572212875288))) (node (node (node (lf 4630618117) (lf 7822284261949826400280) (lf 4630618117) (lf 4630618117)) (node (lf 1515657) (lf 1008911876761583680) (lf 1515657) (lf 1515657)) (node (lf 8707854107422429315212) (lf 972878684514615316) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1121531563521802424)) (node (node (lf 1695919) (lf 9150449846254446313516) (lf 1695919) (lf 1695919)) (node (lf 62125695672337) (lf 981896876067078220) (lf 62125695672337) (lf 62125695672337)) (lf 1777753) (lf 3309861)) (node (node (lf 1261056275853262868) (lf 131953475846196) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 12953526455) (lf 1130512367516958732) (lf 12953526455) (lf 12953526455)) (lf 7181475939) (lf 3342687)) (node (node (lf 1335331) (lf 1008911876090232890) (lf 1335331) (lf 1335331)) (node (lf 15235342531) (lf 1130525563669954602) (lf 15235342531) (lf 15235342531)) (lf 69826572574767) (lf 918834388870463542))) (node (node (node (lf 319495) (lf 8412670144302153367576) (lf 319495) (lf 319495)) (node (lf 26941055131685) (lf 13691076684) (lf 26941055131685) (lf 26941055131685)) (node (lf 14966972615) (lf 828755801064947750) (lf 14966972615) (lf 14966972615)) (lf 3260675)) (node (node (lf 1543675923) (lf 8486457131592242069548) (lf 1543675923) (lf 1543675923)) (node (lf 132503030833297) (lf 119855223881814) (lf 132503030833297) (lf 132503030833297)) (lf 1117015867454554264) (lf 3391797)) (node (node (lf 7969822186296669536392) (lf 100061329965110) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 32439015923739) (lf 1130493676490096662) (lf 32439015923739) (lf 32439015923739)) (lf 61029808365607) (lf 3244399)) (node (node (lf 10773132750418740527108) (lf 16643981370) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 954875284410613892) (lf 1130512370872401982) (lf 954875284410613892) (lf 954875284410613892)) (lf 202317723713584) (lf 9329164346)))) (node (node (node (node (lf 286731) (lf 119855223881735) (lf 286731) (lf 286731)) (node (lf 56628540137507) (lf 1080987063388209210) (lf 56628540137507) (lf 56628540137507)) (node (lf 99739700883462732043010058) (lf 972878683709308936) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 1859795)) (node (node (lf 1155085) (lf 810742499382820908) (lf 1155085) (lf 1155085)) (node (lf 1062944631225090188) (lf 126458467762266) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14698569923) (lf 972886383511928902) (lf 14698569923) (lf 14698569923)) (lf 3326221)) (node (node (lf 12147925139) (lf 12080070708) (lf 12147925139) (lf 12147925139)) (node (lf 1098979476296319140) (lf 131949851967594) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 15101305045) (lf 3293511)) (node (node (lf 2080595991) (lf 116560447045686) (lf 2080595991) (lf 2080595991)) (node (lf 96114251522628260181950494) (lf 1130522264061280282) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 9076870067985174806694) (lf 3187075))) (node (node (node (lf 1597579) (lf 774702705905336344) (lf 1597579) (lf 1597579)) (node (lf 1450151) (lf 126456722931776) (lf 1450151) (lf 1450151)) (node (lf 5167947789) (lf 7453151215494289850380) (lf 5167947789) (lf 5167947789)) (lf 7986798679)) (node (node (lf 1187975) (lf 1080958476085575724) (lf 1187975) (lf 1187975)) (node (lf 16040468655) (lf 16107044970) (lf 16040468655) (lf 16040468655)) (lf 9002984002601856041108) (lf 3293463)) (node (node (lf 84023517546404981246148614) (lf 8265006135112823734324) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 135802505322663) (lf 1130525561388253192) (lf 135802505322663) (lf 135802505322663)) (lf 1008928926708908190) (lf 3490133)) (node (node (lf 1581215) (lf 981884782781349942) (lf 1581215) (lf 1581215)) (node (lf 1597507) (lf 1130507971215212582) (lf 1597507) (lf 1597507)) (lf 16175177957) (lf 11543830572))) (node (node (node (lf 9463472261) (lf 112160387203096) (lf 9463472261) (lf 9463472261)) (node (lf 58827831877675) (lf 8855473088855513284672) (lf 58827831877675) (lf 58827831877675)) (node (lf 647239) (lf 8191120063133374562326) (lf 647239) (lf 647239)) (lf 1941725)) (node (node (lf 3288473613) (lf 11543429164) (lf 3288473613) (lf 3288473613)) (node (lf 11216124826914795126800) (lf 1035940072937799756) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 66526963769431) (lf 3260711)) (node (node (lf 119307280507029) (lf 8265096207105371308084) (lf 119307280507029) (lf 119307280507029)) (node (lf 12953526453) (lf 1130485979774369812) (lf 12953526453) (lf 12953526453)) (lf 1035953273856082082) (lf 3375461)) (node (node (lf 11476967587) (lf 1080969471201902650) (lf 11476967587) (lf 11476967587)) (node (lf 1613893) (lf 1130512369932877872) (lf 1613893) (lf 1613893)) (lf 69826438324303) (lf 1105978))) (node (node (node (lf 1368199) (lf 9150539907251877609496) (lf 1368199) (lf 1368199)) (node (lf 24741897609229) (lf 14227783764) (lf 24741897609229) (lf 24741897609229)) (node (lf 7584096333) (lf 891813892429758502) (lf 7584096333) (lf 7584096333)) (lf 3350935)) (node (node (lf 5570256915) (lf 94566456410156) (lf 5570256915) (lf 5570256915)) (node (lf 8855301943827497320592) (lf 8486511200076538052698) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 1794139) (lf 3424567)) (node (node (lf 50031738707987) (lf 1035927976698921014) (lf 50031738707987) (lf 50031738707987)) (node (lf 483373) (lf 138001058545686) (lf 483373) (lf 483373)) (lf 13208400242012121219142) (lf 3375473)) (node (node (lf 11611185315) (lf 112157300195386) (lf 11611185315) (lf 11611185315)) (node (lf 1630279) (lf 1130512371275055172) (lf 1630279) (lf 1630279)) (lf 132507124990128) (lf 13691347020)))) (node (node (node (node (lf 548899) (lf 126450951569415) (lf 548899) (lf 548899)) (node (lf 10847144912193109417990) (lf 1080990361923141690) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 120410416455883) (lf 7969903241739952013320) (lf 120410416455883) (lf 120410416455883)) (lf 2040053)) (node (node (lf 9887797121270329483274) (lf 819749697295401004) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 3288719399) (lf 14630764634) (lf 3288719399) (lf 3288719399)) (node (lf 48933972254741) (lf 1071978769453793374) (lf 48933972254741) (lf 48933972254741)) (lf 3260687)) (node (node (lf 14295441557) (lf 981883680853540916) (lf 14295441557) (lf 14295441557)) (node (lf 1499191) (lf 1130484879457419272) (lf 1499191) (lf 1499191)) (lf 1810645) (lf 3244363)) (node (node (lf 6375596055) (lf 125356540198966) (lf 6375596055) (lf 6375596055)) (node (lf 105565935550638) (lf 1130496975964553252) (lf 105565935550638) (lf 105565935550638)) (lf 1974503) (lf 3383707))) (node (node (node (lf 7158066364012550996100) (lf 100065759117336) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12416589989) (lf 12885934144) (lf 12416589989) (lf 12416589989)) (node (lf 112713566560397) (lf 828744804203675660) (lf 112713566560397) (lf 112713566560397)) (lf 16712130743)) (node (node (lf 1302667) (lf 7527136367765052981292) (lf 1302667) (lf 1302667)) (node (lf 12819226791) (lf 16107159664) (lf 12819226791) (lf 12819226791)) (lf 52232775721031) (lf 3195163)) (node (node (lf 819738705199775878) (lf 112162266251316) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 9076653869361651925142) (lf 1130485979237498892) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 122610177917086) (lf 3359067)) (node (node (lf 1581209) (lf 100064014712886) (lf 1581209) (lf 1581209)) (node (lf 5570617411) (lf 1130525563401519142) (lf 5570617411) (lf 5570617411)) (lf 15906676909) (lf 98965375107124))) (node (node (node (lf 10000375941) (lf 125354526933016) (lf 10000375941) (lf 10000375941)) (node (lf 90068884532267570048622602) (lf 105561572851776) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 6375989323) (lf 1071957876451164182) (lf 6375989323) (lf 6375989323)) (lf 1720444884563640382)) (node (node (lf 401425) (lf 126455380754476) (lf 401425) (lf 401425)) (node (lf 11879702701) (lf 1035944469373567060) (lf 11879702701) (lf 11879702701)) (lf 53332287332377) (lf 3195179)) (node (node (lf 119307280507017) (lf 8855419039062914973748) (lf 119307280507017) (lf 119307280507017)) (node (lf 136901614280857) (lf 1130500273425743892) (lf 136901614280857) (lf 136901614280857)) (lf 1603336999258325028) (lf 3506533)) (node (node (lf 12013854883) (lf 14227767354) (lf 12013854883) (lf 12013854883)) (node (lf 117111747289283) (lf 1130534360165761072) (lf 117111747289283) (lf 117111747289283)) (lf 110621361578709332299202606) (lf 119856096297018))) (node (node (node (lf 9739988966106397196292) (lf 8265123213309972791320) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 3288702989) (lf 14227947604) (lf 3288702989) (lf 3288702989)) (node (lf 12396716473472877428752) (lf 1071957877524906022) (lf 12396716473472877428752) (lf 12396716473472877428752)) (lf 3547567)) (node (node (lf 14161191059) (lf 8855473077860397006892) (lf 14161191059) (lf 14161191059)) (node (lf 3557187619) (lf 1035947769519194202) (lf 3557187619) (lf 3557187619)) (lf 1558295504352788506) (lf 3277119)) (node (node (lf 85232590957989897410068490) (lf 100064014319670) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1564735) (lf 1130514567211335702) (lf 1564735) (lf 1564735)) (lf 16577847527) (lf 3482023)) (node (node (lf 125906229436579) (lf 116555346772026) (lf 125906229436579) (lf 125906229436579)) (node (lf 12027736550504854511622) (lf 1130525565549002822) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 811091) (lf 1138774)))) (node (node (node (node (lf 1335429) (lf 9060728938) (lf 1335429) (lf 1335429)) (node (lf 15503581351) (lf 131949851967546) (lf 15503581351) (lf 15503581351)) (node (lf 927853687049044106) (lf 6051198665889813790732) (lf 927853687049044106) (lf 927853687049044106)) (lf 2023543)) (node (node (lf 7527046280383705464964) (lf 918828887084318764) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 4228243499) (lf 15033417824) (lf 4228243499) (lf 4228243499)) (lf 1531272257522401300) (lf 3195157)) (node (node (lf 117110136283269) (lf 1080962874132086836) (lf 117110136283269) (lf 117110136283269)) (node (lf 11437512784544503578646) (lf 1130494775062216712) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 69825498701915) (lf 3178833)) (node (node (lf 1564831) (lf 136351656640566) (lf 1564831) (lf 1564831)) (node (lf 105015575691422) (lf 1130512369127571492) (lf 105015575691422) (lf 105015575691422)) (lf 2040037) (lf 3506559))) (node (node (node (lf 2483101701) (lf 981868287690752024) (lf 2483101701) (lf 2483101701)) (node (lf 1351817) (lf 9150539929242110165056) (lf 1351817) (lf 1351817)) (node (lf 1062970472097464516) (lf 972878683977744396) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 25233924214)) (node (node (lf 1433735) (lf 8412580083304722071596) (lf 1433735) (lf 1433735)) (node (lf 1450033) (lf 8486457149184428113996) (lf 1450033) (lf 1450033)) (lf 52232641372183) (lf 3326235)) (node (node (lf 13745439023113) (lf 123157382692916) (lf 13745439023113) (lf 13745439023113)) (node (lf 106115288719541) (lf 1130496974353940492) (lf 106115288719541) (lf 106115288719541)) (lf 15101321433) (lf 3490139)) (node (node (lf 12953264273) (lf 918839882200645690) (lf 12953264273) (lf 12953264273)) (node (lf 14161584323) (lf 1130507971483648042) (lf 14161584323) (lf 14161584323)) (lf 62129856929895) (lf 98965375500340))) (node (node (node (lf 13221666949) (lf 10201579544) (lf 13221666949) (lf 13221666949)) (node (lf 95669055742090) (lf 13690912844) (lf 95669055742090) (lf 95669055742090)) (node (lf 7449862223) (lf 828753601907441700) (lf 7449862223) (lf 7449862223)) (lf 3195139)) (node (node (lf 1187977) (lf 11543756844) (lf 1187977) (lf 1187977)) (node (lf 132504104607919) (lf 9150593983432754987092) (lf 132504104607919) (lf 132504104607919)) (lf 12691900407449987498008) (lf 3178801)) (node (node (lf 119307280490633) (lf 864791188308705334) (lf 119307280490633) (lf 119307280490633)) (node (lf 4228341803) (lf 1130514567077117972) (lf 4228341803) (lf 4228341803)) (lf 15369543845) (lf 3359083)) (node (node (lf 8338730055520019054755) (lf 15301640250) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 117111747289221) (lf 134704671424600) (lf 117111747289221) (lf 117111747289221)) (lf 1080995317645164718) (lf 9060565050))) (node (node (node (lf 106507) (lf 810742494819418156) (lf 106507) (lf 106507)) (node (lf 95119232770189) (lf 14630469718) (lf 95119232770189) (lf 95119232770189)) (node (lf 6107603027) (lf 972878686393663536) (lf 6107603027) (lf 6107603027)) (lf 3227913)) (node (node (lf 12013756563) (lf 1116987274044571692) (lf 12013756563) (lf 12013756563)) (node (lf 12148170899) (lf 1080983765792981082) (lf 12148170899) (lf 12148170899)) (lf 9224371956933029675162) (lf 3195205)) (node (node (lf 1269901) (lf 8043645207327418089526) (lf 1269901) (lf 1269901)) (node (lf 69823350956087) (lf 1130494776270176282) (lf 69823350956087) (lf 69823350956087)) (lf 15503777959) (lf 3252619)) (node (node (lf 12148056197) (lf 131948912230458) (lf 12148056197) (lf 12148056197)) (node (lf 126457193447558) (lf 1130525566756962392) (lf 126457193447558) (lf 126457193447558)) (lf 2023669) (lf 868359))))))
set_option maxRecDepth 524288 in
private def p29135 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1aac6bcc77f0d2935de34b8d7599b204aa6aec2291ab935ce05585e505a31a641688d718cda1b926b7cd6d1722065c5b24d6d831e064c5bc4d6b80120fd2005c29b0c920b2c68686df00160194034865d16d62dd436a8ce104aa35a62d28b769acf02040418b809abb0adc0438d5100de0bd40cf839b073e0e84191832d01b603240bf8d5d177a2dbc5e58b850542063c040844b00ca359606b8d0c9abf357c6b082671ac72e0c0c78b6c9ac32e040c78b6a9abf2d9c0c78b7c9abb2f2c5cd826717791a9e3c786a69ab701d40558d099a1219ea6acc4bf0261355e1198bbc9aab1da435d4d53833e0e7a6a8c1d504c5353e2b183f89a9b0e9419183969a970c5c1d08d449063337416542f585ea34445eb42f590620bd432582bf05160acc47f8be29a930a5c03380ab1a1a1a541d08665072e1b3418b82129063067c4184d479a2a0e8418b8396905b20b43644d41831e04aa418cd49062e350417a828317ae351c59880d300c609fc5e4829510620e6c15b818517722d8c68a803d0d92197433d807517c604fc1928b7a9a9320c41cb4d4784762f8a6a2c2cb19ba084a6a1c78f0d91350617a8d111a7934fe3c886b69a7b192c146829101160acc69c4d3b852234e60e782629a47067c32485371a4614b269bc4270c92338421b8bf917e60ec468e8c011a6b118c29b4d278f1e1c1a68ec44f00d2064c05586910d2a1974332871f0e1611cc28e83f29a2f1adc3c886929a23067c680c2ad19fb0ea41cd42f585ea2f8a67acd270d3132c6306860300da01bc19c8d0085eb0bd447fc19f11eb0e9c1cd48eb834a33ea17acd171a362f2417a82ad17ae099c5d2826b169a0adc5dc8317064a2dec0bf818511d523ce35687690d9d23ae5c980eb031e019c5b1823b166204fc01e80d3111f04ac03a86a7105b1e3c33d46f18f221a7a17ac831072e1bc432482f511ea067c418839b056e0e5c6888d1b17921834301837716f60ce467e834d069618ac479882d0cae32ac65342f585ea20c61d38be285eb0e5c3788d1b179223ac68e839b056e0e5c47d88b31a2233d446a860d0c062dec19c8cfd069a0d041a5848111fe223c4188625194e0bd465887811a5f1e5c3bc4d1d8c9206b40d481a518022dec5c984f117fa33845fc84bf11dd346e0458d1a91d734741d088eb033e34440418d2f07420e7c18b832d1772019c0e6829d04261b2432e86df07522f5c16580cb00da2f5c06780d3169a2cc4699c04f1a63054403e4d2f85260adc1568bb917ae019c6834d1d9a3a23ae0cf864911d63004697839b1a57031c29b4cfd9a5603940758cfc9a5f2dec0328d11074234bc14982ad05662f5c5e480831a0d34be0cf8d30999f023466748eb96f601940cf8d110c92341429288eb010a13c45c9808902f6346c0728bc91a560e846978d31873e0d1c5f14d2f9a220a4c1568bd71a1a033c696c17f169934ae032839707360c5c14982b702622ee4694c6af039a349e1098d258cda1b42475c51f0a4a067c3248bfd011a346c5e488eb11460d8c5c9817b00661094691c0c7037a0e6a690c7990ec31e4c3b04d1f8da202ac33686989a3b1bc41cb4d0f8c92343a68dc2b304bd34466888b93031e2dec5f18d19864a345e1d383969a23028c050817d02fe2d8c5a6804301221a2433086e1031a02a40508d1107360e841d482cb17ad029e05480a71a2b07341094d11831a192405c80c71a22344e29b8c009a2319240cb819316f62e4c687c0f902f534361658d0b81561b7c684c78f0d21341e32480d705961b7c32e8691015611342278d029a0b192422d84571a072fe46708bfc9a0302f405f839e8eeb02c4059839e8ce719cc3ba4cff81b201f233cc6210cf2195a67ac59f19ea237267ecb9319f7192467cc08902f533d61bb8cf499ef119c29b4cf591be32b63108cac8de30c945f143998c4218fa1cbc39901860e5a33bc2bb0bc203141cd41d98cee1bc20ebc1d703b21852679c72f0c8219d633a878a99e31df433cc6790f2933be31086588dcf1e0c3c986e6917f187445f46798cf21e0432048bf85f60c42454c8bf06d622a2676c6370c2e0d243234ceb8c4219023bec62d0cb11bb63cb86ec8e6f04a418f47318efa17f2396c7870e591ace33a86b28ddf1cdc3cb87808ce319c4377831e85db1e5c39842df85da0b7c0644ce98bd21942673c0310066153a261c1290985096e159825a8dfb0ac412e448788fe121c1e980190dfa1e3c32d47498f0a1e1c3a44ce588fa1262671c467199532fe1e18cbe99c3023423083c30849337e30e834f061d33763648cdb8f1e1b7a1fdc07107f5056e03580df02b601f2000c009000a000422784bb07e604b43868cd98ed21ab266bc3fd19ab15d42be861499a702ec060803683a707440e9861499a301c423083fa999f118c2124ccd88d60322665c1a10a5d33262268476998f037c662c06b02c601f23a0c78f0e81330e288844899831c1c3c7871e997f0234230841c997b2cac2788b2e8a6301c41dd83fc8a5b14c4062852c997708240fb80369973189c26d8640996f14643284cb58c7e1554659c7830ea31e4c3a84cb18a8e17f2657c6210b1e16f4656c63f0cae32ae3c08ca98f2e1e52653c62509a61902652c6270c8123a651e837311d1328e245848d006d328628e848109e9327e51384cf145532764c884cf1329) (ReplayFast.packedGroup 6 0x34cc1b3856b0b962ecc6708d931762117406b8afb0b7e17242f78b0e9a171e443444b0f8c922bfc50f824f02da2c0668582ce95f719a406b82f50bca0bd447c864919c22ec422e8d930cd20a6c3258b0f059e1b7c32e8afb16012c3e1338b95047a2eb22e5c2f511f206a4687881706ce15ac6998d670b952bc61338ba1047a2f722e5c2f5039a019c334829b15e2172c12a86d50dae197433086df0d96345418b83970742179416645cb85ea172c2df85c90cd2192c32485ef15fe287c06b816d1a912bc617a86690536192c2f780d708a6179457585c9049e287a575c1cd00ce192457c8a1b15e205b432e80ab0dbe1a54169866507421b341cb88f1862e34522b5c64916fe2e342b68ce117150d9e69981a91a1e205c33488f905ea192c32485a506ce2dfc2b68b8b1b822e442f285ef15f22c3c2928aea86cf0bd469981a9102e19a447c837706ce343c6b385a51b662edc6e08bb10aca364c2d284590536192c2b5826906c62bec4568a1d0cba0a2c0fc85c30dbe24741b882cc8ad7192c324856b03c2099c14588f09b67192c32484f115fa170c580c5ef15f12bee34886d504aa095c0e5816d172a02ac11f80d3163d0d9e17a8d330352343c6b388170cd209a41b34af18d221b54055816d04b115ae3248afd0b862be42d0859d15f62bc42aa8cef09e732a43a743678ace15ac0e680670b4a0a6c325864904aa1b5436b865d0cc21b7c3658d15062e0e5c1d082cd0b8623ec57e8a1d051607f4279836703c22c04697c5550bfa34bc3a74da786c6281a699c1a91a1e359c40b82f50cd20a6c47c8649174e2e04033856d178633846e08d33178a2f1c22c819309e202ac34886930d2a197433086650dbe1adc3668da704260c5c1cb83a105a6170c2df8afc902f06a468782f50cd20a6c47c86491b6633846e088171a622e9c5e38b81178a117c6e74d3380da032c06980cf164234cc59f4dcf835237045e384f1032602140338d0f1b9e02ac06580d31b6e2c826e7c08500ce1a4c34a86610cca1adc36682151b4f004c0b94d3181160acc12f8da71a7a01b40278d309b9b020c03381cd11fa372e12a86cb1b931e4436b481785ea23e43348db30352205a6e3c04f00f9205e2f288169af335e436648179b82343c14d8dc708b216942e987670cca1b3440b8bb7103b019c47e48178c9220742cb88171b922bca40ec649103a2be46e4c8fd09e22dfa6e3c0831b8219246708d0f05362e345d98bfb00ce23f422f81931b8b1b3433286951b87035c0554dc188ce348a6dfc5c115ed36f6348878f0d0d36ee02d809e9b4f022c159825f1b4e34f2698c0d91a6136e650c85c1142936de0368d311b6b19340278051031536ce17a88f90c0618242c786690c9636c62f785e5155536be01d8d6b00f2085433d80170cba1c1c1fa4dad88b211745fa466f8e2202ac337869a9ad71b24368865d0cda19ec3878d6a9b5719946d4c6950155369e04381a90566097c1cf827f064a09226d2c0d7053619246b38b8117862c8422e85e515ea285c0b68da381561a4434a865d0cca19ec3858d6b9ad601e26d0c77f0e15367e13f825e9b3b1b443a2870e9b332c0c50b824f059d364e033806917613646041829b0c92114c2f28b0315ea285c12782cf0dbe197434886c9015623f40b68b7e9b1f08546b1c1c704c5346668c8be091fb073410a466991fa358c065866900da34cc06a8b228cd3358c05088fd05ea23e45d482a500ce2db40cf8d9f177607346c78b2302fe36445c1821301d61b3c33486ad025604fc0c28b569b1f091c5e54d63833e23f404388f917520bd46ce8d9f1776368405f80c71b1e358c6cc4d8f839a363c15280670c92343c5c18da3042a158c2b68bcf19c2364c5e880ab0b4a1a4c33087151a462f542788415075e0ff26d1cd0f1706363c15280670d9a199434a80ab0326348c5ea4da191f22ea417a88fd1b3e2eec0e680871b3a363c15280670c921834304860307360e7c1a383171962036c19c82130192343c3668b830cca1a54055819317aa119c231858f179e2f442b685a5142a05b45794d9f810e183430182b304be09fc1cd839f04c60d1c00f802701b60ce469882489b3b02040418b83177633ec1598d9b8062098a6cccd8f054a019c05586950cca1b346c88d9780ce084c68a81c717760acc1314d91862e36426b1c17f1ac536560de85329b2719246878b83032614dc5ea48fd91fa36461cb83a7179523f647c88fd05e9363e324845908ba36265e88ce1179d3576064802b0269056e028815a91fb2ea469e8d1b177607341528067062e084c36686650d2a2d0403f80d108a602ac0c688fd1a1e2e0c0c98d5d17a9343e0448d0e9abb019c03f8453054a1b34332869501a202ac0c686cb0cc21c54691846308ce2f445e785a508560ed42084d238c9214da47ecb6d032e348c5ea48f985ea0adc6ae8d3d1b12363c0c6839b073e0d1c1108bcb168609ac32585ef0bca23de47b88fd11f1363e17a8d891aba34f468d82b7033e23fc1cd839f065a2f2c5a183a108a6363247ec5c911f93636041826b019e002a6c5cce117ed36266ae8d3d1a36355a6c3c0e501d623ac5c04d85971633845c64d8380ea00140954d7381ae114c6b942d185a202aa6c0c09105961a246bfc7910dc135de6bb80aa9afb1dfc3554a4f94b2294c2e48a4e9af7)) (q (ReplayFast.packedGroup 6 0x72411f8b968dcb0b2c371877f0d9a19fc6c98d670dca34541098b210e4b001c03c46e585961b943a287251b262dfc5d88d870bc61774225846b1a1a064c5db4d878c92113c5808479032614e45db8d7588d614ca166c2bf058e0aec6ba83a1033e0e7c18b8221065a176c2f085e308d211ac114823501ae0b3416a86e30efe198c3558d59052a36626acc065178e2f0c6c381971ab1366603282bb0bc211ac234846501062c3c6b7819711d62fdc5978ba317f603940e5803f1b2b0ed400c42cd81ae2dac14a82cd16ea1b8c5b38b1900d21dfc01f867f00f135d61cb82210ced159e22d84570acd35860d48325073d357e07988ea96072c0c6a4c2bb11ea34ce0628d318bc2165c2ee4b0f8bb617842f1844b05a12c0e15f82c68ba335d403386970d9e02ac2e882188cdb19b46e78b3e95f719245e28ce117852bae04582b304be098c13281c71a9129560558a539af2345247bc77f0d9920965b58b551642206609f812a8ecf034c0678b148cdb09d41358b968cd31dfc33f466580ce36ca330c5a51765159e5d98ce117610d9e03280ab1af604c2164c6490ecd0b1e47c82f50c9219a414d8367058e0b245d98b6901ae02346708065176211743308567174e020c3368397062e067c47f80c7084a00cc4758b7f031e03ac05586950cca1aac0988767897e14dc5db466d859223e41638bb305ea19a41b383a70cc319246708bb108ba2da403280d7053618343018339072e067c40b83a1018e0acc6998ba70106197605586910cba179436f82d285930d9c17a8669053623e432480670592205c05c80c705661984670842500660ebc475876716ea2dac22e856d11fa1b44336870f07e91d9e6b3864919c2019c14d8bbd17b62e140e6845d0ada063c6e282148cc30b241638bdc859308f41644567811a19241598263006a109406288f485930b24163836705ea19a432482470ace33845bb8ba11656072401f866101a6019c14d864b0bde114c2f282cf0dbe1b8c32e86650d221b2433f8215042601d42e48125104a02aa330c26504ce346c5e24567848e0bd433488f90c961824301858f0ace2e7c2b68db08acf0bd433482c700ce0a6c47c81c90cc22cac2e58dad17ea034c2b3466185ea19a41b3866111f2180c304858f0592192c3b3856d0b7e17bc32588ff05660a2c5e1826711ed1d9e33480d7011a072447c86030c12163c03382f5053619343258649042a1b2432e867b0ece2ca401f8075027e2d7447f80c7084a10840c283bd08911d9e17a845d0d92197436f8d6b05ea19a414d864b0bde17941678d9904ca346c590466180ce0a6c5b38b1916ea0724069845d0ada159e6b5821485930b1c1b382f50cd20a6c47c86490c1a180c2b3839706720b243308b6916ee338411e8b7516ce15b41338dcc8cc323e43348367058e159c16480830c0618341cb8339062e0bd432480650ece023433088ff018e10940198afb11d62dfa330c8f90c06192417a8669058e159c1cb83170c1a0d9c19c82c900ca1d9c670824b01060a6c0e68d150d96198436b825504ce09ac123823d16762e7c58e817f08ba034c6af8dd08ecf020c14d8bb3039a345436586610dae0954133823d17410b265758a5300ca0e5c18b82f5053619243048603011a33842c78a55018e0acc2128ba7178600cc22e856d11d6293440c82171ac21b3433286950ece02ac16485d294ab1924670808d073603140d68425006a098c52a8ba695d719245bb8b6b011a0acc131839b006a03142124ae9818a0e7a52acbc3178e15b425f8ae894a72c3c5e24567858e0e9c5ee88f9074e0bd43348bad0c0618243248ce10b1e192c2f78bdb0ada179458142c795d60e9c6ca8d311b8e073417a85a515d6019c22c80850cd20a6c1cb8317069a345436586cd0cc2199436b876704aa099c16182c714aa295c52985d30c4216742b38cb51491365617a8dc70b4a36545758d3108b20214334829b1ba2063c6a3826704d608f45be817f1675293e5268a4f0b86295a6a3c1cd00ce095436a86d70cba198436f86cb1a8e0b2a6e8c1cd04d235226e3c2f50cd20d9c04284591a622bac6ca8dd11b8e375468d8d8700ce0a6c0cf88ff018e37640bf8b3f04ea375a6ecc0850c9235845c080ab0d26198435b817309e214dc5e34dc79a36032c06980cf16422cfc03581611b8d375668d8dd91baa35826eccd490392375e11e8b969bab346c0d28cfb01e62d54033829b074e05fc1cb8b3f062e010c04886870d12197433086c90dc2085c16785bf0b8623ea6e8caeb0c9637446e9c23d051537461b388f9161d36565758d3105ea0d9c33488f91b2a2c3c5b54d95810a0a6c325824b0b4a0734123823d16322d9c14580d304ce373412a88fb0b86363636b8d7f059d2bae1b38b6f11f20d9c40b80c7033e180c3068339072e2bac0cb86491b2a2f82575c8f906ce205c15986030c1a0ce41cb83a105ea11643348bbd1b1a2d0c0bf8b8505ea23e41b3881705662ef42d28d3108b20214334829b0c9617bc06b85e515d5373e1338b3a9a6323e46988bac9b6700f403a4d338c92065c6ca8bb69a630bd447c866906ce2c3c5d385a50c960e9c11e828b172a099c456836b11852c3e15988178c1a180c0cf88ff06720e7a1b3c8f91a620d9a2e5cbb30ada2fd21b3c8170352343c17a8669053623e432586491ace) (ReplayFast.packedGroup 6 0x23d6045873884f3022c13c82609047018c066882291d704fc5ac4823812201dc410c6690d15207e0d282ad07351fb604182528fd70dc41b5891c8fc3192c148828f0552098a379c7930de51b6e3b486da8fbf1be434747cb8e8a1a323c2cd1117051ce60ea82b104c51cae5bc865316f51b5668480768ceb19d4397466b8e9214f2203c7930e710dee3c3878486971a6405542cd970e343c5b842c396de0b066878b84820f1e4c395410585820b0c166810702090b6e5ec8247164d041e1bd8107179a19240cd817b02fe00c40798b4516b601fc067804301221a2434387910f1e1b8436a82db04c60a4c15a82cf0bca2fb216dcb4500fe2f345df829504aa07340e58baf173a08945ec421d84c62efa083cd0f0c96041c10e84070cd60eb40bf823d052108761bd860d0c06192c19e8337043a3544112834705160d2a083c37b0c1a180c32583a106960b6c19e8337043a354447a4105859a2e1c083810505b70e844c282db1439041616082cd170e041c20382c317060a64325866b075a04145c08d670fbe0a2c5bf823b039a2c6c12a80d30daa336c165410585860b345c381070cd60eb41a7810517060b0415882b516fe2e4c03387e10f960db44ad47cb85320e0c1c387cb1ae5041e08282c317060b345c38299058218343018317043a2dfc19a8067068e041c15a8b9317060a643f083a314ae0e1c3f58d728fc32e4c5c1864b0bde1ece2f28a1a869722b447d837d1185041e0338b811ace07346e58d14820b0b345c382c305821ecc5bf8105020e0eb41a3834a8f672e1c1bd8d510fbe1ecc45688fb06fa230c1a383ac8f67192c3d947df970e192c20387b3851608945c2466b930a2732203ca0d1159041e16082c306f60b34106810507420eb41a38359020d0dee325808b010e0a343d9434b8c9206740d081b516ca2e4418d89b7135a147c4d8410785862e0c1668b8705320b040838cb10d921e3c36f80d70595041e1a582c3059a2e1c160864b07060c6c47d881f020d0d2e16182cd170e0b0432588ad0fbe25c418d810796ca04cc01882631ba504165bf806705862e0c1668b8705320b04324864b06f6287450388ad0fc61f844e6837f12e232c45c286d10d9a0d041a587450efe2474420866b0db2095c5c08263006a071c0e78291030a02745a8842313de041c0828b8d080e00621bdc2cd11d62dfc1618b83170e0b041bd80cb01a636dc58d437b930a0c5c03382990fda0df41bd882319621b4436487450f1e1a6436f82cf0bc6351c41080aa9a8f112c2ee8453172532c60338cb08fdb019c3f682cb0dc61dfc3668cb19a2a084c6b18b8091d72dfc5c3860d0c062d9419e831b130a25c2166cdb1059a067c1cd42cd85860b044758b83059a2dfc14b80670dca34f404382c71b620e846a48cb101b6067c1cf80c9062e11945c6808501ae351c1658b810dc6098c3bf81c70d9a084a166c6e51a7a021c6d88d51059923d6112828a91d736c430686030112343c6e781a511d623d4018833904c60b345e547dd874a2e12161c2c11a220b0c30686030fba2e1c6e882e1130a090c6e24dd18fba2e1c161860d0c0623ec1be83831186225c1a38dc5845e0cd2506c8fb0706225a4c2c98506f20e0c52b4985936e0df44c247dd8486343c161860d0c060cdc3ee82e111f6283444b47dd8c1a180c19b82c30fba261452b8a0d87062f623eec60d0c060cdc1618bd906fa0de44db42c38c1a180c50e88ad05c2273468882e91a1e090c19b8dde85830b0c68882c085870b041b782c305d3090c5c242db86fe25c2161ca1d0c1a180c6878243066e25c41618ddd13990b0e3ef87e30c92281c50e864d0c960b6c17582e90336286c0bf80c9037a283428f8be108c6111423789ee85830dbc50e860d0c0637646e88d0f1bc20b045e687dd058627323eec2651b8e2eec6878b6d179a37841a389711b8a0c6c1128ba88583378416089cd069e0dd448e42c19bc2343c50e860d0c060b04161c37f12e208cc19e42c185860b041328dc71a1e1f843ee8b71177e3754133826b175e2e745a281cd0476060c12c8b2716b61b646d9813f0efe19fc03a4de19a1e28743068603075a0cdc4e68ddf92e237761bf8bd89ba32e145c1836f1bb22e1c50e86491bba030c0638dd116fa099c5c082b51726194c5c885331bbe286c16281bd1399377e32585ee9ba30dbc6ec8b831bba1f8c132822504762c6c0698dd116fe031c5c38b8305321f843ee8a1d17020af40e682590db21b5c3bf87910d9a1b8468a88fd06fe158c16985e30bb137761b787e304ca097c5c08267047a2df26edc5e30bb537666d88dd911fe2e126eccdb104ca346c0d28cef11ea2f2a6ebc62b0a42196233bc677058d3756112822b173a099c5e64dc78112371a6e8c1cf04c1373e6d88dcd834a0e7a6e3c26104be00c40618cfa9b8b092c1d5817f0cda2d041378b989a1f068c6874db3807600f45a2818316b536c615d8d53855a0b1a677c1a51a1e183430182bf058e0aec47a839f067205fc114866c8f2b1e5c3ca8cee8d3f1a7c3c8867c997b2e042d28b8c960732f458d46e5857e0b1c15d8d531a362c0c16682bf058e0aec3068603062e0ce40d4839b07421b942348d998af21782372cd8701ae1b926c3c295052e2e9a372cd931a1e0b2c371877f0d9a1b946c38d151759361e6c98ba70426))) (q (q (ReplayFast.packedGroup 6 0x2ef45cb8225007e0b2c03a866d027e369e0c28b548017066c05e88f51ace06341b28105049e002a682c19b017a23d46b3818d00c62f240d08c011a0a02ac348878f0dbe37446c5c267059526ae031819b017a23e447a8d49074626aa6c2c64908be11740d086ae935723d46b3818d03422e1c5f5819d13562dc405580eb0d261e4435b8d4f09e205ca6a7c18d135602ac34a877f0e1619245f48d4f19c20c5c5f38d73897e0d9a6b1cdad17f211545fe4d518d2202aa6a4cdd905322efa05ec19d0179347e0e6838c96e7192422b845b1b09293e2bc8bce9357192422b845b17d233845f3498b85c6097a37ac6f5054a0a9c5d746f597720a8c5f646af9b162fea2e7c361141506d62b688fc836715b41fa41238b4a281a05ec1a10246066c0c680c3016e018c5b28b6916f202040d98d49036a2dac13180350b9e2dec15280bd071a034c0668d5116d902f606280bd0ac615b41fe8b748b9f048c0cd8b6503422de405b80c5018606d45b58b6904be35240d98081031a018c2f085dd0ac603541c6829705c62db21c6cd1f042906d609181a116f235245b481b303362d94040818d018a030c031829d036a2dec2f08563042a1b443a286991bf506d60918b69053a06845bc8d4903362d9432481b516ee13c410ec5a51b4d06d60d9819b16ca02040c680c5016e018c3248ce1084a2dd41d783bd0ada2dcc02083f50e121c2c3c8877f0cbe1a5400c80ab01d203345a78185166d06ce06180b7038e07341318b6a824718343018123036635cc10e837706360cf452785cf03420c6c6b180eb06360a8c06280c3016e018c4b08365036a085c1098563038e17841318bc90ca606bc4c541b5831a192436886cd0e8a1dfc35786f502620e34290852512fe06d44d54d6397c22f541d58def12bd173e0d98d73043a0c6c091860d0c060ddc19e8a4f0546018c0698deb1ac606846008081054637cc5e3836512ee173c4b84df3831a031406180b70c92098c12f803504ca1094686845917f5358e03182a30636034c6f58a4f0102066c0c680c3016e25846f9865308be358a6f9cd0719b6099412f4deb818a030c2f085dd0ac6178c658cdf5042d293e151819b031a031406180b71bd632c436486cd0f1e1dfc36f86f5071a194c5c985dd0bc638045c180d305a508760cd8df7170e06cc10e8123018606846f98d7300c637e40d78a4f17da38046a380d31bfd380606280c31361293e5ec819b170e020410e8123031a117c52782431a8d293e152806301a602ac34886950f1e1dfc36f86cd05a608542f185bf0ac6293a6ffc297018a030c2f085dd0ac6178c10a8df599ba0b4a6b9c1230336030c6b981a11bea205c5c34df58186048c6b98df30366031405b8df71bf237fc14b829d054a37d46a34dff843a03ac0318e01042a1b443a2870f1c062fa42788dfe9c07031405b864919c210945f383af097e116c1fc4e01818a030c05e85630bc22fb42b6840117cd37fe040818d0d7a05ca6fec7930ef71dec2fe4df9843a03ac040818d00c619246fc82130da21d1434c86af026212fc5f38ce117d2115c6fdc0d5015537e606280c3016e0a5c14e82a5179a37d65df8bed1bea097a6fbc1230186205a6fac2e30bb937ce40b8bea9ae706cc091860d0c060ddc19e8d728b9f063406280c31be6085c36887450d3202ac2e78d31180137ce06280c30ac617242f08c009be3090c5f04def81020a8c06180b700c60d945e3826304be28340e382651696084c066803b0f9702443e586d09bdb07341b2826504a537ae0d08b909ae70c6c522c96106fa26820d9c1230336031406180b70c9218343018b7f102e068419e8baf176e06cc42184f1176633842128bb1006a12fc1318ba706ca259c1bf8a00908719246b9837906fe282a0d9c1a1176e159c0618123102e2ebc3068603067a066c5bf8081031a031405b80630c9206cc5dc85dd0bc6210c5d3826304be00d41328425176613c44bf82e51752034c14c82d092ff19244bf8a4507062712421c1a1176e030c0918817175e066c5bf864906ca06bc4e989c50a4a270a0d9c1a1176e030c0918817175e1834301833d03362dfc3298deb174e0d944bb89d30366210c0948a009bd706845db80c30246205c5d78653054e159c0cd8b7f0102063406280b700c61924131825f006a09942128bb309e229145d683ab1752034c6864de380c6378a6f4c6690dc5087606180b7038e073410e4de780c601ea6f2c5390a59378e01f80749bc3158c2f04ddf979209e45d24ddd80c6356a6ecc29f052a2f3236ac0630da9162e2c585e09bab00ec01e8b3d03062d4a2b3c6490acd374e1538bc8972f23d45de8225172d353e06280c3017a02dc3248be919c210945f38035075e12fc6a782229ba32e941128be29b9f03140618dcb8af61782447c0631b061d1436882130026001c4474d8380c61a0c3578d829b8b117c6824d799af2085a6b9c649135e0df44b44d6381560e3434b87690ded35465068b369a93192422b845b16ee33845ba4d47979a0c6c5b64d39855a373236ec7450db92e665cc8bbb011634e268bc0f11a11336e66d8b9284f3073c13c4d0980da06ac09a4cdb86ca2f22380c77f0e012d4637c8710941b021c13d825e936f0abc4d8c5eb0bb926b63a286bc930b36f4055495b86ca24760558d1702e123ee5dd83651799) (ReplayFast.packedGroup 6 0x3540118bfd1b8a064c040800b00c6030423683ef02de2f1415080ab0d2a1a5c3bf87690d9a1bdc47f8e0d073e0c5c5f88bb306462f725f8c0631a2923fe2788bfd0c960d94329838f11fe08bc2f748ff943e17941178bd0871f0d940c982a10ca60e3c18b84f117660c6c7088bdd02a604e20b7c0c10176008c2788bfd1b8a064c040800b00c61ce41318bb30062071c0e782a5174202ac01f86910d2a1e3c3bf867b0d9a01d4109813d062e04cc1cf8e1106362fa2011c64902de008c0468ce108ca10842128bf7084e0ebc1de8bf10082020403180d5089e23fc14982bb17d6064470348ff889e03542ee85e10bc6158c23a8cc102d5008e0b78bfb0102018c06a844d0046031c14982af05720aec15a8bd5176e2fac5e381cd032223fa717c5d90bc609a45804023804634c2716c2d319ba3452714c44d00c60ed41fa416b80c60fd2011c16f17f602ec05a846917ee0ed47168beb02d62f1c0118e291ad938ae68a86c91ad634763c785630dbe34742ed402380160e6c0b78bfb076a113406a80230102018c71783f50ac6176c2f18e2b052a2f54718c3a517c138ae22680ab0d221a4c3c787910e3e1b5c7154e2f97f6113406a808100c61c2c3bf869501560a5452acd1117a905ae005839f062e0e6c06a808100c61ce41318bb7038e073c5d1803f00f219ec3c7865b003205ac52a4e2d82de11a45fb83b5016a02ec22680d50046020403181911c3a2f1c14f80ab0d221a4c34a878f0f221dfc38f86d70e160fd42b185db0bc638ae23a8427081210a4215825717e22d2c6ddc2651b753876031873904c62edc0e782a31c0a2e8a6cac0d3019a2d0216fc26904a505be0b782bb0526031c05c84f10c920b7c7068be9123b10842128427075e387216fc16f05720abc14980c7017213c40c980810c920b7c48e8ce10842109421383af1b2a158c2ec85e30326020403180d508a2388e05586910f1e387e38f84749b2b064c040806301aa114470e8d1f176124760318bd11766035422881cd11ff02ac1c686910ac61e3c2ec86df0bc609a416742df82de0ad405f84f1032623fa0b7cd3102de0b7c27881930102002c225846908ca2fd45f48e23073e384406a831701d612fc1b382951a222f4216fc4f1032602040058649123a17742f08d95011a10847128425084e2efc57d8029075e0e6c16f8e1d177615ec6c34d9580162fa45e2839b01aa1144045873904be2ecc1728aeb17a12476040800b0176112c2328be9178a0e6c06a873904be2ecc57582e117a105be70f816f053e38ac0c980230102018c70880eb01aa114448e416f89e2064c040864902de3654046846500521092715c06d0046365414f808101aa064c031845101561a4c3c886b70d221e3c33d806d001605c407280051c3701dc6e7c13d02691c9603187249b2b13c40c9808102de389447fce1b15f505be2288e18804705b40b7802311fe0aec6ca8bea91ff36545f588ff17c134762f182d28047008c04086491b9e02342328421084a109c1d78e2b05260aec68e8e0c9c57373c70fc4651a61373e01184f117d20aec47f8bdc804713c432483651c3e009c0118029017e03041318dce9c5335845f04a55810211347148bc7053a2952714c44d0102022c12f8aeb05c22f526cac08106ca2f1c0458739056a38941318bb717f6071c0e782a3174600fc03180d5089a0e3405585630d2617843c884690cbe36545fb4e2397d20aec7114cf599ea02aa713c0db0191388e6b08bdc9c3f13c40b6808106ca387c705808b0e720ad413181c71c46389604582b504c600d432484650849388e0318bf5176611a406a845105461784710c5630719387e1b2816d1c37116c278808100161934324864b1c3202342328421084a109c01a83af077a112470d8e1c9c33018c5e2808b0e720ad406a8e189c3b020468ec0d51a39386e14982990192098c06e8bba9c33098c5d981cf05462e84702c0ab007e3812005c0d50015385e60084bf16f538563248bbf16d62f1c5e484bf0ca62b9a709cd4d17791a6e34d80aa9c232de42788b769c1f1dfc3314deb9ba637aa681c6491a0538363248be717d633842788be89c172bec2788bc69bd72efc1508bec8e5710946f583bd17c914ae6b386490a56282c0bb80eb0e5514ae66d836516d62f1c32984bf0a55382625484e49c0f02ac702c6910f1e19ec03c4e03884e10826ffc13f00ed37e62138472817b04fc096400b817a08bc0054df780c600e403c4df5897e2dda6f9c105197a2e4a6f7c5a50829374e14f8dd29bd71a443c7867b00c6374602080789b9f10945e24dad9bca11e26d1cd4d17c1362e33487229b0b16946a7c259002605c2682c29f06ca005400b8177081a0962005c00b017a08cc5e54b97897e194c500400b817a373c00549ab80c6368a005c19b017a23d46b3818d00c623e46a4800b03422e1c5f68bbf17d606745cb8b71015603ac3498d4f0f2213c435b836302ed002e4d580bd11ea23e46a48d0500162e5e22c8d848017068405e88f911ea35244d58d050336359c0c6806301561a443c786df0016194c5e38be1044a362c5d1400b833602f447a8d6711f235240c6806301561a5c3b486f7033a26ac1c5800b16d60d945b2400b833602f447a8d6711f235240c6806301561a5c3b486f713560e2c348878f0dbe19ec0ce8d050016)) (q (ReplayFast.packedGroup 6 0x2f145d38ddf19ee2f0a6efc56d1c51367e011838b0016367c6d1cdc11ac5367e5e4808b0e720ddc37a81910102018c05586910f1e19ec6ccc08b0016018c3248079007600fc29b8b4d174a031c6cf4d8f8d2a1dfc36686910f1e19ec5e4808b0e722ee41bb86f50016018c6ef82a90392378c1318213027a009c0188317063604cc5bd4d53889e11345fa4d4f85320a8c5d44d19856a36623edc06317622f0c04582b51b1d0e2e324800b07151b26324838b88d614da15ec0eb02df0c6c1b340238c92008c0b782bd19c22fdc1c580d50fb62fac3648d191ad91b2660086c9054211740408063039a26ae2b6838c8fb70354040819106ca3004150864919c22fdc22e87db17aa26ac52ac64b0bca17bc50f85c914351f6e3248ce118022fdc22e82a100c602ac348878f0cf61a543bf870b0d9a08bc60082a117ee117400580630c12180c5db858f039a15b410c87db07ea0c5c18d800916f201dc09e81388717008c0b78c010c920af46708bf708ba02340408bc70e722edc152856d01aa0e2c5f581910c9233844d58bf6857b05bc15e80d31be22f52506c56d142917561548a0c857b05bc5fd82bd0baa2faa364cbb71b4623e22eac02302de0b1c00582ad1c620e6a1c5c00b00c6022c39c82b31a362edc131839f0736099415281c7062e0e8410986c90f1e1b7c1658a54857b008c0b78c0108b202040318191054e02ac34987910d6e1b5c15e88f5178e16941b28d4e857b008c0b78c0108b202040c88063054e02ac34987910dae2edc15e8bc70b4a0d940e68258857b05bc0118c0108b202040c88063054e02ac15e8bd50bca0a9c05586910f1e1b7c1d182d2857b022c348878f0d0e05bc04082a9141a097c5a58265036b00ec048416f81aa0e2c011816f036a0af448e82a11b8a064c040806301561a4434a86990f1e1dfc3a2871f0e161dac6a988f9179a38341c7c38f0bca28042ea4d53804637140408193071605bc0da82bd123a0a8403180ab0d2a1dfc38586910f1e1c7c15583630c92338471a8a1d1c72280604680630c921f9c2df8a008fcf023403186490fcd280623c84750a3a109c1f983af08450af60c9808106ca035414f8dc500c602ac34886950f1e1dfc38f870b045e0af43298a1d0c9233840468dc500c6192c2f78a1f0b7e17945e787e782d60fdc1d7851d05bb37e421142bd84662f8a0dac0d5004605bc1c581b5057a023432480c7084a0ebc1498dc50326020403180ab0d2a1dfc3858d53004624740318e0d03662eba15ec64919c2092c1bb8365057a180c304858f0fce194c50c8a1d0b7e0b7450f41b581aa0e2c0118a010c9205bc6708e371c7637140408193123a0a8403180ab0d2a1dfc36681b5058e2eba71dc2c717cd38de0118dc50102064c1c58a01123a0a8403180ab0d2a1dfc38586910f1e1c7c301864902de3384304858f1c6a0d8c50c8e371c7334445f34e378ada34445d74e358c923384005838f1c672f9c1cd83a517b537460058bc1975e2f041cd4bed862e0e7a500c02302de0e2c0c9808106ca0a7c5f680d51b8a018c05586910f1e1c7c5004dab877a03742244a018ca6180c3248ce10c12163c50c8dc5143a16fc500847897db03545dc81cd053e19240468dc500c602ac34886930f1e1e4433d86d704a61f9c5eb8bf304d60ef45a6843708450e3e031838e8fcf090c5f1438f811a1924292851f07e611cc1d7842708450e2e011838b071e23d471a8bbe871f008c1c5891d1b8a064c040838f0fce0a4c15982a91c1a2ebc5e6856d01a626aa3f3c38f00460e2c48e816f001603543f386f505360a941cd8ba917830e945d647e78c92023413180350846109c12f826519c237140c980810fcd247617a8bec871f0e2c324816f19c2008c6e281930102018c5e48ba7177e0a9448e80d51b560e3a48ec02317922e9c1528e0b02de023432480c712390e3e355800b073e0c5c6ac8b6b1ac22ef21c5c16f011a008c6e281930102018c324838b018e0a4c21283bd071e23d41558bc1177601040698e06871f05bc04686490716031c2128035071e0984324816f011a10941de8dd10841280628e8a009ba319343258cc1813a11225f9c0631ba22fca1c7c023071e2f221c5c02301aa0e2c47fc8f51792194c3258361045e17bc6608bba8717008c1bb86f50c9205bc670808d1b8a064c040806301561a443c7868707160e3c12f8263006a23fc2114d378076025247fc42704ca1f9e03180ab0d221e3c3438097013a2cf45a386f78ada26aa1c7c6530046180c324816f19c218242c78e0b174e15b41b08a1887170234040800b0c922f2412f826304ca00d40e78423174a109c69b803f012a2d320b7c02309e237140c980810016018c06a816f052602ac34b87690dee0e2c5e2838f1b622fa21c7c0bf09e22ff432583650ca60e3c1558e32871f13c41c78bfc87172ff432582b305522fa42f78bd10ca617941b08a1e82df13c406a802317fa37140c980810016018c0b788ff178a0a8405586930d2a1a5c3c8877f0ed21b5c36686f7071601bc3f38be91c6b344447c47e797fa192c1b286530fce03240718e338bde2f44660c5e5143d0e2e150800b17660e2c5f4839f062e2fc21c5cbb3039a0a840c9808106ca194c1298373071523fe031808b0e72098c5d98027006a071c152838d0ac60ff42e5416f89e2) (ReplayFast.packedGroup 6 0x4ec09a815306690fc634a877f0e161a4c3c887150c060fbc304858f089e008c04083f102d637442e5856d081e384e6f7842b174e175459e4dd1804619246c78dcb86ca276a1f8c649076a0fc45fd8bfd1a9b194c57b47df87de0fcc1fb83af076a29542e58bfc85bb113c1f780230102018c32486090c060b745f58baf03261f7c48e86f50b1e15b40558af715e61a4434a85c10f1e1dfc38f870b08f214841fb47df818e113c011808100c611945f483b50fbe17ac71447df8e121c2c3c8877f0e2a1a5420780ab08560a74388cb450baa2efa16ec44f07de0204005806303221c4437a846d01561a4434a878f0efe19ec38f870b1a9a372c16e813d029601dc004803d02d62d8c2b68b5285bb030405d8649026a1f7c019853905b9372e040819100c602ac34b87690e861a4c3c886b7018e02ec01181690a56385c70e8263097e071c4d58b689a9b1a543bf870b0d261e4435b8191089e008c040806307e62ed600a81728e23064406380c10176113c040800b00c61c446a680ab053e0a8c5db8ba7097e12dc1318b69176a00c40aa81348fbf02d4060860d0c0604e40e283ab06691c462328191018e02ec227808100c63644055829f054638645d383b50baa097c1f98b3d04ca1c4421587df1a6d364603186930d2a1e443bf86b70e1632c41f94d4d88ca031c22786930d2a1e443bf86b70e1632c40b585eb8ac617ac2ed4cb18322008c0408015076a05dc1b28e18804703540114a4f815635ec09641b58016018c15d839b073e17742f083a1062e178c2b18579149e32c45d840238046192400581b50a6d34ae05586910d2a1e3c3bf867b0e16372c1f94bed865a0e7a52ac64904af023421241b584ae008c233846b036a2f9c163800b018e095c01184671c6606d612b802308d62474231864b036a29542f78bed11f22fa45e685a50bca0d8c50d4bed804611ac3258a550bde095c48e81b50542118c233844b010205a403186090c06163c5f685a5178202ac0b68df9143a170c50d4bed80c62f442e58d9097831a543bf870b0d221e3c38f86491c5215b46958ba894ab095c011846314aa2f045f48d4d17b92f065e08257004611ac48e81b50b4a278a5e0c3630369295612b8023036a118c063800b14aa2f045f4839b074a2f725e0c02308d6180c23386090b1e095c48e80c70016169450a856d1781295612b802308d624740da82a108c6112c06380810016018c0b680ab0d2a1dfc38586cd1ba207342b68e2904322fb45f441b5804611ac12b81b514aa23d447c8bbe94ab008c235864b036a17bc12b891d08ce112c0b486090c06163c4f88b3b02da37e42b68a55175137e66dc8a1696772cec6d2c29b054a2ea24f8c06300e62eec5d3856d1b4906d612b81b511ea384c5df41b584ae008c235891d08c6119c06380bb00161824301858f036a37e44f88e310baa34445df4e3184ae34445a249f18c9a192c047842b088a27c26fccbc50b962fa412f8db907360b9450b49f193de27c42e489ec836b095c011844b018e0204005816d1bf237dc0da85d5177e0e6c1d28bbc836b095c011846b123a112c59f81b5167937e612b802308d62474231844b178a2ecc0dac2a5036937de01d842b01261a243c887211b3d095e06a8256973f0c6c2d2897095e301bc15580c884af1924011800b1a6a095a392c08d0c9210941de80290842192c15580c901ba330a12bc0230016192412b844b0a6d162e15c858a84af2e7c14f81910046020400580630c9202ac34987910d6e1b5c392825715e233dc5fa49b1855626c26f8c0631c410af60c8808105793616233846b17f11c965cf829f0102064403180ab0d261e4435b86d704ae2bc46c286910f1e19ec1b2872504a608bc1348bd09bcb018c6e5c00900f1361612b83ef173e0a7c040819100c602ac34987910dae1adc5788bb31a3f172c68f4af186ca0a7c0c880811b09095e0118af104ae2ff46d1c46b169b0ae46e54af1969a2e7c14f80810322018c05586930f221b5c1b28da317662f440e68af104a52d365cf829f0102064403180ab0d221e3c38f8023001619246f282ab04ae2ff423585dd0a66178c29c847884af2e7c14f80810322018c05586930f221b5c348878f0e3e19ec1b28023001619246cf8427081210ac6fb87e304ae14dc13280b508d6027c5a64de58046368c5fe8ddf88d626da6d1cb9f053e02040c8806301561a4c3c886d70d221e3c38f83650046002c3248d9f0812096429b81cd08d62ee26cfc6491bca11ca5cfc023173e19240058d34973f008c005838b1b46367c15381910046020403180ab0d221e3c38f8b9f1b5b23d4324822f177634ae2f28dac9a47002c6914b9f9b3e0a9c0c880231bbe06d46f880230322020415380630156002c3248d2b0116002c324825f04c609940e381cf19ee1a443c786df0d820a9c5e78b9f007e079c1b882ca9be30a9c0c88b3b8102018c055800b0c922cec695808b0d221e3c33d806304c6073c5ca803f00f12cee0458063001619242b68537018e098c0e3838c836b022c04080630156008c00582a904f2175412f826304ca071c0da8dc10d221e3c3438081173e2d1c01f8090836b020403180ab0d221e3c34381b5007e26ac0488b3c9357018c4d541b58d221e3c3438081036a2cea6efc2a70102064403180ab0d2a1dfc385800b0c92)))) (q (q (q (ReplayFast.packedGroup 6 0x10542b185db161e178c12784790a7223fa33fc0c700c62f441da83f3179612fc6b08b6c829f031c005821d07360e8423280bb00520204031872b04c6097c01881c7039e099468e814f052e2ecc5ca803f00f219ec33f878f0efe1c1c3718e2905aa2f4e2b18dda829f031c06080290102002c0318bd117320ed401f80790cf61e3c383865b07e6006425f84b701d22db45e98b57029e04d268ec0c70176002c1cd83a10e56097c132806301561a543bf86cd1a1a2f9600580c7073e0c5c05d8d9717511cae0318bbb174e0a5c0558b471a3a1a4210ec46b018e02ec01180810c9208745f58e1d0e55087623280c7017600a4040806317ca087413181cf1b762ebc5e68b9d052e38126ddc0290046020403186491a9e36460558691196236443c785630e3e176c2f184791b4f148454b4be588ca02d406380bb005202040318dd901561a44658878f0ac61c7c2ed85e308f211d46f6842717d22f34215842916022d146dd8be4843b00a4040806317762efc14c80ab0d221e3c33d8079007600f46d38b3e8053002c014821d0e4b112c324844f08a611344c58d030a66162c3928bf48a5719241b286531415087600586490a56087468883858a6e384a10ecd110a5600a40058385043a2d346e58beb1b822f9a6e5c8f50046002c32489b18a6e048e3248bf7178e3004670836502462fea10ec029070a23d40118649136237bc10e49b18a5626c401443858a560e1401488f51a462fac01186490e57372c5e343858a5600a447a80230102018c32483851bd602ac34987910e2a37bc5df891d1bca2fa4046872a9bdf14ac01482ab11ea01bc01181690016192407180c90fae204c3298cda870b14ac01482ab00de008c005864d0c92192c1c280e30192021c0468b45088a2fa4402c42b10090e1601482ab0a5617842b1806f0046020400580630c92038c064808d0fae204c6588385015514ae688852a97b711a45ed4de5876a37ba6c7c3f3002a0ed40988b7691ff19245058a030a4227e2295c52b11fe0644709846717cd23fe295802911ea379401186491b1e08765df8be7123a338410e8be88b9f19242e7452b805214ac0c88e188a5700a447a8de51bd6008c0408063015623fc34987910e2a363c5f5891d08c62fa41da852a9b1f00a447a8de51bd6020403180ab0d261e4435b86910f1e19ec47f80231b1e0d946d6c177000a01e26c7c8f5178e1a443c7871f1b5a363a47fcde5005223fc70cc22b17b123fe01186491b9623fc0144de5805223d4011808100c611ac2348e131bca2f9c5e18365053e02ac34987910d6e05d2709c19103262faa6f2c08100c6384c0558de51c320a7c5ec4e19805223d46f28bbc9c273794232846b00520aac47a869119621e3c2b1871f0bb6178c23c8be108ca2ef45ec8ded804619246c883650a42282a6f2c22b005132c634a877f0e161a4c3c886b71c5205ac6588be8805334440144d799af202aa16ec29d1a2900a601482dd0896348a16ec2dd175e00a400586490a6e008c040846708d6118c5f3891d17d215b41da8e290a56367e3848bb58f221c5216ec2dd0896113c229844d136e340a16ec0290016192416e85369023022c15480c88fbf023421043f180c61f7a16ec1910052008c040806308ce11ac23186f501561a44349878f0f221c7c38a82dd17622ecc5dc83b51c26367a16ec0810322018c05586930f221c5436b86910f1e19ec301846b0c12119c2c784630182008c1f88bf505ba1bde6f2840e87e302040c8806301561a4c3c886b70d221e3c33d8023001619241f8836502ee2814072800501d615b403b8dcf16f50fc6040819100c602ac37b8d8e8053008c04080630c9200a41f8898b10222fac5d78be7032601c46708be9136e1bd448e80ab0d261e4438a8bb50a55262e3248451089a1aba408c3f10052008c00589b70dea262c4084dd18552341607180c8931702040c88063131602aa5dac3af002e38841fe498b8d261e4435b8191004602044c58bef0c92338434987910e2a008c0408d8f1a0a3742408c6490c12180c5fb8bf90b1e194c57b8a0b15fa20442df836515fe2f0c15482e6968f018c05586910f1e19ec03c800707190b9e045825f05ce03221f8c02900460204031864908960fc45f58be7032633842348be90dea247405586930f221adc38a8bb50a5737bc2078bbf085617545a243f1889600a4011808100c606441f886f501562d1c2954dd197f62f1c20785d508562d2a2e7c6530b9d2d1e3248ce10d261e4438a8023131637445a38d058ca62a5a5a3c1910896031c05d802301022d1a5f7c36502e92d1e70e8bfb1bde2f1a4c5c6910f1e19ec6f2452b818e02ec01186490c12180c5fb8bf90b1e194c5058afd15ee0d942df8bc313162bfa1f8c1910896031c05d808108ca11a45fa8bb1054602ac34886930f1e1e4434386b70dae1c5416e840f001234145e185d504be2d1c132809485bb0a8c05a80bb0102109c214842b17de2d1c2ea805b178637b404f40298046020403186490c12180c1f7844f05ba26dc37a858f00522fac5d7891d032615b40558af715e61a4434a85c10f1e1dfc38f870b08f214843ef402985ba26dc37a844f004602040b4800b00c619243068603032202ac34986950d2e1e443bf87690d6e1c2c3a187df01c60fc40468425005200cc06482a90a56) (ReplayFast.packedGroup 6 0x20403180ab0d261e4435b86910f1e19ec014864b017e17bc03d802302d2048c0a7817599b627c20a7c6490bca194c57f40ef8c12180c5fc858f172903b6014864b017e17bc03d80230c922f345e78bd70e0e33845e880ef1a462f5432980ed0322020403182a701561a643a2876b0d2e1da43a186930f221c54348878f0cf6008c32985290bae11bc37b40ef8052022c39c8ba9054e0644011808100c61924063846704c62f540e38653071a03b657e85bf15fd02fe03d800b017e0aec1cf80ed169a0c8c5ed40ed805203b407781b51b0e0a5c68c8bb081df002c15d839f062e0204031846b08d22ec45fb829703262bac0558a53178503b65e784691a32162c0da872b177502fe03d80290046020403180bf01da23d45a68d4908d611a47098be7178602ac1b286930f221adc36b817700260b7a076c07b017e002c324814f070a01ec05f814f00460204031864901da2f9c5d78ce11a320a5c5f48bbf015607343498df10f2217842ec86b70e2a02e405985e3160209941358267168a2e7402c809f084e104c127817481db01ec05f85bd004602040318649053202ac34987910d6e0bd41b28a07141605dc00980ef01da169c50285490c5215bc6fe87588b4f15e46f88bb085eb0204031807b017e0a6405586950efe1b340a786b1056a34642f085630fb5053e011808100c602ec063846b08d2384c5d88be7054602ac34886950f1e1dfc36f86cd029e158c2ed85e316020b4c132884304be0c5c68a8bc2829f2ec403188fd0fb502fe2de8029004602040318649179a2f3c0c88ce108d234645e8858b177623ec5d48d4f039a281c5058df10156169c50286930c521e442b786b70eb205dc3c980ef01da1dea03dc0290046192430486030c960fbc05f85ef00f623e417a858f172a2bd45d4856d1b7e2bca03dc14f001619241c280bf00f623d46f580230052192c2f78707029e0204031864901561a44349878f0f221c7c38a8b3b123a2efc2f28de5101a11d47018be8967702fc03d88f51bd6020403180ab0d261e4435b86910f1e1c7c33d80230052192c2f78707029e002c59d836513e12cee3248bc90bca2bfc23c86530a7214cc5e3407b8052192c05f85ef029e0fbc011808100c6182430186f50b1e01ec0558191123a2e545e6407b87de180c304858f0dea192c2f7800b0c921a4434a878f0efe19ec38586cd07e214dc59d8b951c2e01b403d4b958bca2bd203dc00b00c62ee470b807900f6001c09e8213062e04e259dc3ef0c0618242c78649179a2ea45eb8bd50cff194c2b68af6817f053c01186490b7a02fc1bb82bb0bba17842ca8a97195a2a5205fc14f169a002c3248385029e00a4040800b00c619fc6ec80ab0d221a4c34a878f0f221dfc33d86b70e161b344f88365175e2d1c68a807900f6158c18b8009027a17841f980bf025204e45b8467f805219fc59d8d4f052e2eba59dc67f029e020403180ab0d62389415a8de119611ac6040806301561a543bf86cd0d261e4435b86910f1e1b7c33d8023174e2efc5a380790ac6001400385d902ee084c2f1837905a519fe0148bcd1776389415a838b1b762f520a7c02900461924325814f11ea19fc47c85ef0e0e1ac40c88e13123a2efc23185e515cb2fa42d28af88d63008c014814f11ea19fc47c8deb0102018c05586910d261a543c787910efe19ec35b870b0d620d8c4f8c0230102018c6d647078c9223ec5eb8a071416170450446b18c9617bc3248bbf17762f242f28aff15f2194c2e48bc71c52118c5e2467f829e031c005846b0cfe384c5f68d6c8cff1194235814f11ea031c01480230016018c324867f07360e7c1d0831706460cb43588707052a26ac572825113f11c1e014808100c602ac34a877f0e161aac6c789ab17c21c1c6fa49ab97aa12fc5b646b187de2f1c5e28b6b076a356425f86b116a20fca33fc46508d6031c01480230102018c33f8dd901561a443498cb10f1e1e442b1871f0d6e176c2f1847913562fbc5f549ab8d2a1dfc385802300c619246f68be9076a369c1f9467f88ca11ac0a788f5018e00a4011808100c619245df8bc717760a646c8414f87de00a401186090c06192c0a785ef0b1e26ac33f8191123a2bd42f289f117992bd63248aff15f2172457a49f180c62ea45f2856d1ad519fe014814f058e00a40a789ab0cfe092c040806301560fbc30186090b1e192c2f78b3b13e22edc5d78bb908c60d945e085cb1bf12cee12580291356008c4f88baf0a562ee24f8c08100c602ac34987910d6e1a443c7867b004605a45a380790ada001448e8cdb02ed26ae37a8da505e919fe3258029018e02ec0b4814f1356097c13181cf052200d41f7808100c602ac348878f0cf61c7c33f89f108da2cec6cc49f18c92108c213843708ea17945f949ab87de180c304858f0c9617bc4f88bc88cff2ea45cc8bd7039226aa0a7c0c70052002c031846b029e02a40c98e13176e2f541cd839f07420c5c10e8e2b178d087606380bb04c6097c0e382651a89053e23580c7005202040058063043a0e7c18b814f176e2f5414b80ab14a634720a7c029029e092c33f8d870e570a745d4467f829e002c063821d073e0c5c1cd83a108ca00a4040806301561a543bf870b0d9a19fc3838bf117651c1e040806301561a543bf870b0d261e4438a86910f1e1c7c01183b51c52)) (q (ReplayFast.packedGroup 6 0x2bec5d88b7516ba020c18d813f1aed23ee2258005020a018c039808301561a543bf86ab104a16945d98b770ba22d7a412c06316f62d8c2e88bb880e7112c06380bb00c601cc2eb8ba716d6021418d80ab1af6209240cc0d50896031c05d8005020a018c3248b8b1726338465e8b8d04f2175412f808516fa2ce413280ab007e10ac6de8094901b035422580c70176018c17a85d70fcf2ddc5af87db81061ac601e813f1ab503b620686b1045e025e06380bb0c92002c0bd803104c603cc0728d0f000a04143068603067a025c23180ed0ef706545bd8b7702df16945b540ed9ba603542258005020a018c0b7872b010602ac34a877f0d5603b4031856d16f62d8c2e8c31b103105be1f786030c12163c06a844b018e02ec03182f517fa2ecc2eb8b7716be073404185d0812f343c3068603067a0fbc304858f018e02ec324800b02f600c41318dd301e6039401980d5089600140828063071611b421184270bd605bc70a808301561a443c786870e3e11d4239853911fe093c04b877b0b7e34b23bdc64915ee148457145eb800a0e2c1f786030c12163c6e9806318022f1c5db8b7916c2020c2b681cd0ba30c6c09f85d1136905be6e980d5000a041403185eb0e56020c05586910d2a1e3c3bf871f0e1611cc500851d16f605bc5dc472b979215b45d345eb87de180c304858f1ba6035403186f7010617aa37bcbc9174e2dac329831b13691ac6117800517260a9c1f780d50896041432486090c06163c5bf856d0dee32f42318b910d62353237bc00500c617546d78b388d6300145c98b7f0ada0fbc30186090b1e0a9c06a844b00c60e2c2368b910ca6206c2f5c0ab0d221a543c7877f0e3e1c2c3f3440d800a002c32482af01aa10345c3808902f600946828005059a2e1c3248089001605ec0798b5b027e36cc031844b08ca11ac2348be917d62f9c1da86b0881b10344db45a78c9a19243258089010e023459c8445100a2e32206c40d000a11ac1c58469089602ec06a82af00c619bc041829f01561a443c7867b0e551036002846b0716119422580bb081a0354157800b0c92169c2eb8b8d17f6020c14f8d0f02f62ddc07284bf15ce27e41c183668b4f169c47a800508d60e2c22580c101760354157800b00c619242f58d0f02f600c407280f30dee158c71482f50e1a0a7c3b48bc716d62d543568759897e02f237bc60d0c06088c11583368bd7169c47a800508d60e2c22580b5017603541578b81053e0e1417a8427085210ac2b18b891672176c02d82e3013d169e002846b0716119422580bb01aa0abc00586490b4e2ecc2eb8b8d17f60a8c04186f68b4f0014235838b089602ec157800b0c9217ac0bd803104c6169c14f873985462e9a2d3c0d5055e169a2f5c00508d60e2c22580d5055e2dfc15185a78bd60bd2206c0d5055e001400586490b4e2e1c044817b004a341400282cd170e1924044800b02f603cc5ad813f1b660414031844b08ca11ac2348be917d610345f34661811205ec0128d048b4f03544db800508d60e2c2348465089602ec330829f01060abc03180ab0d221a543c7877f0cf61aac2d3872b800a002c03186491716343c0bd8b7501e62d74392c03d1bfd169e002800b00c619242d38b8d17f6343c0bd8b7701ca03cc25f80bd16bd1c1e002846b0716119422580bb001619242d38b8d17f62ecc37bcd0f02f62ddc072831b1ae5198615780050016035433088f517021c9404486f701c62bc237bc0051702343c5b586490112002c0bd80f316aa04fc01e810500c6119423584690bae2f1c337840d881a1ac625f807707e61abe693867a8b9f00140058649170e2efc04485ce8cc326dc06a82af000a02ec232846b08d2198433785d707160a8c22582af0b4d19be002800b0c922e2c2e78bc28cc30014005864916fe173c5d345d7800a002c3248b8d178a173e6cd817a8b4f0014082840907090e2e0ca819916f2343c5c84385810a018c17a80ab0ac61a442ed878f0bc6387a17ac063010a19bc714400581aa001216fcbaf123a192430486030b1e2f9c2b68af2843b018c71641b5908625fa0bac6490d5d048e2258e251a32354a077c063043903b63308bb8817f022c05586910f1e1b7c6bc838d062e071c421826104ca0b2a03dc26104ca2c02002c005089e114c226898b0716340a014c365063625a2011c6491b11001601480bf058e00a432580bf0bde01ec011800b0c9203b4077800511ea06d4091814f1361048e05f800511ea37ac0408063004601ec014864b0bde03b40da819101561a4c3c886b70d221e3c33d816902e90016077800b0c920e1405f86f50102018c05586910f1e19ec03c808100c602ac34987910d6e008c002817281df03b4014864b017e17bc03d802301de23d46f581b50322048a0dac649123a2f9c5df85e519c22b92091c08100c602ac34987910d6e1a443c7867b11ea00a432580bf0bde01ec0118169036a119c09185cf02e906d63248bf9178617941b28a0881df03b4014864b017e17bc03d802301de119c7098649004601ec05f80290c9617bc07680ef19c21bd406380bb0102018c0da891d17d2179457c8b010b4a099412f8bbe836b008c03d80bf0052192c2f780ef08ce031c05d81b504c6097c0e3826505be2ee40a78bb685bf020403180ab0d2a1dfc36680231a1a084c18b8842836b) (ReplayFast.packedGroup 6 0x3046f1807516fa00e402081cf006e0eec5c440c1801601c46e740bd80e603b40028105018223d440c8d0f070a1dec40c86490112002c0bd80f31a1e374c1f78d6300c602f416487e717890b266e98063010a02ac348878f0cf600140828d0f0c920224005817b01e60bd46fb85a51a5902f640c86490112002c0bd80f301ca343c1f78d63000a041403182c9010a02ac34a877f0d5605bc16c85a51c2e02f45b142d980c62d543ac8bc682df05bc5bd42c980c62f145bb8b5f17f6020c09f84bf149d030603980ed0dea0304164809707e10b2607680730dea03043248089001605ec07980e50062343c1c283870a6e01cc37a80ed0182022468783850c92002c0bd803101ca03cc1c383ef1ac6018c33080ab0d2a1dfc35582c900e603b437a80c11a1e19843248089001605ec072860d0c060cf41c283ef1ac60b642b38dc704ca17aa330c60307de18242c7808517fa2ddc5fd85cb097e20222f5c3ef0c0618242c7806312fe3434580856d1b720de46bc456797a2351c5b689ab010a0d9a16cc0c10112343c1c28649001605ec01880e501e60e1c1f78d6300c60b6433785eb0106347a1c3c0c704c623ea060c3ef0c0618242c78d63000a192c5c98b83171a2dfc2b680c10bde37e42f28387161103062b68085000a2e0c0698063071a07245be823d170901ce0398b4d00e60fc4039800b0c9214dc076807301821b3c0448d0f00160e14324817b01e6203415a8d4f00c619845d38dd516d22d4c5db8083027e159c6ad466181da01cc06086cf0112343c00583850c9205ec01280f3101a0ad40198d4f0e0e10841fe8661039a020c03185631be223f422b86d116f22d843a2831b027e360a406cd4f0bc215e45d883f108432dd42108b5c8e0f2d542108b6a8d9f353c002800b0c922e345bf8537000a2e2c68c8b81039a02145c180d300c60e2c5c88b731be238ba060c073169a01cc0608d0f07e203b41c286490112002c0bd80f31a9e34c415a82d90d632ecc330cb7716be108618d813f111d0fc6002800b0c9214dc1c5438582fe365216cc3b508aa02146a786490112002c0bd80f301ca343c03180ab0d221a4c34a878f0f221dfc33d865f0d561b3416c838505932da45a982c901790e163248089001605ec07980e51a1e018c0e68019007a2d3c18d8d1485b31924044800b02f603cc6878b5516d60e145d340c180e600145c68b4d01da00145c1800b0c9214dc0028b7f1a620ad45c081cd08aa021414c80d3020a018c324838b01560e3434886950ac61e3c3bf85d90dbe1c7c36685e3059e0b4c109824f06fe11d42048a0a80e703b4002800b00c6192405d80c7089611ac23480d507160b64687817b006203cc131840d00e62fd45ba8b5d010a1ac2039c0ed018e02ec324800b05b205ec0188d0f018201cc2bd83f0881b37646a48bba87e31834301822304660cda17ac0d500c62d543928b6a80e7031c05d8649001603b416c817b0062098c07980e51a1e0014235838b01aa112c0318d4f00e6020c05586910f1e19ec17a8bb316ee2d7c1c2c13f0cc90bd61da844b01da353c002846b0716035403180c70176192400582d902f600c41318d0f01ca03cc039808301561a543bf870b0c1a180c19e8105101a1c1c1c283f30ac6210c0da842b13562c3c127817f037a23fc5a542d9800a11ac1c580d508d2112c05a80c70176002c0318b83171a2e445c58299010a0e1417a83b50156109c214842b0ac61a4434a8b891672176c3c7877f00b6027c2f1871f0e16099423c83f3161e14e429d84bf07422e3c5b281c502b22e12076c005020a002c0318649081a03b45c382cd123a02240bd8db3006603cc5ad813f05b2020c15085a517d21094225846301aa2fac0cb8d5a85b303b42e782a9177d03b6206800b0c9a192432580ed05b223d415586611032023421084251b562bc216cc0ed000a002c32483f105b202346708425171600cc0bd42d987e2103437a80ed0016192430686031036343c330833d0a6e0b62356c06316f62f245dc8195063634a441242d985521924044800b02f603cc0728d0f000a0414031838b0bd626c457d817517662ddc5af81cd0ca60c6c09f89770256093c35688990ed20b6436789b90b7e08624d8c6490112002c0bd80f301ca343c002810500c6021422c85a5174e2d545b5813f063604ac35687690d2e02ac066898b82fe2cfa2f5c00507161924044800b02f603cc0728d0f00c62f2460088250106371435687690d2e17ac055481b800a002c5c5881900e2022c6e843f181da002c32485370c06103430483ef0b1e1bd407680050016018c324838b07e21014046842500660ebc67d8b93172215ac22e865307ea206c385877f0d2a37ea4bfc6490112002c0bd80e51a1e00141c58b7b1c2e2ee418d83670bd7033469643f1881a0fbc6b1800507161bd407681050016018c324860d0c0603544bf80891a1e05ec330833d01ca03cc154866f0bd6020c05586950efe1c2c35583f1104a12fc6b4497f81aa0fbc6b1800517262dfc5c6856d05e919863248660903300146f946f781060d9a337c6030c120fbc2c78bc70e561bda076c22f000a03b4337838b081a1bd440c466f818e02ec0028105001636146e084630cde16945fa481981aa112c06380bb0016018c32488191a1e05ec01880e501e6098c47d840519c2))) (q (q (ReplayFast.packedGroup 6 0x282c0538a030a8205544788138814f14841f9409789e211a4235844b0176038c3268715014e054404b8be7076a103c213842b168a013c04f8cc705c215040e240a78d6e13c40028bef164d025e35b84f117dd01ee0028b2104822ef203ac075053e0a745d740758e722efa039cb1b04822e12011c245164d002e2788be0800b008c688800b000a025c011400b8046001447a8073029e05fc69e824d000a008c0a788f9001601cc04482b700de0e6c1cf81bb019211ac196807516da065c5ea40738046001400582b7073e0cb447a80751ade368c40c40058046002c324807b011a0014687817b006610940638816800b01ec046807300ea02840548023000a002c3248b7f1706029c5c082b307360e7c13183a1062e00d40778424814f01cc0028b8316fe01ec01182c700ea0284054802300160aec232839b073e17741d083170bc6087203dc07b00e6008c06082c6814b1da4351407b80e601d405080a900460014005806316fe2e0c03d808b1a360acc131826507360e7c0e38d4a80f700145c68075014202a4011800b10322e0415d839b073e0e8418b821d014e178c36885dd0bb61d1423485630e1e38a45c54075804601ec03a814f012f02f447c407580f60234005864900ea05ec0198425018e025a03ac07b00e6008c0028b7f17060a5c03a82c680f7008c03d80ed1a220e1203dc02300f6002c15b839f065a23d4079816f1abe053c0bf8d3d02ea0294126ccef0dc902960528005020a2d5c5dd8b41007a04fc126882282eb2db414a8b6a82df008c0028b81052a1e12079c02300f6002c15b839b00de018c32480f3011205ec6af80e503760324225816f0156020c04285d682df008c00582b7073e0c8c18b80630d2a1dfc355816f11d604aa0b7c02300160adc1cf8323000a0b0a0a7cd11004503ce011807b00160adc1cf8323000a2e1203dc0230c1a180c03d80ed1a1e0e1440f8d39074a0ce2076c0d3004600143c2407b804601ec14980ed1a1e205a076c02300160a4c1cd800516fe0a5c3ee8b828183008c68782bb102d01ee011807b1b62025e6878817004501ee039800517062e345bf844d000a2e3404280230016018c0558aeb0d2a20645c0877f05761b34478839e80e7008c002800b0c1a180c156839b073e0e9416083388047001400580630c9203b40118b87179a0b34044817b070a00c4019807317d2109421180c70896119423184270b9e098c6f5891d17d6020c0cb82f5015501ce0028023059a2e1c3248089001605ec0798b5b027e03b41c28db3020a02140398baf11ea2efc20685a5123a01ec6ee81971b462faa03dc44b08aa162c5f34073810a001401182cd170e1924044800b02f603cc5ad813f01da0e146d986650cfa1e44344817f168a10ac049402381da0014005864900e601ec03788f5081a02f404b864919c2023420280050016018c32580c11a06008c5c58afb01a605ec0418033084a108c2258463084e02ac2f781750d2217940a786530f1e2bb438f851d08ed0306324808d0016018c0b780c102f60e1401980f3084a108c2258463084e09fc16482f50156020c03f898a85eb1a443c7871f05b3179423a42c980c62f245bd87db16c509fe002810517aa2db44d58b5717762f5c3298b97007a04fc041824f104623bc04e8b408183001400580630c922e0c5b28d671726034c22e80ab0d221a5434c878f0efe1d1438f870b0ed6030452a83af07e612fc29b8b9082df001400580631a1e2e0c6b38b9301a6117405586910d2a1a643c7877f0e8a19ec38f870b0ed6030452a8033077a2e240208e1a818300145c9845d1706034c32584630bde2e441c7814e817b11945a6407b8c9201cc002800b00f6025e69a838a80f703b46a7864900e633840468405000a002c03d802317162ec40698d0f02f603cc210407b81da01cc6a780750c920234005807b02f600cc04b842480f7353c03a8405000a018c5c98b8316fe15ac22e80d3168e35ac007821480eb192467080050016018c2328e2514aa00cc1de8cfb17122e0c5c58d670082034c03c867b0f1e1a4422780aa80e70014082807300ea23d440c8d0f0ef601cc03a88f510321924044800b02f603cc07683851a1e374c031807b16ee2d7c5e2803d027e020c36a80ab0896371429b8bfa80f701cc03a88f510321924044800b02f603cc07683851a1e374c031808500f602ac225845708b2344a03dc005020a23d40b780630d221e3c33d807b0b4a1c945aa407b8d221e3c33d80630e4a2d8a03ac0bd00e603b4002800b0c921bd403a8d0f00f606541c58cf716e901ee0768073017a1bd403a86490112002c0bd80f3070a343c35880730dea03b405e80751a1e1834301833d00f611346e380850c920224005817b01e603941c28d0f00c602ac34886950f1e1dfc33d86ab104a030413f8dd516d237fc5a9427f810a018c05586950efe1b34348878f0dbe1a1c1328005020a0b3c68685bf10860e3410b8409000e072418d809516ce09fc59b40c180c62db45ab85d1175101ee3248089001605ec07980e51a1e26c43564075800a002c5c9881917062e345c58b7f010a116403a8dc1071501d6069808b000a041403180ab0d221a543c7877f0cf61b7c366807516ca0c6c6bc82130b7e071c03d407581a6022c03a803104c209942f282ce80eb01c4045800500c6) (ReplayFast.packedGroup 6 0x6f40778532804f001405f8097001600a400280bd02de01cc0138b2f048e2f82013c4591a9e0644306860309e2194c07981b5067a06740a982470102001401380db038a061429c8b170a5203a43a381730df21afa013c649101e009c3b380b30156071434b85390ed21d0c29440738052002c04b80bd042a01d40398bb680eb00a40058097017a183430184f10a5606d45d38075033a0cf210ac00516422c0c2958b2e82df2f540b784f1042a03ca05ecd4f03220204002860d0c062cc45dc8c0100d6019c27880f3036a058411d8317067a2e940ce81c904261b443a286bd02e6039409a409780520eb40058247017a0d1c04b8153033a01c409c42158116001459180df02c208ec10a801f009e1f841304215800a05b45914075801600a410a807300e908560028073164105ee13388a482df001459180731751048e5dc80671a1903be033808b018e097c1328d068183019c10a40278116192c69d825e80170014013800b017f2cac1238bdc804f030415a8d328017192c01480c101160ad412f8263039e0a4406d80271a9e06440408123019211ac2348d9301de02fc123800b01e502fe15a808b04be09940028b1f1606035c05f8bd3160103be0028b2317aa13c412380f28183030406280c31a61030601480c1178a0d9407780051656013c0b7817582c22f720b7c0df02db01ac03e40ef978a2f44325828d169209ac44e40ed8d2e02aa060c0290c9203040b68ba706ca03bc235853301da2ea45d3864d0c960a342228b3d085609ac44f40ef81de2eda0b6c02901821b24039414f889a370a076c04f01be01ac0dc807c80e7019c6a7819101da053c1b280ef089a01ca077c0ed009e037c03580ee80e702045ea80d701561a4c3c886b7030a01cc5b0414f809e037c0358bc701df13c4079816100f903b6326864b051a1114076836501de192c146864916822d2c27888a50cda08ec079c60d0c060cd41d681b481df1924215889f13d609ac2788bd481db192c14686490c1a180c5dd8b3f178e13c421588e113d62b24336838304760cd44d240c19a9e06440408005163e2c84591806701ae11341b281cd01561a4c3c886b70dae094c1358b15030a2c5c039c0e902e100a603980290342183430180ed067a03041228097800a192458f8b1916622c0c597831b012d03b60ce80288183380401440a78c9225c44b4840912c501ce002802280530ba40028023010201cc014808b0552097c13285d504f206441228005165600145988459163e019c05340bd8c0618242c780050c922c7c5988b29160619fc59740738052022c15482630baa0014326860d0c06192c22280c108d611a40398b9117162e1c5c68b1b16fe2ce405e842b067a2d9418d84bf134501ce01480c108d211ac325864d0baa111404582a904c6092c002864900e62c9c5f4871117d62f9c05e842b09e22dc425f8ac48183022c1548263004e0b9c2ee4073810201cc014808b0552097c13282630baa09e46c98ddf1aa6030405e80ed17662ddc5fa8b4917f60a8c18d80eb097e03441b340ed9bbe180c306833d1b2602042ea808b0552098c0e3825f04ca09e407680eb01de13c417081b481df2fdc5d18b4b076a011421580d1012a0064707868a81db192c32684450c92384459b842b13d62b241c189a4818300140538b2a817b00c4013860d0c06090419a813a814f001458f8b1d162a0a8c022842b01a201ee4c2809480531824301802900e637cc0c88e1317d22ebc5df891d1b8216942c78be705be15b40b68a1480e701cc5c38ddf071501ce6ef8e128053001403980291be601ec05e80230c1a180c19e864906ca029c5d98b7717fa0c6c4bb865319ee2fea053c60d0c06029a05ec0050046180c01486090b1e01ec6f9860d00e60cf41b280bd17662ddc5fe85cb063625ba05ec07b005237cc306860300e6029e19e8365048a001458f8b19173e2cc203dc0291be618343018073067a19245df8ba716d62f2418d807b07de33dc3248bc71c16025e32989ae80f718243018bc30b1e1cac1b0896e805318343018073067a0014326864b055e00a40828b87171a2c6c5bf8b8116ca01ac070831b00f611a40648087012e169a03dcb7f16ca0c6c6ef8b8b172212fc1af8966805301cc03d80a700e20fbc2348dc1055e1834301833d0c9a1924325802901c203240438445017a2fa47068805168902f632483650f861f5c3f187d51c22102418d8bb2814f1834301833d1bbe00a4053824117b1029e6ef8365014e384405e8bb317ea2fec18d84bf12cd029e32481b512d227e405383ab038220fc0948b6e817b19343258e1109e22edc5fb831b12e2259c20484bb12c62ffc22280a9809e331a053c64912d223fc5db831b16f100a63068603067a00143248b1f16322c9c581802880f70abc3068603067a001432686490c962c845df8bc5174e2dac03580e1063601ec23480c9010e1f343e48097888a10243e3407b96d619246ef8bc3178e12fc27889a880e701ec0398df3048a01d600286490c12180c58f8b2716562cc41b285a5140e2c0c6e0858f141a2ca2039c9b7000a01cc23580e3000a025c03a8db7165d025e07180051b6e2caa03ac07b00ea359c04b87910e121b2c053815100da1834301813904820cd2053c4f108d2364c235844b00da00143268649163e2c9c5948365076a)) (q (ReplayFast.packedGroup 6 0xdec3b1470b85c20eb2383c50d0ca11c161bd86408dff11fc27b46fd8566373237dc0670e1e36846928da9001e030237cc0871c4d1bd628582e68dd71f7c12b83bd19851b9668587088d5f0fd43578078885b033c216804701291b6e02083f50d5e01da36bc0f9029d111e2dc84468dab0344023842f0129194e13381cb0ca51b4604080670546064467a4587835204d22c0c5810b0e1852367c5170ca10f1e1e383c50c290a7e041829f12b51b3641680c08d93062432846c78a0a1cec27a46c58612042a361c2fb04a51afe01d842f00ee1af64108092874b0e941ca4667853a073404180671b5223dc33346bb854236a2355c1ad0d551ade1d883f28d6b04d4358c03307f5177e23585de8d5b0cc419586148d570aec66646a388ce0852350c0f102691a661dd869788ce0fea34ac42f01251a4e28a830e8d23054c09c4019825a336400c468d87760fea344c03507d119fe30b86508cdf12fc09845df8576177a336c4970219199e1098317072919960d481388cc7145432841d383a6082a330c66900f1197e029816c8cbb0ec41fa465b838a144c0c54653852a363412a464787420e522fec55f0bd70eec1f545d787820efc30a45d580b20a1c21e809e8ba3064c25845cb852e0cee067804504ea172a199c3330c0e0cea2e7cd9d07e9009e03380268b9701fc6c0402380fe008a1c6c0670719121e0338d78890b121424345a780e2335a2c5c05102d9087614b821c8ad701a46b5456781aa11ca2b0c0851bc90af615182bc8a5701fc411416b889e05aa294c07f1a6d01e6031807880ef018c03b4171810205c2109c0670425025603f809484ab020c12a4173810205ca0bbc08102ed0fd603483f4812301fc0484411810a10421f9c06907e50fe603483f887ef01a41fb421980ce086210bc067042d04c60328130825b0194096412f80ca04ba095c0650255103e042840e88270214209409380fe024a12cc08304b1105604284148a0b1e1c39845038f0e1d6a280c7870ea513fe3c9871c87171dfc1c544fd8efe1b12259c77f0d4112c63c78d50870b1e3c1c244af8f1e1c4a256c6fb0dd512ae3a6874a88ef1d3439f44258e9a1cba211c7770ec910863bb875c883f1ddc3aa438f8f2e0e3a20ec7970ebd103637c876c88171be439a44038df21c9a200c6f90e090ffe3a286c687fb1da439943878f220e1a1f8c7910dfd0e8e3c886c2871f1de42fe40198cce00621c5c66300310e1e32f8018870b196c00c42dd80ce0b721afc0eb00ca350219ec08b0df9096e045825a866f023420e409f810e027a189c61d06250c56046841e86230234211422380de088a131c08b04c50976045825c84bf022c12f426181160982187c61b09590bd632484fe85d3192428042e78c92140a16fc64909f904ce0368132827701b409d413580da04d216dc6190ac10b3630d84b28593186c25742c38c3612aa160c61b096109fe30e831084f3187418a42538c3a0c3a127c6170c8d09363248504848301c41ff421580e210020d9c3c319a105ee02a8cc6800b00145964175800a2c9a0b7c0f1026f01b409b4161833a04e60368138829f01b40ce81510265048e2dc828a820b35fc36b40f3827a03be027806b19fd02fe2af83e8817b009401983fc80fb020403e40ab80e2100a03ec17700fa0962053c53f012f068429a407d8db61aea03dc9ad0da101ce37c871880531e3c35a400b80fa002c5ee40279a2a093c418400b801601f45ec4023852e033c68a826b0f95002e005817d02fe02140b4860d0c06343c03e8337020a008c1d68027036a102c204802911ea10345b78065032a01cc113866d17362d645a18049019e01ea039c02300fa2f2a014c00b02d218343018d0f00fa0cdc0828023075a05fc326864b00521114039407d8046002c687800500fa2cac5f48bd116ee08c411d8d4f00ca2ecc5d0831b0392084c36887450d1a05fc5a4807f019e09d4022809080fb091c0028b27004f02140be817f1a1e00145918b190ece2c5458b829900ca0654021802701221a243c88693029d009e002826504d6371c5904023800a008c115822d1649008e0058d0f000a1834301833d004605fc0b481051a1e009c1228074804f0eac120802680e701cc0da402980522dba03ac0051649009e0da80050c9a192c58f8b2b16320c6c2048445004d01ce204802680530c6c5d64027814e25ea005c0050016009c58d82311709009e0058005004e002c11a807306ca00a400588f5000a01d403e8097044a2c9204bc005164619243258b1d051605ea03ec0051b462c0a03ac00516462cac3258b310bde01d2039c00b11ea355a014c00b045a00141158b24804f2c9c1188bd88017002c5c28005048e2c6a005c00b000a0b6a005c00500162cac0ba80df00d601f2005c00b0052192c01385ef0c1a180c03980bf012e02ac19a83a30bca273c52c8383130d02ae00280ab017a2c7a055c081032200a46a7800b004e02fc04b824700ce116406b80ab0d2a1dfc385800500ce11640d08dc116520ed40d94097812e2f2a053c0a706fa269a05fcbe3000a2cc405ec0df00d6058403ecdb500f901ce6a7819101020e841d6807308b2025c1238005163e035c033865c812f00141238b2280eb001459083650b4a1eca039c3a10c9206840028b3117ae2ee411d844d01ae2e9409182671792) (ReplayFast.packedGroup 6 0x6a41ce45d98bb2031c2ed4709885e011c068844f07621c9c35b87091b420fc439183d309ae11ca393c42f008e034426684d107a61c9c23948ef899a13442698ade91d701540b647b78ada1eda470c47f09311f1e3f686dd0f8d229618b81a49103065c25f812c90ff1cfc1f34843887a0fa2095c197025520fe1d3839490630d7411e8312905b124c1f348258c1e0b02411c5190581207e13a80948adf170c2b7481d8b860dfc3cb481b839a0e3240cc29d1039205e47b80c0902b16d465b48138b260faa407c63d071e1e02406c61d196d202e3108654901316e4660480583921efa3f3c3b5081d1f9628486508d5f005c00386ae8fb315142a947d78a161cba3e9c36d0f9d1b9637280928f97378c33d821109611b6e1d886da8f87086447981308cc716c433147c18b6e081c3a2c74504a51efe14b838c8ad715ac06041df8c1e184c0ef41578346055c09a47bd83921ede15280c08f6b145c16147b188e6198633087228f5b1134214840f07a61c0438b47ab88d202aa3d4c2b717d91ba61de83368dcf13c40bb45f5829604d22f9c06d1ab917c62a3855286870d0c45f430b8be6107c2aa85f10bf218fc373830a8be71ba43c4830b0bea18fa27ac19f0ea911de28f84770bee17cc2d48d210ca911de28f847709e914062e085470a0216a23d3c2ff02260c4a27ac51f09e91e8e2df85490b511e361d682bf0bcd1b366338c710b4a31da2d7c087011616dc103828e895b07e413c42e98d9a01e205dc7d3037a02ec1b787b0817702ec28d85af011a022428682e8817712b414687cb017602e405b839f0a6a06dc045808918ba321c1c183650f4e04a462745af8b5e202c29088128b5f14742928814895b0dbc3d543ab8b5e1942186c51908890a361ad87c10fca0c34146834f06da1ea2146c2e1010e022c14682890b6e07841a783ab0c7e1e0c3a8836d0f7e1f543de43ab8c4e1ed2186c7e50f5a0d6c3e087c3037a1f5c3ec81e10756040c18687b705e60c2c256878d19720d643d143ab810e022c044818b0756193c14647e586de0d3c1ba87b68fc70e0c65647e1811a021c22247dd881216a239bc47f093518ce31987368fb711f4266849a8f831f941a787c08faf021c04583ab051115ce2b986148fab151c2aa47cd83f20a3a338c6270f990c7e338879a83b3076418f47cd863e19040ecc1d90f191ed61b687b48f830db43e047cb805602dc09d47c98a0a1e6a0eec05b013d076e0ed81dd0c291f1e04182950695115e042845709611ece0e481e681bb037413d809e8f2f18a432b479581c6067c0644435886a19423c9c0e30f230684064478f88d208523c3c19f055a1e161d483948eff1e543c0477b8a8e32d23bcc5590eef32cc31f476d8a8e155a3b5c37b0b551da62f386730f111d9e61881431835194e2d286528eb300ec215809282e3063c07581708cdb012c336475581160acc064469f892e01dc34f810c870f0e1c33e473d80ca293a082c295059604143f64729852a072c13382548c6b068c07c813a878711841e141a5834a0acc1ca45ff8c6e0d14127447788ee1e7c39e84230b8216a42f88654850b0a1406e809e8acb061c32844c1870633c21abc4c10c6a15940db836d06d6181c1ab87668acb18dc260860706ae18d41b5836d06de1ca42ff8603036e24ac48188810706375c3cc8107080e159432885b30b7224cc23789268acb145c28c850d1252249c2b2892c8e5306dc49a4635836e130430383570c6e17fc301876d0c6a0dcc1b8887f122a24041bf81b91232375c3cc8107080e1dac32885170a32143448989110aca245a31ac60709820d5c3b6890d0eee0dd444d89c30c6a278430f85ff0c0614843aa86550f32041c20387290ca216cc2dc89cf08de26fa3aac5c913991ca628b85190a1a27044df89c50acb11f42648499085232821abc35704fd130630f81030eb21d543b481b70eda13042b283711386273c08b85c313821ca43bbc1b9138d1ca63af85210e5232a432a456589821d543b481b70eda1d6408186370c3e17fc30189151202247c486837f0b860dcc32b887f0f32045c08389130ebe11f448c849d0a2619442dc85b712220f4448d44c18eaa1da40db876d020618dc2ff860309822454480890d06fe0dcc43f85b3022e194448985130e5a2462260c7550ed206dc3b68759020618dc30f85ff0c060dd41b8889b12be270c08b85b305e62704328847d0a1a144c4e289c70a3a1d7c264872919520bb41c786550aca13023b6c9d306e2248a3b5c5b30b72247c23789108ed31d540db836d06d6040c31b8903126a24ac1c1811712521cb43b3c1b9125d1d5630387548ecb15142aa475f88fa132424d472d88fa1cb23aec7990a8a1d442aa475b8a8a34ba3acc6350c0e1d643aa836d06d606dc498472d8992375c24d872d0f351d6631a89e08eab0d5c08a827e8ea707e4129474d8a2e0c3a3a5c50f0ca11d262e086568e8f122416143c3878602aa280c55307db14043b143e587ca00841f647458c220b6a3a1c51f0a791cfe2848489061d1cee31d85a28e73041c3a885530bee126239ac48905811cce10383128e63080413c472f8c3a19422a0c4c70a811cae3a486408e4f0fc439047258f06190238fc11b058115362a6854b006d1c7608e83128e33045c187471585ca17ba389c1cf04b91c461a7827886f7))))) (q (q (q (q (ReplayFast.packedGroup 6 0x33e04e8446808b033c02247478a121d1a2fac0f10be9110e03387ca84a301946bb402784a2009a220c4430c9e11022e7c56d0b9e1eda5bdc04100ed2de6157879292ff25fc53b4b77988e303c09f8c548efb147c3be45dd818603142ee45cb98fe318461f85cb18e5036606c809e8f4f34fc33e45898b1218521f1c3e30f4d2dd628b8ae3022e2b9a5b9c19b19f1296e02f8120937726ec52d49898412262255ec4db15792dc651284cb144d2dbe1ed848b05812d260cf8b4903892db663d8c7f04d630fa5b1c08d16c52dae1bf837d11212da60d181348d2b011c34a4b67839e09825b2c1a301f204ca5b1c3bd006d152e4ee84d513ad0c46188854b077a0b6a5b0c37506da229a5afc0e702592d76172829096b70acc1314b598706275a52aca5500150f261e4833696470ce42c38334944302c459145e1857617824ddca2106f226ea51fc50d092205e451f892905cd28fe2868a3f05ea0c540bc8cd296af24ac3ef4b55931e265426a899e83b318840ec8cea93a70dbc1b989d2931332ec5a18b5492eb25d44c44b55821e09fa5a9c37d12c12b965758ae4969f122451f4b4d86722d2e07e8614969302cc058839a968b043c01b4b4385fa0bfc01b47a787b604743d3498993a20e0c4c447a78f4e0c4c17e80369683047413c4849908e2122439cab910e629f259fc09d06192bfe607852b187d259608a8278920714944ec487789aa2592439c4d5153d21c643888770a4a21ca43cc90315fd21d643c851d10e925d61bf837d12e92cf631b8a4281ef144c33f40f581ea03dc30a4a93816a03140e24a4386060cd2223c519088d28fe28682de94732a4c530484d8a261942424c84d147d211e42384cb108e136442448479472134c42344cd94f621742668a86909b290c266884c96772cec26c885890572cf426584d910552cf647184d310512cee56c84d310d52ce6513897902522112598c24b16612cde13a852a966310142d64b2f87760902596c5470b512cae1ba88d8898714942614b2982523152593c5c10ed233aa261c48109852c961e88a6a8e432ed43904b23816a14da590c3d114c109b62df826c963f1704136477f8c421dfa58ec2991ac91c166eb87050f352c6e0f881ff006d2c66179862d0a0909ce2d8844884db09cc3b887510ec21f541368b028f8f0a543e34b1781ae179414d8b00901f189c4074b098c7a32cc3ea449b8ea2041c3ea8b0909352c562dd8650961f0dcc4174345868a2c3a279c4f30fa9296628c8a58961f047413f4b0982060fb60f0831284e7151c2f3826904e60fb45814557879e155a438c51f0a4221c248dc91b1607151c2d54a0d893a10942f849b99372283449249b986e226e22ebc5d707d12bfe53784d110a12bf654084cd10a92bb657682e695bb29041b988ec887f10141e7843e936314844bb493180b6062a162c2c50bcd24a62318314921b007c01a83e68ed71dac31f48879362221c49443e18a3216d404d83e0903f24fc40f89388f7f15b43df48ef95fa24344988a7a90df2bf44868aeb10de23bc56e4afd94e62a742658a8095f71884313862313692be609a833295eb11bc49b4af3899e24ea578c5490b7e16aa576c4630a6920d626d84cf10692bae26d84cf10a52b9e05680b703892b9642a84d315012b8e0448087031525f6313862512f9293e28b8a4f05852b7e0c580db03890eae30c83aa95930ef418a4ac58b82202a23bc40908ed2a4e2378a92955f11bc5574aab8a4a195227bc16909ed29662d8867e94a70dfc6eb4a4f8582045c2754a3d83060b02506c3751169282e659863c940b1424244806100ba0b023cbc5c9136e34843cb47158b661c523bbc7770be1221e1b9888694070f44533492d877a24b2500c5c90c521952407c2f3101d27e61e887388c630bcc318838e93e30bac1d649eb8c720ce24dcc373110526de2a485c90b51079e27e81e693630dc41ba88b8935f0f2c2a749ad87a233924d5c1fd05151cae395853c8ddf1bbc27b49a9934a1eca38fc51507be1c7a382c6210e09269e1a38332934b0dc41b689bc93470db44f1498b86e228f24c3c2e305211d5e28c867e8caf18b41bf8656884b10943ab437b8c460dec3d1497f89aa2a6a4bdc7830c8525de31485c30ca924d62e085c91555240e26b8902926717042e489589263133c537492f85c617ba496c06107d524ae23285ee893f33cc24f477f8efe1902493c2e1052123ce4798aae9247170433c491b88461e7432b4917838213a248ac5c30f2d0f861f0844892271e0c67543ed87da1552486c4d509922a1a481c4c910a5207e26a89488f6724941b5890e8f6303543d844c18c5a130205fc061017d0a7e0c8829e8047019c011456f8c5215ba3d6c3b30f590876069821c808b011440f44778b8211da373c1930dcd1e5601f87b28d2b034434a46bf855a1e522edc0d10d7d158622a85608a6711342ed41a7834e14ca404c519101117d60ce85f48f5306a43d4415781f2055a398c34f0e6114a60668528868704541a1405980b2082a47fc56d0ad51f6e23582b5019119d60848675194d042608487da86f70dec32048fd81a615ae357856a91f7143c18748f991e62ab42df8ab291e7170c2e08aa88a5700ec29548f183920a8c109472789120bd22edc3b30852103a19ec5790f5507560ea833c8a67118c27d8532873b) (ReplayFast.packedGroup 6 0xc9461442bd88a60a9c6d4418d831a113461782bd0739066e010816c831b2dac58b89b5184206344c0819b033e300c60e8c2901020a8c5a34b6b81aa174a58bc563057a30b40628214857b2c5c22789b5184226040cd81a1033e300c60e8c331852035425f82bc969730bc2b183c2962f067460d4b0181a6174e4c08c0288b3174c614426988ba11641344a4b8462300a3e1c29b0f8508ae1158c2694331a3461549b381aa2e1a494c4bb02ca30c243ac44d076610423e1c22f184908c61188c2684333094009c243184d00360ca8065063600346d4836711ee004c10c400d801a003c3e1481b8bca035c14982b705663084611841d183e206466e83268f8f03ec5a546478266306a133c29504ce191c5d246dd897e1b7239ac3a5184d08ee11d8c1e82b30564618472982a6309a0acc159184d1b5e227844d04d309a461645f382aa342222bc1c9052e035c2358465186630bc042844f00d217cc3878da11a4a36a4109819703260c5c60d86d7183900460348c2501ae00fc03c867b1a860044610829703920ee41098c35062e11ac2328c33185e115c0cb81931366306a008cc2501ae00fc03c8685080619ec693844b0022158c4dd8c3508d611946198c2f010a2e0425f84b7183630c40aa887516d20cb460e8c2903222f1a008c44b01ae38a46178465186a179400884788e47037c601871b807e148a36ec13b183517ce1da845517020fd42f98c350ada08d461045f38dba1c6c60d819d0be51c6e25d84bf186230cc0b1817b0a7e332c27286d18a2e1cd22f9c0df02a22da409c85f3183a0c5c15782bb056a0ae46128c291846308406b81cd0da11b76062846b186612dc25f8c311836058c09a801d198d148e06a8078864f099c16741bf864e309a008c45d02d638a41fb8011185e148c0df8c328ba70c8c613450b8106206a21ac1a5183910761dc83ae881b15b422e8da111ee0fd400b87b68773035c15288fe84b70a5c033838d1602071c0e6826504b6308a1d7cc03047708ec613439d836630b2168c003001e0ba2134c1b3185d075659a8b330ca106fe231808d00de06342f280d7089e07541fa8da10e460b6423c84270a7224a40d38033183a06440c78c2918360adc19680c9073a06fc09941d5966a2ccc1d783b11252333c615850b086902fe3488c2680230ec46158011075e0a6c2f280d7089e01a434d834b1c46103436e842704d2174c2b68c21017e307c3948c2303aa099458b4269876a0ec41dc80170022035c227806908621c6c20e85ad04d20b441b587c69377309414d80d711fe30844dd8a13844a309a4ddcc250536179406b8c1f007e01e43418d71059e0dcc16949b58466309a348c18d0d2126ce31a8c1c93071edc6164981848e309a2bbc36d0fd915ce2bb8572918f231c1b588b092db260c50c8379136923264d98a4b06f2284a1bfc37f13020e0c4e4437f86fe0df44b648b393060dfc1be896e91332264449889b0706232244ccb6b11320de4459497592ea26ea5e5c36b11412f262178429185d2f1e14c8b868cc303543308b90978b067409a4b9188522e425e1c0d508f22f066c5807696a70dfc5a94ae386e2250a423c11d0a2e2b8a08ac11515c51f361a088be851b021c04587cc820b035c08240b9817202dc1cf828c905720ac1b98846977f16e465b47e18b6a1f82146c28d177d006e056801b02d92efe38580ba851b0d1c146455788f617dc2ab8a50977b07e44b2467f8b6619fa505ca0b0be114062248445079e10142804bbb83f20a2a32fc0df0cbd04be073812e8dcb03445c0842b0dc92ee60ca8b5e96f703545bd487b88561ec243ac1330062088a438c87110ea21ea279c4f30e911dae2a485bf0ed52ede1ad870a8d9f186c3674b4d866a0ce40d48b4d02691a2600f868896f311ac5bc4bb38c321b2421e85b703b92e965d28de28fcb186c32487e49017147c40540d9809e036252aca55077a002a5d8c5c10b55294628b82c08d870d04361498394a2272c1c1898291ff117447f4baf819a01e25d4c2b504c5145628a82cc8bf717ec26245cf88ba173a048c03b012104b6075812c974f03ac0b941db83b609725d2cde905952e8e1da845507e92e8601d8076973b00745ce4b9f86da22ba0d5c1ab027104160e5826702092e7601983e89737020c14a82671a192e6614a82d2880310043474adf833a2b7a5b4c0f916d12e5e008801707192e561de8928972703bc1244109820e04225c8c44d08e92e3e030820a8e0b133c3824b8d823a22fa3e4c6230b9219521e5c60f05ea0b9c1e589288cb31f2432c4b8b8c92143433f478d8b861e321a2c2fb0689108e211874896fb17043bb842916592c76228819916392096210879c88470ddc412438983320e24211478d8eca1d743a883770ee21e323aec75d12290cfe19f88be8aab0cfc361442381ae1144686441f8a8e107c2118b7d0aa91f5e32487d691fb01845b1449d852e23f2184c751020e1564184849c85b3035c16c4b89833e33f25c3c0631c0d1e9e0b987a700ed2e160cb84b916bd2e0e22d86b6970311541da83f28d3f00f434f466f832e19ba393c5090e4d2dfe0698078863f18ac18f8dd6842308442b847198a2e1c623e9c7d30f710e3e26a872a85e30bc41c74387870e01e25becb0303c2092c1454825857e0eb23e5c5b7104a0b6a223c1db04c5)) (q (ReplayFast.packedGroup 6 0x307411580e5031a1cf43b3853f02f214ba001c07d1866005c60e810101fe019c60d822b01ca00940158031031a2cd45998b6b0006002461a8583046e11ac11180c9062e0d9c0ca8c290a6a070c1cd4009846a300c0a984591859000e0a98c2d0462019c60d8003024e04a403e8c3316d6054c61680650456039411b846b01da336409840039496054c6168067183612ec618807d18662dac11580e50062000c0048195185205dc61a8b891375000e03e8c33002e3074019818d010a000c617807708c613ec19b86850a5e109c201853908e5002603282510d36377418b8b510012088c2b1816a80fb01f40dfc9b5184101f65b58153185a06fc61a856d00ce306c0cb84bf045601f20dfc1bf184a019c60d819702a630b425f822b01ca06341578b6b046e0d9c18b821e846f00c40418588837f174c58080671836065c0a98c2d097e08ac018807d0ada30d40df80831752308a0dfc067183608ac0cb8c2702a630b425f8017183a03fc072873d06ce04f43b383170636191461483a7106101f637d8b9707f1005e03e8017186a0094015818d055e2dac6828017186a019c60d818f0102054c61680650456112c232846b0d3630bc6198b51076a12fc1f9407d984a019c60d89b5184206fc613831b18520c5c03e818d107d06fe0a98c2d089e30945808017186a019c60d818f0102054c616822b01ca0d9c25f84bb186630c40bbc46b014d01f65808017186a26d461080671836063c0a98c2d045603940c680c705760ad46148c2306ca01f40df817708b613bc29b8c32802f2dac00b421f86361cd4614401782a630b422e89b5184215b40338c1b031e0204032822b06961a6c6928b51043e08dc612823b0f6e300c00b800707f204a46ad423780ce306c4da8c21184e054c616845d031e08ac0408065069634942b682370f7a307a10fc153185a11740338c1b031e08ac04089b5184215b424341bf80ce306c040818f01ca08ac032895a82a706fc0a9857f1841054e0338c1b0066054c0cb86971865054e0338c1b02a60c6c614822b037e158c10f8257062e06346138259074a309212cc25908d21ac212cc22b1602087c0df85630a16308c0338c1b02a60c6c614831705a6096c12c8081074210d2169c5e518690966580825b05a6003c40b86e284af0ab41598c2518462c04285421f8066112c1fd41bf806609020a9c03304821ac42338c3300ce306c225819716d608ac2308c2f010a01941a58d250ac615fc10b8c20815702ac03c40bd96fe02ae003821280fb1ae447b81cd00f70c6c1094067806602ac61a807b0d22309c0a9807d015630d415c8c2100ce0ad461182dd062e063409c406780fa02ac61a82b91842019c07c8c1d057630a415a8c2306ca0abc6128b01037e031c040822b01ca00cc36588f71a7e1f0c6d4407b80fa02ac61a82b918420ad461181cd055e309458082bb1852031c07c8c1d01fa03ec1158b351666158c2c08c2d162e01ec06040ab80fa02ac61282a90556308c610821f0d9602f42b18818817b087c365807d015630941558c210552308c0e6898300fa031c05e421f81f2307403e80ab184a0ab461482a918460d941558c21039a06fc063822b01ca00cc6e48d3f04b205dc2d28256815710346168363184201f40638033043e02aa206c36318422604601806301f2307403e82b718520ac46118b0101ca117414f423b960215b4402823a86c7114c58081bf00ce03e460e8081045636a403e80c700660fec2068c2c837f01f406380b301f2307407e80fb006600940158193032230cc61486ab13021afc15b8c351806309461081bf077230b20dfcb351666169a03ec03300fa06fc1fd8c2c837f0d8c61a802b004a063403e80c9037e308411580cb07eb260447f8c0286c701f42bd8c2901fa03ec59a8b330ae6178203ec1bf18422dac2c68c23039a112c2bd8c2900ce03e460e808101fa08ac072818d06c630b4233846108d230cc1268c2f186a064c27885a50d3601f4333807308261cc41b6895486c706fc6108b6b0b1a308c225806701f23074040822b01ca0fd461a846b08ca30cc617819301da35541b186e687eb073422580f9183a08ac3db856d0da6142c5a8819307ea30cc1da8463185d0fd622583f48827112c019801d082a104c1d9842707d230aa2c6c03104c515ee07c8c1d01ca00c42bd858d1aaa19bc23584650f5630ca337c58d1aaa15ec5b580f9183a06fc61080fd01f600c459a8b330cde158c2c08c2d0b122c5e0c8822b01ca00cc1b2850b0f8705dc22a825789de095c617466f806615ec5b580f9183a06fc61080670cde03940188263053e308a3d5cc2f0dce0d942c446918f5630b2337c7ab089e30b22c6c57b16d603e460e8191037e3084033808101fa03ec1158b35166603b4227844d185a30bc2c083c28af72dac2bd458984c6308a2bdcc350b1206fc61080330af615b41208c2c8b13158c61a857b81f230740c881bf184208ac01882631846114c28541bf837e03f407d8031166a2ccc111857b185a16162c2858d0c2915ee5998b3501fa03ec01882230b0608c661a82311806116611789ba84570a4c2c48c3500621a44115857b044504c60c6866f026230cc25d85350a7e30c2115c6910456309414c84588b131f0c34845838b061622348cc21052e30941518c2905262e221cec1990d22) (ReplayFast.packedGroup 6 0x2ae454f84cf151107561e383fa839b24dc1e8893883870de41c18a36837f0f4450641a58b661f920c6c54d040e01f20c0c3c7048105de1a9896482d716cc0fd898682b30f442a9415387be208a0a3c643028e1acc3c5413b83f21b0a099c5b9052104c604684630f21049e5bb812718860514603412782860504602412590c2218c26a886481ff0a6c19d40bf845e0eb205ec29d0a1502be24486210e7e0b0426380ab879e282a051c2ff021e1cca03ec5b705b501ee01f82e880e70e0c17c812909a60762038c4cb1359004e3038605002500961b789188027047418981e114a20f3c2ac400f835a14d2004c5b9167d000e0df8c2700060a5c1218c2480071b5c0078c2100060024059818d184e0c8c41f400f8006309c1d389811806063403d8c1f0392002406580b3000601cc33d8d4304260c5c0078013184a099c61180c1004a306c03881a50886063c60e400f80f6307c0e480730cf6350c1098c270006002406589811806018c05584b1074e003a039c07300f708f4613400f810602040078c23183a22941094071804a306c00480cb1302300c04180810146308c60e88a5111d000e00480710012032c4c08c0300c6009460d8c29032a000c6d488f7096219ec03d8c21063602f203dc025183630a40ca89811806018c00480cb000612c433d8c27044a01ce0398c1e800730a40128c1b001202bc0018083010a003c6118c2f00fa307c0e788fd185602fc33d8d4300f6284c61040bf93020404601407d804a306c6148009136a308418d88f11a8619ec39140738e460022038c0e318490096001818d017d00260048c2d004a01c4233807d186501c60048c2d043226d4610802500e6306c0ca8c29031a063c60e808900e2065c61986ab186a17943aa8c23052e2c0409286831ae20c9c613823d183d01ce07f8009185a01c410c89b518420a5c4c08c030006063409d8317024a19ec6a182dd0426085c61180070ac6022c1e18531019230bc61582b500e630d2092c009185a260460181011431009607f8009185a08644da8c21052e26046018b01004a30ac0208b8705a202145a54025801230b41dd8009185a0fec07f8009185a08644da8c21160211a42308c35185e179404282410ac6009412d8c2882030104291402581fe08644da8c21052e26046018b0100c6000c0c6838d090e001c18b831b1ab6009460d40ff84d230d40048c2d01db15e43c740bf8e5204d2055c3170006063409e81250c8d005e0aa813480130fbc10c89b518420a5c4c08c03160206341dc8009089e30d42b58563002e308c04582b5019201b460d80ab0f42018c2588da9170e34ac33d88f7000e379c0948212815706540558c28802f26d461089811806086414b844f160215ac2b183b9186a0fbc00480170bc230a2055cb351666063c0cb8c1d1866177c2f481810ca1005e4da8c21039a020c22789811806086414b8b0100c6000c0c680ab096236a433d88f71bce084c09e831b002d02ae4c08c03043226d461082971602000c0c68195183602ac1098d430cf6379c09e81348157065460d8317017d01f6613839d032e306a039cbc90cc20ecc29185bf0cf612bc2084067839200fc29181eb07fe1a0a012c13d02650046227865c801330b46108009183e00440398c3480130a5c0348b6b0896000c0c6841d186a11942358c2f186602141da8009069612c46d48d250cf636841f986dd062e02ac1d74009800606340cb8c1b130200246018b810e1e2d4469286851bce02ac09e802480230afc063818d08ae00446014025862e04ca00bc135183500361dd833c8013000c0c684b702b204d2001c153185a113c00680ed186a08dc03e8c3316d600240018c2102a630b40338c1b00ca08ac012802b13022de46018c251a56005c3878b511a4a1a1405e81251bcd005e0a98c2d00063084015802501da30d403e8c3316f230944c08c03093a158c0338c1b04560194004800d16d608dc69581951852177c2f4846b002e30740198b8107e630bc1d884fb066e30ac21981d481db054c616800318422dac11583f480e726041dc8c02801b00240018c2102a630b40338c1b04562dac0398c350ada003461482ad10363092039c009000630840338c1b0456039415d82b51852308c0ca831b0ded00265b58153185a019c60d84bb1862000c610807d1866005c60e8025005600240ca8c29130214fc0bb8c03186a01cc1dc8c250f260ea45498929184d01ce29f80c702f2332a004c0031842054c6168009185201cc15682b3057630946118c35010607343df407380e6019c60d80ed025201941158da90cd2379c2e940ed82a630b40338c1b097630c403e8c3301da05dc61a400980ce306c0018c2100ca08ac18d8009046e36a433488f711e202ac1d78c1e81db00240018c2102a630b4115856d090e01ce03e8c33002e3074012802b031a0214617846309f62884064400980fa30cc00b8c1d031a031c0048085185e13ec29b4009800630840338c1b00ca08ac6d488f7001230d415a82dd184500260a98c2d045615b410b400380060ac4611808304560aac6128b0100ce306c03282b71852065434d8073057230d4063807d1866005c60e8153185a002425d8c310a7e069c6658c2f09de1582004c9811806000c1558c251602019c60d82b7185206541588c230106031c03e8c33002e))) (q (q (ReplayFast.packedGroup 6 0x1e0c4ea875113c62c7c2d4889c8383263c26c883680f701ec0e08ab9156a267c4f38a9507060dbc46e83790f3215e41b043798c5a1d24558436194f611fc5528107080e1ce439b83cf07de040c27b41c180f60de43c1878119520ee4373836107da070426c8b5914f9070637b83830a96070441c43ed931e2d5426c81c1106d0d8620383ed0df20e0c1b7836114fa2a5c46f86ff0e7227e420283cf019e29b237cc407020e275c4f289e913b61ce44fc847f0e6e0f3c4ea810309ee227458f89e28dcf01ec2bc86e68def217c0dc88728dcf01ec1bc878119520ee43c183ed0c4e1bdc37344f78a3213da37bc36f0dee29c4468873905c207e40998b208def1bdc53e877d037a29ca37bc34f020e11fc39b82250206151c25688d88dcf27944f4874913c50fb62038107131e25844c983530e720dbc23f87370a320f3c44a810309ed0ee65538aa313be265c31083830e922a821bcc63f0732189c4d04353931e15cc4c6407b80f60d4c0dc83b880f7070c1cb825909d201ec64241c386f2070c4bc43b991de138c1cb83b90386321203dc5a3048608cc123823d0ac6320c63c8c1318c60a5c0e480d300f5070e1bc81c313790ee64d0899f12f225844c989910a4a0ee21bcc3ed06f2291236ec2510b051b5e1b788dc8da70b442b046bf86da2582189c99f09a62642102c3cf0ef107d61608313091a122c10281f5006d1ade28b873f061e123424346b18d6210ac2148c3a8d63322c2178c3c890f2dcc0c542cd8a2e1cfc18782cd091a122c5b984868d5706dc275469b89d6116a2b5c56b13bd1a464a4883309a624ea243c48707d1160e2c1889c8ba7174c4f3468395e624fa33acb6515bd0756307861303a9175e2c689e6888f175c035c06b088d022e035808a888b01ac22243f580d60fd20f7c06b03dd0636035818c826301ac098466f80d623f22a6c06b0a9919ae0358b628ccf01ac4c4466380d62d0a1f1c06b07c519860358b1a89eb01ac27a465d80d62042323c06b0f25191603586f88c0301ac35545fd80d632ea064c06b019100de03580368bc301ac65145a98b5217c22efc48f0ad501c646e88cb00e2233a2e9c36b146905662fb81588ba327e439245a9879e20222d3c4d90ae5163e0db886e8b1b0db44a444f7813a033c0c5840509ed16261b8894084a30dbc128458386ea243a2c0cbbf112915fe0de89dc8af716e404e828e8af323bc0e082588ae727e44bd456d899627622b5c36d128115862b0836f06d622d22b0c89d06e626f2298c53113ad133626689de8a630dac51244cd86d628b224ec36d12790fbe53d8b2515490a7614e83ee892301ac08c8b4486b300c45b9406f8f8e04d2035c49100d61f4c1a8806f06b1109658c879a86b31ebc1b787ce854b0a94212420787620f4a0b3c3a90665051e269814680db081c148406b8a621244035834f0fa501ae0b3806d00d61334275856082cf059c08e87d282cf20041ac8167020614c43fc849d0fe21fd43128cf30ebd14c60de849086b312443f88359069e1e943dc86750fe9059e036806b0a6215ac27181668ad714c4036806b09da158609387a48a6301b403585310f4a049c48b849083d7136c33581ea8a5f11f411243138a5e0c4a22ec11d08ba1c7229bc11d0e3a184c18745358b621cba266c1b7092101be248806f00d60b84266453183821242162c5bf05890fce22783f28a5f184c160450f8b6e1b3a285c1f90e3913ee08e845a856b188c2df82b48267027409944f9814201da266c1f90491130e08e8a510c2609fa24ec7f509961fc2248c7e906d61f3a247c5b30e5d121e02f8930875f148439542b385660eba234c9d508de279222ec61314a1116e28b82cc882b16fc20a4459885614a2206c40d11b90f2627c846307910fde22e83f688af170456944538a1e0b32223cca305811116248848f006d110e311876a886b0dc44a3408b81161f6a219c0810ba1109606688fe883b147c28e8a88882b10a42d44413994a32ac32b421f843e103626a88d2880306cc2c743ff81060a546d4429d95ca2a74268885c843f087c4724269853a09a21fcc39d1b3e2e021fac6130916123458d871c87df2b9454341d583aa163a1f6cb5313d107ee03085fc83df07bc0fd803687bf136455e43c3845e23d414443b986fa1dfa1bfc37f11910ebe30386010c1a184c22343a78706375a1d2c61b0cc5099e314826685b3114c16c432380620c8a1cec4550fcd0e6e2148874871b113c35b43678b721f5a00bc19d002d0d961a98bbc86c703345d0434b80762eba0a0c14117090cde25b8b82864f16cc5ae4323803a28fa18dc62b0985096612c84cc85ff29fc54b852115150ba60d98444825b063c096409184d6024216ec05b077a10dc1f442db87da1562169c6490e0d0b462d986ce85730de415c41478252051a15cc2f90c650ad63b4863e856308844d342af89a62ca2156c3d1135a10942a942ab8b6e0b844d5429d853a2c1c2e48b0c853b17042e18b0484d32c2c58985bf1621099e2a485c90ae1096e2a28977104a15ba12cc25909a61364537425990a2132c429425790f22bf4539425186da220a11dc36d1139088e12482b7044508de0de84e484630d441298607049d08ae1b688b0843f087c466422585f237f210fc4c9119d086622784748427011c1e98401012507ae26d8cea83b3) (ReplayFast.packedGroup 6 0x58415742098b82104a0fbc11d08ba294410481f682d702640b5422d916625b20f5c1eb045907d608e81f486f30dbc4e3430b86160dbc1b6887c83e304640ff81f106f1087e1b9821e8233094c13c81190cc50de6248866304fd0da61b4837306d622421b4c95f06de224a1b3c8b906de27021b0c36f137d0d4e2ce8038864b131c38c829c83ef07dc2f0431f8a2e04745b78537061e12342fe4177840205da18ec90b06da25ca18dc31b06d60dcc457431b918a0dbc4e743138bba0e7a185c90106ea224217cc63b0071089e4548373044d0b961b6883885b70dd41b688aa8407080c445836f123d080e1ba8b9e83e7080c0f9803680db16dc03642cd84021b0a12ac36d13c108b6460836f1395089e1b789c883d70dac1b988aa83b3141c328405180a20b020e9c373114d047e17d8325026a03c413f4113823e044a0b4c48902d106ae4c589528227044c01b41a5872604d20b4c61b0c9228140e940bd92f202ae1b8890480f704cc004892d1011004e0098039154a267c4f38ab900f62a742c680ab14f602f454a81a50dad02f60558a7b1562151c08e82f9070618b43be851f06de1e6432c88dd0ea216cc36785570c1a078438e40ab85f20e0c0558a950c92143424786d6815718b428f847f0cb2151c558407b837a01ce01c85d280e306ac62a403980f6004c113803900e2131c0ec8c9d00e62bac08b8719059a182c1d2407393ba06dc039407180e233ac3c08ca9045a07ac1c1825505b61df4055849d034a1b72055c38319d61e04654877d05f21bb4310831d098219e422f8671032e146c3c186f3015619240d2836f0e4e0e9446c88cb02d217241b48471017902ae3108a910a8e02ac11242db99d618843c18a9b0a8e0894055836d127d02ae23d8517023a02ac16041eb80e233ac3c08ca913be27744f182db036e07ac41c42db8b0606944ed851f0f92165c4f041eb8a2e278c67587830ea204740f589db09120b041e783530ed907ae28f81ea845b258411681a506de2252116c99519d61e04654899310160dbc2de8715112901c64f48aa713422acc31385470c821e0c3a88225045a04741a985568073089c03d858f002601ec11382db05ca00e40db807084ab0e0c675878119522a643be8a8d0c9214341b785df11a901c6260836100e214340ba4071898233ac3c08ca90f0605d4324807100e60e9c12a407390aa01cc5404071820e123c39785b106de01c44664039802601ec11382db05ca189c4ee89d700720e3a172c62713d22a9c43986410f120dbc46f82e50b661c542de841f15650b6e11389a10c4226544c7838f0a42264212ac36d127508b61b6894a844f06f403d417585fe147c2928a8080f7004c0ba807a83cf047442383f511f505d62b089a90da61834285407b8386079c0ba807b06d628ac3828a2680f705d4009839700f6079c266851305f2189c298836b0ac226a42478649001628c451484050a8e11fc36382250a361504489417580260e5c0e181e702ea277438289d882eb26a4289856113c616cc39786030c1219240058175080a33843cb89e1195e23d4113822d0515079e4f4836b146d01ee4bc836b12c1004e03d801303ce279a102c129063d079e1b5836f06da28d446e81e7129107d61fa830e83cf04741dc40af85c22e4c49340398a422762009c31300f6004c4d486dd00720db44a5894703ce131c0de80af127e045c41a41e787060d9a01cc0130dba26a4189807b13be243c4f48039098e02bc08b883909b615fa057c2cd013a1ada01cc3990f1612ac3c082ed13ca00e44ed80af02060c2c0f082e1026606f44ea846f13b902be28b80af13c500e63a189dd13b206e418d8838802701ec28b83130c4e04740fa837900260dac1b78039098e081201cc11d007228cc1dc88da80730e0c17c8847023a0c1467586790efe248c3c185c70a361d4437983ed07de12243938b4f14a205a41de83cf06d2156416d81cb04aa198c36c803903cd0fbe51483b911a10fb62928a8487730d3c256401380f60c4c0fa8379023a189c1f684c719d60ee43c189db0ea212240098a51079e1f642ac855313c207842a185f904f20fbc1a781c287df33ac3c086ed0c4e19e43bf831d0b7a146c1068401169d0fb608e8517040b14dc22d81e104090ee6675878105da0ee40e181b710720c6c4ec43b992061dfa1bcc9df099a06dc1b0c85700e62a0a0fac07b108e047428b83130c4e27a4553836b06de28dc46f81f5079e0d4c3bc431380f625841b5836f06da25e444a8905036e20dc18987c50a2e04740fa83cf1342265c67587830ea215641a9c1e10e2101ee03d85d700f626a41a9836d1296251c482838306c20d9e491894486c306f440f435380f61b744ef89d713ca25844f4862d07321e0c2b687610ba21ce44ea83cf019e10144f185c1165901ee03d835313ce0dac1b78a3511ba0d840de836510dd0d861b788dd1572267c1c1862d156a2a9453d8367164a2ac439c87990e910d4e03d836106d60dbc1a98b71037a21bc1b2840d11990d4e1b7837907720d4c4c78a790706248c53b43538c420dbc324861d0ba20d4c1f688db177e29a21f6c38319d61e0c39c836f0c9218744918a03177e23621a9c6490b020d4a1dccaa3132e0e0c4918aa086f32a9c53e88df0ae60d9c536436193be275c2b689610c4e27a44f28ceb0ba2)) (q (ReplayFast.packedGroup 6 0x1faa0acc159061105be05e806d148206e405e8a4714ae189c26783ae819f151c3bb80cf0fa905960b7836b03a505262db861905a502f603681b9039202f40a4821f02ca02f4263831f031905960e480bd031a052403681b9043e131c3138165082607843bd41658c4e18fc3c08ca9035502f60c6806d02ee01b40a4818d017a0d94313863f0f021e0c1b3822705e2083a05ec06d031a02f40a38165063d07260368365031902f60368627031a02f41b28226817b282c05e8b08831b06340e4806d03721a0a0e4c14905f206342ce89470412252a0e0c0d500ed06ae5418a9914a62a9a0b7c3791179054e0a9827e817b07841e7845c80db02f40368b3b00da02f426381a5128a0dc451880bd80da05bc0e0806d098e05bc0d280bc82df18ec03684c702de09640d2c51703e906361b8814882df01b40a4863b06e21a420a4c62705f2167431f86270f0232a451981c30e9228da0a3c4c3108e0f6c1f74137823604442a64009901219ac00441238a920892084cb2712462c7456240c386c20dac1b9889e818313b45ef40a3858e002a036c06d133601b40608add0182028c0f3806d14622c3c57d863d0f021bb415c89e2818301b40608a4106d627f2060c16f00da028c06082010b6e18ec27480c310960dac42040c384ca0c1409483830486091c1198bbb018630246248c51189a034c01f8795074619f403c40c182de01b405181e715f618f43c086ed0212048c0608afb0c7a1e0437683730349030631e80c10f05048e4358a3b15b20ae44fb410980da2a14036885902de01b405181e714ee18ec2748afb0c7a04243c086ed0f060ae409481f9024615ec09980c304863152091ca1113f227ba084c78315f628ec060ca4d148229242a2847d044a2732051c06d0c861e0c4a2816f021101b6036836905f2028c0f38afb0c7a1e0c3b0806d0b6e16744cc899d056a2bc415f824b1775028e036863b05ae0d7432187890ce60be42c9859d0146266444a82c51339028e2c9859d03fa190c3c4842115f607dc4cc406d85ae0c8409181e700da0dcc46b8827119e051c46d406d85ae0304190812303ce04dc3138ca50f06041c1b587610402052412180a30b6e01b41458099049606341e78ce5093217dc2d589fb0b7e27fa0a4c2790f82040c1e7849e826f048c0f383210e75048e4dc863b05ae0d7417c8593064232940fe87890842189c15740c185ae32943c486730f061d843a8816f0c7613a40d581e70422048c0a48129070608f412382430466168c06088e906e6083447340c1860a09942db8bbb04960304061c137027200c40618262818331246288c4d1812072414b879501a61b0427e8d430dc6030422182ce842308440b78366842306ac16b816f03f20b8c31d84e90b660a440778005194a1e0465482ed14de29cc5298a7c835705bc0d58886841b0b1446641ab82de0b5c31d835d064232943c484210c4e0be42c981fd03560dc41068950819f07841e780ce841f0dcc1b588a282472b6c56b8549058a110c15a88e304960afc0fc812317762aec2db84150be22b520a4c86910da15241628443056a20a412582bf03f2048c5dd88610b6e10542f88866828f04a465287810dda0ae43c586b30f1219cc21086270a92084416284430b7e15c410787ed0db2051c0a48669007a148a16bc97905ae289c0b78a2508fa28bc4be863d0f06152411289bc8643167417c42ed8c3a2132108c5490b9a08420b7c2d715f618f43c48673084218ec0b789791332266c17c81b506ba0bb444a82c50b3a2672176c1fd0b3a07de106899c82df05bc4dc82f9036b08040fb416f8a2e0b5c57d863d0f021bb43c484210c3618ec0da8a31145e289c59c88450a920bb41ae892505e618c41908483041e0d4c2d982e30b3a05bc51685cf083d0d4e17c8a3303fa0832176c1f903ee0be20dac2d715f618f431d81b506a61e242108afb0c760be40fe81f706ba0abe571820d086906d617c81fd03ee1faa0b7c2ed0dda18ec09484c5071e12040da884d09d605bc157420d8a92110c2df82b5049615c415f8289041a2e4a0a9c61302a50246066809083ef0f8c42381f6863f211c18f44138a2e14da191c03306450a3e325828e870f018c1c3440781b62eca1fac1450d3d06362d7818c87df199c08c410986e228ec4258109148105be0b78674819f15ec59880ce834b20bc44b88ed057222b2078c221067222fc07881a506690ee60de84ea807318ec2a8803886cf0d9c1b98bca83cf079c1f7840d080e0ee4263882b16ea04741fa874c85e3151c17841e787de103420381e70771101e31c82fb04420d0445f83350672043c2c343b98772164c11343e3908e0f8a1dcc4070c7a1e04376878306d2282c5848547079e078422e841307720dbc4e082f113850ee61dc88bb0a5e226a209c40714160f3c58481e108ba151c31e87810dda1e0c1b4837306d60ee445182f188fa0bc424d440d881a230c1b789cc881b0dcc1b588ac83cf18ec26381e710920dac20684cb09b220f2206c83b09a627ca203c6250c4e25f41b589668803090c09943ef82760b5e2c982f883ab18140ea428f85220b5c14743ed8af604cc16bc2d704c50d861b088b683ff07fc02f827883eb211c0fa415385fa044c0a98662877322e445088e3057220a21d3c5c10ee21e6421185e6871f04a42fd86328707) (ReplayFast.packedGroup 6 0x283c50f85c9101502ee4a2836d143501f60a1806d0742044c2db82650246189c003859305561674493824b011e18fc3c18761022a02ec03e8543020e110c5d885ad0212102457b4107928a25fc1b6880f13ee11fc50340bb8b2609941e78783020e13fc0c180ba822b189c31f87830b26001c4f2836d022a25120c1c443021210c4204846f15dd04263fe87811952201c5678acb157e135408441778862102454740bb92fe054c05d8ac082a7178c0a3caaf1535050e0a4811382460096003859d040600941b6837516c211bc44f4025804a11bc089413b801607dc09bc2e1058d048e0de806c823b145c03e81370f9504564a98957123e256423f8122822722141b78910804b009444440f19212242c237890681c3038414840a385c2164c2db86190e9603c418885d9014500be016802f0a9d030e4b489630226030c4b8410f959a2b0c26b8864818710241bd40bb91c22b1a039c44508321bd40c1830c800f030c03982fb06861f34361810f0176030c039813b000d02ee31b82291645001e00280bb022a04ec0034115822a0b340034115800e030c5c6811d022a0014415411d8686001a08cc3c10a9d045600382fb01860d0c08a8639044227ac19a81a9023d045600382fb0186094c0f0800512f61d44113876503d5044e43b896a81870d04003c0c30b3a00141cb80c3040201cc1aa806d12ea051c13485d918ca1544182811304ca001c12383a3182a19f438d411380da02ea082c1050bcd040e22b8ad0818701cc1aa80128177030c4634073820602ec100800500e502ee00280bb0a26040c129860d075601ce2d08072820700141cb81470386176408940c386de0dcc4e840bb817607c400281150a1a1464327828d00da04642d085990186050a05dc0bb000a16840d240bb8176040c01a8177028e054c0028397023a32220a1c0bb000a0e5c296814282a70014081806d12ea167c01a8177028e054a0bbc1f907d9054e1bf822d11320c6c136840c820702ec08183bb028e054a0b2c8251229047618d840d0b7e07aa061c89913a60dbc1b9831b02ca103406184771389040e00283970206002c05d861d028e05dc2cf81ad031a0f9408e84ad162906b60818005035a1d4c2b041ad8c2606fa0bbc00500da0e5c4ba85a304d206d40bb84ed10de32620a3c599028d001e0f4800703d9040e05d81030b320ef40a9c4c3000a0e5c0a9836504ae13940e181791931054e0028560820700140368102828f00142c98072822b045457340bb817616840a980bb828e02ea0d2c59d00e502ee00284eb034a21bc05d41538b3217620a3c177000a01ca05dc3970175050e0ba81791935046636b89e6822705e464440f18c92076205dc1c3190902ae57682f480cf023404386b10fdd003e32686490c96002c52a8208800b003c1a7800504f206dc32f400f82b60016002806706a206dc0078237108e054c261400f837a019c0db8351000a13941a28517023a130c5a0814704fe2e74344860d02261cbc0dd85d5090e2d3c11c800f0759019e00281bd0d5500160028351037a06dc127860704fe047412b86050bfe08c411c83ad030e05f400782f5043d0016033834f000a1464055855f07b21f8408c4005836e0d3c0de829d00ce187405d855d0abe09e40028564817706340fa83e480cf02ac16684fb037a23bc00280ab01e202ac1a787c101760fbc010803509f606f447785510402164c3a281c904c20a141178c0f18c231ec61f806718e503c62da880c815706dc05585a3069e03c40094103956a29ac2378a9c815706dc05585a1077102ae05581430205063628b851907c9050e1a8824f0b36180c3038a5904fe04741f241038156040c2ce8143023a104c119830e8287167405581b704b20f940028534820702ac28b85190b3a0f92055c0ab036e0ee41a884c3046d02ae11e81b7069e130c0de8257000a1cbc2f683ad0156040c2ca85ff0419040e055834f047a130c0db81bd04ae001439785ed075a040c45f85970419040e05581b3069e08f426181b7037a095c002872f0bda0eb41bb85b1030a165c12086a3078a0b7c11140ab869e08f426181b7037a095c002872f0bda0eb42d885e9091e0eac10885a1098606f41bb81bb035e2d9c12b8013067e047c1c88103021e06140c681e70156198411480c9028606b420d81d2842308f40db845d0aaa08c412c80050e5e17b41a78cdf0b2e084211ec59d069e16840c388bf002508ce305848b00c20e941f441ff90b6213c2378854822707fc04683bd0225088e3588a6b14da088c3bf41ad8a5a087a0bcc1ad02f1044e331811282870894119814318a630dc1528c56846730fc64782a51929089663981431895088e5368a610a4a297a10fc175192502ae42c885710a62144055884e84230bf40e4420f98be30e41378c66841b06ac10a420988921f7a033c27100cd07de15d831282eb05d417f841d153d079e3f987fb0fee1cb44014003807a00ec00141d3981a30642d28c16835b23e40d641c984460eb20a9c4a907ae054a0dfc6110799044e089827e81e30bec31c80f0835b24d455b41ab818e2ba2007c1ad001e031c1cf418d950a29dc559872d153505e64798ab282df1d443b085f1087e2cb205ec179006d02ae23e81be80db02f41b4806d06ca05bc05e80aa82df25e405ec0bd081a01b41b2816f017a)))) (q (q (q (ReplayFast.packedGroup 6 0x4260718c6901be302c084817d0a5604fc62240fb81f6005a0bbc0ad18ea03b40c98197033231646258c6b065618d208ec0df01b630e4056811d18e904961de8c70815b03b4308860701622eac5d680df1816049463680ad027a01bc6258225027e14fc7048c44815b02b405a80b30c8e31a405886451872037c60581830a55049605880b3016a191461c80df181602b43238c6901da04940a4c26504ea09ac62f8c6703a20972092c42f0291042607686070c2602cc5d5826504d6042463340ed81da04920acc685080602ac05f40ed815a02d407680b30c8e31a406f8c0b02b209dc295415981be302c0ac8c73027a08940a28c4501621a820acc0ed016a029a076c0b517562eb40bb815918de03b410a81d519a9056605880b3016a31d43228c39031631c40ac80b1016602d43228c3901c631a40c080b1016602d43228c3901be302c0a4c1490a51062e0718c69016202cc05a86451872037c6058451076a10ac0c184590d161a1c6d084af17021474207418381660606132827504d6317c3898c6682ef31d406d8c3901be04760bb811d18e105de06f8c0b007611443d88159816a109c2178ac918d9055e605871b18bd04de334834a824b036c61c411d981600ec228887a817f06cc638409d98b2055c625406b817e319a01ac09d0a0100ce1a381bb02b20eb2018c5990b422edc2ec8136801f07f401240098b3e003c0c18008801f07f42004009801206e428c87e1027a0274132800f023a01d40da88ef15fd003e2af88088013003c01a803300420022007c00703fa003c018809d0c320a3c40a400f813a16dc186800f07c21464035841710120f74669812506b2062a035c5b70c320b4c375400f80d62a4c04e8619177e2d2400741058e921e74339891b020a13ca0bac3470e1505a631585c11555020e04186ba82cf13bc296411b823617820a9c377176d028e0518007128d04ee09d8007127504ee1b689d8822723bc089861b08b6122c364805b080e210a099c90503ca2252095c94b023f0db44f441118c7e0e643118aac81e3039c0954003800601da069c069010a11546d440bf839e001c10540b98a2216c408f85ee815f02ac390853281571134214856681332a9c05c8a6c8123085412080b5033501ce093819d026a007401980fd037e0faa036c637049d008e011806d00e600940fe86dc80e7186440a406d80460d1c057816880d70b840fe813280b3143405540518c0a0442011c1bd00460d1c275829d00a201ac2d185630c7208840a9834718e60e441d08317075231fc14b821711ee1b8c02c80ef0cbe172a02ccc7318fe0a5c607824901a60b2c132871300b22db2035c39307220d1c1d082eb037631fc064806b181e03bc32f8c3f18c20c9c19d8d1b052a31ea035c44b18fe178c5ef83a101a601ac63d8d1b04ca0b442d98bbf05aa0f94364892b0dc2323461f8c911a1610b2035c0d300c60c5c041821d052a2e6463986e10dbe1ea468584b118aa02440c78c3f02fe316a028c34700a227c42d14051868e05da011c1bd068e18dc0a985a10b3233b430b831709ca02fc1bb8391072601ac09d86cf0a2e06ec06480510bb22d6c0d78339060601b4170824903c20a1c0f780730836026436681791882304463e8c810076008a04cc94506da284450a8a1b0eba2872039c52d0bb205e40ba8c9680db0d1c67684e50a2e06ec028806d02cd01460b688eb00a101ae05f8393072233b427283470c6e054c2d085990c2e0ca4114822f0a2e06ec06485d9031a01ac0e9828901e20264223406b8bb21b3c28b818100e616ec296806b0c2a26bc23640bf868e02fa0dac50f09c504761ee811c815f16dc0fe82ab11ea02ba0b4c59f036902f61dd81f280db18dc0b481530416016403640738a2e0b4c03985ba80fb01f405e416582ca099a0e9cbb7026e16e43ab41af80de339c09a40bf835e02fc05ecb3d15f1026e5b480aa80d7123425084a300d501ce24481af0e3e01cc05583d7017901ae035809b090d059e0b38248827718dc30b81118c1e184c5a640738da21224284871f022200dc20c807305ce04ec22041bf8d260fa416441b5836a22341b78920836b0dd411541ad91be07944a541a98a42096a0d2ca6507a229d202ec05d041506365ad88f50669060e122823f026505de11086390562290c5e2415987220322078c18501e1054e018830104362c8a0a4c8210695050e3d68b2c8277146421e8a3c824b296c22441238c760f7c092411f8b7a05ba08ac689171d041e0d4810682270c9447741099b8e076a083c11f0cc903c611483c281870db44fa40bb8ea20f440ac40b987a229f2012c025000e26a2051c36d13c901b628b801d0236121a012c06d05c2009203ec19d066501b6036807d004b06f4012407d8b6e0a2c1488347036e03bc47a824880db001c03e80bb00da167405c80a3063a041c1b6896308de25aa051c59d014502ee03e80070176167405c8149063a164c078836d018625ba083c90708de242205dc06d0c32144c2ce80bb017216dc3288311027502ee03e800702920c2a05cc07d000e0c2a03ec0070c4e048c08985b700da050c03e859d0c7e1e0c27f85930556249c05c824b011e04741e780bb020e110c0bb894d06da27b2083c94502a60db44f740bb8c4e18fc3c08ca90176041c1b6895d12661f8a083ca171412) (ReplayFast.packedGroup 6 0x349c685875918e211842318c6f18ea0fcc25b801718e5000e01f8c45008600ac0018c0b01220d8a001c0410366000a049c3bd10fe32fa001c079000631cc020803f188a010c0158c6f0126109c04e810d0d4a102c5ca8c75096e14ec26e409d808201e41de8093084e0154416409398de113c0018c7301a200fc62280430056024c345868f0966100c0868473099204ea03fc1b318dd010600180d1007e3114021802b18e210ac049868b0966043403c802b007e31140218c7318e210ac0208c0b00aa124c06880930d1e100c226808f08e613243728c6f07760fac1f385b50619000e03f8c0b01a200fc6228043011e00ac0018091812214aa03fc17b00f331b434a868b096600ac2ed8c0b007e311402180ab18e602b42498495013a042c03f8c6f00f2058c272407f8d2a1a2c3808da10d0e10bc03f806907620e3400883d5070a18bc0f182f70eb5027601f8c4501ce03a404e40ad8d2a1a2c25980d1008602b400a810c81571a5434584b301a2125c33680150159025e6058c5f00562cdc63440918cfa1bc41ba810a80f301e41dd809100aa0fac2c98b2e812301e41dd81b318e2024460580d5007e311401e85390056025c5e08cc8812f01e40fd83bb036631c4048806f067a31dc59783fb018e02542f185e518d2025c05583e5004a164408140ab8a220ba42dc82ef0b32245a04bc3bb00b6204a048c42708560f9c02d8c3880df0eec1fd846718ea03145978bab175a31cc09d84b9189615f42ba81b900dd01e603c8c6d0a7202bc605816309d21664048408b96f6362c0554079837231b4639803f188a125c015885080bf31cc01f8c45092e00ac0dc8850807f01e40ad803f02fa06c40de8c590116302c066806300fe017c02b844f089a02fc637405f981600ac33d836280af063c01586a7005212c41af817105260e0418b839518d501061b180cd0d7900fe020805f008231cc4778c73007e31b4058813b012e015c63785990d45025e29684ef0056302c5bd867b095e14cc6388463012d02c663a8c730bea312c25c813a807f02c40208c7304ae00fc637813b0976052c62540b18082017e0ae84e4807f010402f83bb07ce17ac28c87e1007e010402f85eb0ab60eec5d58bad01ea15f4120403f8082017c2f583bb07de0f9c090815d02b602f462f8c730776109c605803f0d2e31d4228853b0f6101060158041022e215204dc4b90165010604d8c6f01620eec0208c730a7602ce34b8c748163056c605804118e6026c6378c6d0e8e027c057c02b02b22dea04dc04118e6026c09d40578976015c0a68c4a813f14ec6718c74813712ec045c5f51895015e25b84bb18ea345c62540418082109c02b4041895231b4249802b0116057c020408b895231b4249802b012a162c020cc0b00822dec33e83f1040e0f4c63783b3017d015e2548c6d094e05740158095175a213c27581ff085e30e402b867f013d01f6015852d10e231d203cc1851871014e34d84ec808b05b400e813480772eac5d68650805700ec637844f00d200ac09e809517562eb40c2817f0312311462c8045181604fc0a28c4b18e6067402981c500f20194045813900a201f416084e681170674043813d0272041c0114079827a06740c98c750be603f404d852c80cb0e8460580d517562eb4328805b012a175421e8c5f03ba0a141408c691736319a029c02b030a31140228c0b028a31cc06a817f18b2062401d8c6f089e01a404a8bab175a14fc63a86510326014c636805b0baa10f4142809f02ae31a4140866907fe319a029c02b02fe31640c28c45008a302c0a28c730a7e31d40c98539027e312c0ce803d007603a40408c6f076203542278079170e1ec41c38685052610a435784030c8a31c423c84650b8a31da022c0f3005500ee015813d01de00ac01d8185188900ee605803b18da04f409f8c4b033a2da462c8bab02722eb402881b30d6a04ec638846718ea09342788a970a4202ba01dc02b027a2eac5d68185188a04fc0a28c4b18e6067407d813900a23354597402b808a31b401d80c50d1a00ac625803b034231d463784bf027500ee01d802b18962eac04a813d008a31b402988eb181604fc622878718d606540328c3901a22eb40be856518b203ac0458c7508a20a7c63382a904fa097a045c0d100fe025434c8c6f089e0a7c63382a9011604c463b8c71054e26143ac40539a020cca015c13d033a04d40158bad02722da42fa8095000e008c32d403b808a31b409e809511d6011463682490abe01846058c390076109c215812507d100ee01d85230cfa342c0688092808b30e40228c0b020219f46858694808b30e4058802100a6011462f4047802e312a022c42f008e034409e824518d20114345868f0e02100c16c8c77067a31bc2278709040e11cc63984930a721392058c13d012a05b2056c42f0425025607680b5016202cc32280e3187231a40a480ad0d1602c405980b50c8a30e406f8c0b0076036c06586d508b202546368c71084e1ba2056c0ad188a02c405980b50c8a30e406f8c0b01da19a41b1813f028a312c07d8c72815b02b463a817d18b2064c07680b1016602d43228c3900fe037c605803b01c631a40568c7508a226cc14c829518d60acc63340db89de02b463a80ed01b630e406f8c0b023a14ec639817701f6312c09b8ba70212316209bc1370d71)) (q (ReplayFast.packedGroup 6 0xa60148ced0d7d00a6022811f0b3e093c014861f05e600ac09d8545035214844d887990f3e37f425584b50a7900a60de8028808b16645568045037a00a4022859919da011c3858377133204ec17981b7040a0062023c0450b320b6a022c0070b32250a021c357049d01062688071192500fe02081b9007d010601f81b7000e1a0c1b88c9e807f0064269813a807b18a400a403b8faa251200cc2e5003100de004807a806b048c087402b805628b4002856a8057001c2c4402986da2772012c5490fb900763ec87510ee21d3c65485c3122a25dc40e83890bcd00660038832802f14642dc8034802b1704082400f8012003a008c37d1959003600380c3129d000e350813501fa0b22000c01118e20004636800d181600ac5bd808b0cf619f429c84af002a14cc20e8c74800300fc0008bad165e005c639806f000630e42cc8112802f00041dd83fb067a2cbc5d58bad002e03ec0aa816100a2335200bc00108ce31d40068c0b01aa31dc225803f188a00f40088c71010a00ac6258197002e31a414d8ddc802f00042338c751896065c0068c0b01aa31dc06280c700c600446388085007e311401580170cf619a435382bd01e231ac18b8784802f003460580d5007e311401e802b00ed00360148c730002005c1dd809500aa05b40a88c4b013600fc62280e7002231c422680850056003411f824518ee317c634829b01ae179439e8653032e06546338c7518d6119c27a4017807e3114636804b002231c41d98429005231cc24b83d30e060294015801710a2054462580e70cd9005e636801118e200a4639803f188a012c24b87ad09de10a4000851508a6027c5314001800231bc0088c71007e31140158b8116a21a1400c8c0b007a0702000c001033a0044638803f188a00ac00c8c0b007a007400b8155008e00ec07e8c59004a14fc63a819309e203543d3401d8032302c0008c6f18e612dc63a8037003a34240dc8c6f000630e402d804518d900de6378c73096e31d400c8c0b0002067401f8bab175a00dc0dc813900a201b43a68258806f00040ce8041000203f401f8c45007a00446388c6f076a01a4042802b000630e4043817f18b203a406a804500ee31b433d83bf070a071c01b40418a5a000c0208058804b016403e4019804a00066378c4b0032000425d8c730053058c07780428003312c00086a90de2006401f8c4501ce00ac11f8c5f00921b12000c01118e231bc6258001076a115400c803f188a039c0348085005604bc440812d17720c5c63a8c5918d608fc62f80490052104438b838b03961bf46334029812a022430080110dfa1b3200ccc4b18de0044638803f188a00ac605803d005200645c04029981600046258c6f097e12ec63a8c730a7e068401f8c45007a00446388c6f076a115401580d500ee19ec3428d27095e100c5d1839d082200a423a404583420044638845500562dec06a867b0d0a1b6c2578403073614cc5c880298b7e13bc6ba8c768003000462540198e1a2d4466c868509f22d7a000c427007e3114073801118e231bc1da8069010a00ac04a842b085230e463681dd02fe062462c818f0052035406b8c0b18d205ec13d828318e6319c62f84bb0002072c00c4029831e00fc62280e718de004463880290d5235f469f80d302e60a4c2788c75034219142358c7705360a84634827b18cd00a60c7803f188a039c0088c7118de1154034808500562d7c44084bb18ea31cc0d0817b181600f403b806500ae19ea00acbb502ce14ca008c07f005600a4636804518162dec34284030cf6349c33480d500c6000c61c80150022013c62580170076067400e8c590102017c0c98c7508c6029a02fc44f011a02546d482930192119463b80830b8a0a6c633821918d2109c06e404f889e0054023802b005231b40228c0b16f619ec353866901aa018c04a888118ea14fc0d3813118b20a4c040818f1b51011e01f8c4501ca039c0234045800630e400a8095009e3312014c0290087000c61c403b81f2005a014c05b012a10dc0ee83bd175a0f9c28782dc802b00fc0018c39002a013c022802918da10dc04940298086316401d8c75032600fc62280e918e600ac1e784970cda116c34e86a50052102c0b9853b09ba149402f8ae0808b00ec63a8c7318de12dc09d4015807631d42028014807701140018c39087610e401d4045972a31b41e48463007e31140218c5901d2000c61c8c7300562eac5d6866d0d3a00a40c487df06460f2c27781730142063c0c883f5189631ac60586ad029d010e0018040802b302c06a8014808305fc61c4025812a06740a88044802b31cc638803f188a302c01e8063005614ec2288077178619ec3408d2707fa009400a8c6d066e02bc63740258e82349c228853b18e200ac230846518de31dc25b83f70ad2170c1f984df0b8a18fc29383b708661bba00acc730a76302c228802b007e311401e80770d0a100c23984270cf61a9c0a08c4b0d020ff40468063012a1ba439f819d01920a4c2198c5901f20f9448681b30cde31bc01284b709bd000e0208c690006302c03c801500c200ac2af852b04ca09ac03540418472005600a8003807e311400180e7189601e404a815111d5005600a8c0b005614aa00ac097181600fc622800301ce312c0748c590346005407280d10086023c0158095041e197403b867b0cfa) (ReplayFast.packedGroup 5 0x35c013401f800a007a00dc0050db9003e00386dc8007000c005c0070255000e005800f004200e400d87830ea2008c3ea85f1009a0f3c3108761000e1b740678937039a2df400180a3149e182c168400b801e008400d87830ea2008c2f883cf0faa151c3108761000e0db41838dfd08f61b744d480cf001606f45274023800e007e4d18944801f008400386dd001e00aa00cc01f127d000e00d87830ea21e046548761092604ec01180a3000606e400c40238be217040b481428043279c003858c8027004c242401188d22772005c9d50176275a001c5970046144c2a8800702221e0c3c487510842000c00581e5004217c4008802f0131008646c8a7705c6169c01b8a668023008c0f181e50ec21d442a385f10022235c01681a480230c5c2e48267195a16ac15188f10d9637242bb400b82221e0c4a58939128a250c2d385c9126e16c40b7400382221e0465487830ec2001c001894b128a250c50089b70a3610145a7813b0a4a24f2001c1110f06008c010813d03ca000c11d85b305a20b8c0b5864900862d5c03a800b068e19da001c02303ca144c00385b1005e00cc0088347000500ce46c88d70b9205ba008c5b105c624bc05c85bd13c60044518402f835a2acc016c2e30171008600381e10b2e00843c181108047001c0108783003500863a8803b0faa268a00fcaf5128d0076009801c803700fc3214013800e1eec1b687d080070bac1d085e3027a16842ce801b0026007c18b81bd13e2000c47784ed024e31fc607832b065a0cc40008249043a31ec0e7818c800706f403a813d004613ac03980b70006049a00fc13d0b42006c00980750b2e167417581bd02c2049c2768053074a0b4434481150391004e00f859d0025007e010801f13e1008630d81bd11de030200fc0750b3a007c0c386510b6601740168022803f06140c382eb04920ca4197819f06ee01d42cb859d0742194467485b1003e06f447784ed187e318463f80ff1929007e10d8075003e008425280670045008630a81190585007e10d8075098e12a42518615005e26bc023803308da1ac428d8a6b0efe29b200dc13d01de037c475801b0a3209ca00dc23f027a03bc19380df02da007c130802111d601242d08235062a056c077832700360bac1d081bd00a6010401a4049827a168411f80ef064e006c11a82eb0742031c05a825f11d6162c0de8053008221bc2e54047878e075c2c2854e808703bc070816c806b036435880350b95010622d87b503be046a014c35b000e00a46768905005201040218832808300a44a5813b025200a46768041037a24fa020c13d0a420102014c5a10052028a022c59f0055))) (q (q (ReplayFast.packedGroup 4 0x262b1801f02f2028c00580010006185c4cd8009131a005407b899508ee0b4c4c940158bb22f8c48e835b03850026051800b001e002400b802a8027000c01881c28003000400980070f65004e4d280018c9e192c001801b0002004c33f85b70b72266c0158ab3002a1664554401594ce1ffc0518265000600a400e8a0314ee11bc2708a9a80270004002894516560006010800306b60004009802a800300040018027002a1664002836d12850056001801b005200545db82e10f1a067c3ba81ab073e078427a82b7051202a412440278002001412840238b32000a000c0010043028c00fc5a1000500060008015800600a42638005002600ac4a5854706ea237c2dc8a6d08de2a7c270813b055a29f2009c59f0005000600180450036000400283a1000616644cc89430c5a0dd400a815311ad00062a385510b82178c00d80050742000c2b186290bb200f41bb835b176e1e341d383ad0b7604cc3a88761057e091411784270be21e8c58185e71822000402681cb0ee61dbc03183190a061414654856f0026195425e83f880370e84327864b0006006c33f85b7014600ac2cc817506ee007c01089e9007a2782010c01f003605d41bb80030692192c327867f0b6e16642ec817905c2320401580a3062e00141d0836d1296250c31481651236) (ReplayFast.packedGroup 2 0x407b80090ac6007c0bc80a30016005400b801b000a1b3c0068a6714c2298c49b8a5d0a92147c23f842512ed00362b181790016051c00280a3001a28e4545400d8a9211dc012893f001a1d8c23f8b18803728c45148a2b08ee288a00bc00b06e2195c3cc8761000e251449b8025127900560008b8b0005)) (q (ReplayFast.packedGroup 1 0x400487570ac6001400385d902f2000c000800901ee00641b6801080130d345f14005801e158c00f85d902f20014009891c800b000400187570006) (ReplayFast.packedGroup 0 0x46000400382551285000600185a10ac600142ec81790006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29135 : (runProg 6 (evenMask 217) (s29135,get4 s29135 0) p29135).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1.H1 := by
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4497 := (m.poolC true [35, 52] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4533 := (m.poolC true [37, 50] [2] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 52] [2] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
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
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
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
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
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
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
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
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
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
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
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
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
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
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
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
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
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
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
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
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h36 h40 h64 h78 h80 h84 h93 h100 h107 h116 h117 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u104 := (R u40 Z2030 40)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have good : Claims4 f s29135 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4506 u36 36) u100 100),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z905 84),(R (R (R Z5558 u93 93) u107 107) u127 127),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R (R Z1816 u100 100) u107 107),Z6708,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,(R u121 Z2953 121)⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z5195,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1112,(R (R (R Z5673 u36 36) u100 100) u107 107),Z1112,Z1112⟩,⟨(R u57 Z2095 57),(R Z7696 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3355⟩,⟨⟨(R u65 Z431 65),(R Z5313 u93 93),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1276 121),(R (R Z5859 u117 117) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2345,Z3635⟩,⟨⟨(R u80 (R u78 Z682 78) 80),Z5437,(R u80 (R u78 Z682 78) 80),(R u80 (R u78 Z682 78) 80)⟩,⟨Z1564,Z6248,Z1564,Z1564⟩,Z2651,Z3858⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z4719 u117 117) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z952 84),(R (R Z5586 u93 93) u127 127),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z1921 u117 117),Z6888,(R Z1921 u117 117),(R Z1921 u117 117)⟩,(R u57 Z3019 57)⟩,⟨⟨(R u7 Z304 7),(R Z5225 u93 93),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1145 7),(R (R (R Z5694 u36 36) u100 100) u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2164,Z3415⟩,⟨⟨Z490,(R Z5338 u93 93),Z490,Z490⟩,⟨(R Z1365 u28 28),Z5984,(R Z1365 u28 28),(R Z1365 u28 28)⟩,Z2407,Z3690⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R (R (R Z5453 u36 36) u100 100) u127 127),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1606,Z6380,Z1606,Z1606⟩,(R u116 (R u84 Z2710 84) 116),(R (R Z3927 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4822 u93 93) u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z1013 84),(R (R Z5621 u107 107) u117 117),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R Z1972 u104 104),(R Z7000 u28 28),(R Z1972 u104 104),(R Z1972 u104 104)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨⟨(R u71 Z329 71),Z5242,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1184,(R Z5713 u117 117),Z1184,Z1184⟩,Z2210,Z3488⟩,⟨⟨Z550,(R (R Z5357 u36 36) u100 100),Z550,Z550⟩,⟨(R u84 Z1422 84),Z6060,(R u84 Z1422 84),(R u84 Z1422 84)⟩,(R (R Z2501 u104 104) u128 128),Z3750⟩,⟨⟨(R u80 Z803 80),(R Z5511 u93 93),(R u80 Z803 80),(R u80 Z803 80)⟩,⟨(R u65 Z1695 65),Z6464,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2827,Z4308⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4849,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R Z5655 u36 36) u100 100),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u71 Z2016 71),(R Z7527 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3320⟩,⟨⟨(R u71 Z366 71),Z5260,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u84 Z1219 84),(R Z5773 u127 127),(R u84 Z1219 84),(R u84 Z1219 84)⟩,Z2280,Z3546⟩,⟨⟨(R u80 Z589 80),(R (R (R Z5419 u36 36) u93 93) u100 100),(R u80 Z589 80),(R u80 Z589 80)⟩,⟨(R u30 Z1450 30),Z6160,(R u30 Z1450 30),(R u30 Z1450 30)⟩,Z2611,Z3803⟩,⟨⟨Z864,(R (R (R Z5527 u36 36) u93 93) u100 100),Z864,Z864⟩,⟨Z1757,(R Z6560 u28 28),Z1757,Z1757⟩,(R (R Z2877 u117 117) u127 127),(R (R Z4407 u93 93) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4603 u107 107),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z910,(R Z5563 u93 93),Z910,Z910⟩,⟨Z1879,Z6760,Z1879,Z1879⟩,(R u121 Z2958 121)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z5201,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1123 u94 94),(R (R (R (R Z5679 u36 36) u100 100) u107 107) u127 127),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u121 Z2115 121),(R Z7740 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3373⟩,⟨⟨Z456,Z5320,Z456,Z456⟩,⟨(R u30 Z1305 30),(R Z5867 u127 127),(R u30 Z1305 30),(R u30 Z1305 30)⟩,(R u126 Z2380 126),Z3644⟩,⟨⟨(R u80 (R u78 Z693 78) 80),Z5441,(R u80 (R u78 Z693 78) 80),(R u80 (R u78 Z693 78) 80)⟩,⟨Z1571,Z6264,Z1571,Z1571⟩,Z2657,Z3862⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4774,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R (R Z5590 u36 36) u100 100),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R u40 Z1925 40),Z6892,(R u40 Z1925 40),(R u40 Z1925 40)⟩,(R u57 Z3029 57)⟩,⟨⟨(R u7 Z314 7),(R Z5229 u93 93),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1158 71),(R (R (R Z5698 u36 36) u100 100) u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2177,Z3424⟩,⟨⟨Z503,Z5342,Z503,Z503⟩,⟨Z1378,Z6004,Z1378,Z1378⟩,Z2425,Z3707⟩,⟨⟨(R u71 Z748 71),(R Z5473 u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u80 Z1640 80),Z6408,(R u80 Z1640 80),(R u80 Z1640 80)⟩,(R (R Z2740 u54 54) u61 61),Z4192⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4829 u107 107),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z1017 84),(R Z5639 u117 117),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1976 u104 104),Z7211,(R Z1976 u104 104),(R Z1976 u104 104)⟩,(R u126 (R u121 Z3156 121) 126)⟩,⟨⟨(R u71 Z333 71),(R Z5246 u127 127),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1202,(R Z5731 u127 127),Z1202,Z1202⟩,Z2243,Z3498⟩,⟨⟨(R (R Z571 u16 16) u28 28),(R (R Z5361 u36 36) u100 100),(R (R Z571 u16 16) u28 28),(R (R Z571 u16 16) u28 28)⟩,⟨Z1427,Z6080,Z1427,Z1427⟩,(R u57 Z2518 57),Z3760⟩,⟨⟨(R u1 Z814 1),(R Z5515 u93 93),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1703 65),Z6492,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2836,Z4340⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4863,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u30 Z1078 30),(R (R Z5660 u36 36) u100 100),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R u71 Z2022 71),(R Z7578 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3324⟩,⟨⟨(R u1 Z392 1),Z5274,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u84 Z1225 84),(R (R Z5807 u107 107) u117 117),(R u84 Z1225 84),(R u84 Z1225 84)⟩,(R (R Z2292 u100 100) u107 107),Z3568⟩,⟨⟨Z599,(R Z5423 u93 93),Z599,Z599⟩,⟨(R Z1473 u61 61),Z6184,(R Z1473 u61 61),(R Z1473 u61 61)⟩,Z2630,Z3823⟩,⟨⟨(R Z886 u20 20),(R (R (R (R Z5531 u36 36) u93 93) u100 100) u127 127),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨(R Z1761 u100 100),Z6580,(R Z1761 u100 100),(R Z1761 u100 100)⟩,(R u116 Z2905 116),(R (R Z4422 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4646 u127 127),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z935,(R (R Z5573 u93 93) u117 117),Z935,Z935⟩,⟨Z1894,(R Z6847 u28 28),Z1894,Z1894⟩,(R u121 Z2962 121)⟩,⟨⟨(R Z268 u14 14),(R Z5208 u93 93),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R Z1128 u94 94),(R (R (R Z5683 u36 36) u100 100) u117 117),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u121 Z2128 121),(R Z7755 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3382⟩,⟨⟨(R u78 Z473 78),(R Z5329 u93 93),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R Z1337 u94 94),(R (R Z5871 u117 117) u127 127),(R Z1337 u94 94),(R Z1337 u94 94)⟩,(R u126 Z2388 126),Z3651⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5445 u36 36) u100 100) u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1584,Z6284,Z1584,Z1584⟩,(R u116 Z2694 116),Z3868⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4783 u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z1004 84),(R (R (R Z5594 u36 36) u100 100) u117 117),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6897,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R u57 Z3033 57)⟩,⟨⟨(R u71 Z320 71),(R Z5233 u93 93),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1167 71),(R (R (R Z5703 u36 36) u100 100) u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2187,Z3430⟩,⟨⟨Z519,Z5347,Z519,Z519⟩,⟨Z1386,Z6028,Z1386,Z1386⟩,(R (R Z2450 u107 107) u127 127),Z3716⟩,⟨⟨(R u80 (R u78 Z788 78) 80),(R Z5490 u117 117),(R u80 (R u78 Z788 78) 80),(R u80 (R u78 Z788 78) 80)⟩,⟨(R u1 Z1663 1),Z6424,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u126 Z2812 126),(R Z4220 u107 107)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4839 u36 36) u100 100),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1038,(R Z5646 u127 127),Z1038,Z1038⟩,⟨(R u40 (R u7 Z1986 7) 40),Z7244,(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩,⟨⟨(R u40 (R u7 Z338 7) 40),(R (R Z5250 u36 36) u100 100),(R u40 (R u7 Z338 7) 40),(R u40 (R u7 Z338 7) 40)⟩,⟨Z1206,(R Z5748 u117 117),Z1206,Z1206⟩,Z2249,Z3505⟩,⟨⟨(R u80 Z577 80),Z5377,(R u80 Z577 80),(R u80 Z577 80)⟩,⟨Z1433,Z6108,Z1433,Z1433⟩,Z2560,Z3776⟩,⟨⟨(R u65 Z845 65),(R Z5519 u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1729,Z6512,Z1729,Z1729⟩,Z2842,(R (R (R Z4375 u36 36) u93 93) u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4868 u107 107),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u30 Z1084 30),(R (R Z5664 u36 36) u100 100),(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨(R u40 Z2045 40),(R Z7591 u28 28),(R u40 Z2045 40),(R u40 Z2045 40)⟩,Z3333⟩,⟨⟨(R u65 Z415 65),(R Z5288 u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1235,(R Z5824 u117 117),Z1235,Z1235⟩,Z2310,Z3579⟩,⟨⟨(R Z620 u14 14),(R (R Z5427 u93 93) u117 117),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R u62 (R u30 Z1513 30) 62),Z6200,(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,(R Z2635 u52 52),Z3827⟩,⟨⟨(R u84 Z892 84),(R (R Z5541 u93 93) u127 127),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1779,Z6620,Z1779,Z1779⟩,(R u57 Z2939 57),(R (R Z4474 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4695 u117 117),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z943,(R (R Z5580 u93 93) u127 127),Z943,Z943⟩,⟨Z1902,Z6880,Z1902,Z1902⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u78 Z290 78),(R Z5221 u127 127),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u7 Z1137 7),(R (R Z5687 u36 36) u100 100),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2157 u46 46) u58 58),Z7793,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3388⟩,⟨⟨(R u78 Z483 78),(R Z5333 u93 93),(R u78 Z483 78),(R u78 Z483 78)⟩,⟨Z1352,Z5964,Z1352,Z1352⟩,(R u126 (R u78 Z2394 78) 126),Z3670⟩,⟨⟨(R u7 Z725 7),(R (R Z5449 u36 36) u100 100),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1602 u93 93) u127 127),Z6360,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,(R u116 (R u84 Z2701 84) 116),Z3882⟩⟩,⟨⟨⟨Z35,(R (R (R Z4814 u36 36) u93 93) u100 100),Z35,Z35⟩,⟨(R u116 (R u84 Z1009 84) 116),(R Z5608 u107 107),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1959,(R Z6961 u28 28),Z1959,Z1959⟩,(R u121 Z3059 121)⟩,⟨⟨(R u71 Z325 71),Z5237,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1174 71),(R (R (R Z5707 u36 36) u100 100) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2196,Z3445⟩,⟨⟨(R Z544 u107 107),(R (R Z5353 u36 36) u100 100),(R Z544 u107 107),(R Z544 u107 107)⟩,⟨Z1391,Z6040,Z1391,Z1391⟩,Z2454,Z3735⟩,⟨⟨(R u80 (R u78 Z797 78) 80),(R Z5507 u127 127),(R u80 (R u78 Z797 78) 80),(R u80 (R u78 Z797 78) 80)⟩,⟨(R u1 Z1675 1),Z6448,(R u1 Z1675 1),(R u1 Z1675 1)⟩,(R u126 Z2818 126),(R (R Z4266 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4845 u36 36) u100 100) u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1049,(R Z5651 u127 127),Z1049,Z1049⟩,⟨(R u7 Z1993 7),(R Z7322 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R u71 Z361 71),(R (R (R Z5254 u36 36) u100 100) u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1212,(R (R Z5757 u107 107) u117 117),Z1212,Z1212⟩,Z2258,Z3521⟩,⟨⟨Z582,Z5409,Z582,Z582⟩,⟨(R u84 Z1437 84),(R Z6132 u28 28),(R u84 Z1437 84),(R u84 Z1437 84)⟩,(R (R (R Z2586 u52 52) u54 54) u58 58),Z3786⟩,⟨⟨(R u65 Z853 65),(R (R (R (R Z5523 u36 36) u93 93) u100 100) u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1744,(R Z6536 u28 28),Z1744,Z1744⟩,(R (R Z2872 u117 117) u127 127),(R Z4396 u93 93)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z4882 u127 127),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1103,(R (R Z5669 u36 36) u100 100),Z1103,Z1103⟩,⟨(R u40 (R Z2055 u36 36) 40),Z7601,(R u40 (R Z2055 u36 36) 40),(R u40 (R Z2055 u36 36) 40)⟩,Z3341⟩,⟨⟨(R u65 Z424 65),(R Z5307 u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1248 57),(R Z5832 u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2332,Z3613⟩,⟨⟨(R u78 Z632 78),(R (R Z5431 u36 36) u100 100),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1554,Z6224,Z1554,Z1554⟩,(R u116 Z2645 116),Z3833⟩,⟨⟨(R u84 Z901 84),(R (R Z5551 u93 93) u107 107),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1791,Z6652,Z1791,Z1791⟩,(R u57 Z2946 57),(R (R Z4486 u36 36) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z4512 u36 36) u100 100) u127 127),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z906 84),(R Z5559 u93 93),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R Z1817 u107 107),Z6713,(R Z1817 u107 107),(R Z1817 u107 107)⟩,(R u121 Z2954 121)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5196 u36 36) u100 100),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1114,(R (R (R Z5674 u36 36) u100 100) u107 107),Z1114,Z1114⟩,⟨(R u57 Z2097 57),Z7701,(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3357⟩,⟨⟨Z440,Z5314,Z440,Z440⟩,⟨(R u121 Z1277 121),(R Z5863 u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2346,Z3637⟩,⟨⟨(R u78 Z683 78),Z5438,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1566,Z6252,Z1566,Z1566⟩,Z2652,Z3859⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z4720 u117 117) u127 127),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z969,(R (R Z5587 u36 36) u100 100),Z969,Z969⟩,⟨(R Z1922 u117 117),Z6889,(R Z1922 u117 117),(R Z1922 u117 117)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u7 Z308 7),(R (R Z5226 u93 93) u107 107),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1146 7),(R (R Z5695 u36 36) u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2166,Z3417⟩,⟨⟨Z493,(R (R Z5339 u93 93) u127 127),Z493,Z493⟩,⟨Z1372,Z5988,Z1372,Z1372⟩,Z2408,Z3691⟩,⟨⟨(R u71 Z742 71),(R Z5455 u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u30 Z1608 30),Z6392,(R u30 Z1608 30),(R u30 Z1608 30)⟩,(R u116 (R Z2713 u100 100) 116),(R Z3996 u93 93)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4825 u93 93) u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u116 (R u84 Z1014 84) 116),(R Z5623 u107 107),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨(R Z1973 u104 104),(R Z7043 u28 28),(R Z1973 u104 104),(R Z1973 u104 104)⟩,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨(R u71 Z330 71),(R Z5243 u117 117),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1196,Z5715,Z1196,Z1196⟩,Z2212,Z3489⟩,⟨⟨Z555,(R (R Z5358 u36 36) u100 100),Z555,Z555⟩,⟨Z1423,(R Z6064 u28 28),Z1423,Z1423⟩,Z2507,Z3754⟩,⟨⟨(R u80 Z804 80),(R (R Z5512 u93 93) u107 107),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R u65 Z1698 65),Z6468,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2830,(R Z4316 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4852,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R Z5656 u36 36) u100 100),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u71 Z2018 71),Z7535,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3321⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R Z5268 u107 107),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R u84 Z1221 84),(R Z5791 u107 107),(R u84 Z1221 84),(R u84 Z1221 84)⟩,(R (R Z2289 u100 100) u107 107),Z3547⟩,⟨⟨(R u80 Z590 80),(R Z5420 u93 93),(R u80 Z590 80),(R u80 Z590 80)⟩,⟨(R u30 Z1455 30),Z6168,(R u30 Z1455 30),(R u30 Z1455 30)⟩,Z2613,Z3805⟩,⟨⟨Z873,(R (R (R (R Z5528 u36 36) u93 93) u100 100) u117 117),Z873,Z873⟩,⟨Z1758,(R Z6568 u28 28),Z1758,Z1758⟩,Z2878,(R (R Z4408 u93 93) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4624,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z915,(R (R Z5565 u93 93) u127 127),Z915,Z915⟩,⟨Z1885,(R Z6808 u28 28),Z1885,Z1885⟩,(R u121 Z2959 121)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z5205,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1124 u94 94),(R (R Z5680 u36 36) u100 100),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u121 Z2117 121),(R Z7742 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3375⟩,⟨⟨(R Z461 u14 14),Z5324,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5868 u127 127),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,(R u126 Z2382 126),Z3645⟩,⟨⟨(R (R u78 Z703 78) u94 94),(R Z5442 u127 127),(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨Z1577,Z6268,Z1577,Z1577⟩,Z2658,Z3863⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4775 u107 107),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z1001 84),(R (R Z5591 u36 36) u100 100),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u40 Z1928 40),Z6893,(R u40 Z1928 40),(R u40 Z1928 40)⟩,(R u57 Z3030 57)⟩,⟨⟨(R u7 Z317 7),(R Z5230 u93 93),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1161 71),(R (R Z5699 u36 36) u100 100),(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2183,Z3425⟩,⟨⟨Z514,(R Z5343 u107 107),Z514,Z514⟩,⟨Z1379,Z6008,Z1379,Z1379⟩,Z2427,Z3708⟩,⟨⟨(R u71 Z749 71),Z5481,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u80 Z1649 80),(R Z6410 u28 28),(R u80 Z1649 80),(R u80 Z1649 80)⟩,(R (R Z2741 u54 54) u61 61),Z4196⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4834 u117 117),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1023,(R Z5642 u127 127),Z1023,Z1023⟩,⟨Z1977,(R Z7217 u28 28),Z1977,Z1977⟩,(R u126 Z3197 126)⟩,⟨⟨Z334,(R (R Z5247 u36 36) u100 100),Z334,Z334⟩,⟨(R Z1203 u20 20),Z5733,(R Z1203 u20 20),(R Z1203 u20 20)⟩,Z2245,Z3500⟩,⟨⟨(R u80 Z573 80),(R (R (R Z5362 u36 36) u100 100) u127 127),(R u80 Z573 80),(R u80 Z573 80)⟩,⟨(R u84 Z1428 84),Z6092,(R u84 Z1428 84),(R u84 Z1428 84)⟩,(R u121 Z2541 121),Z3762⟩,⟨⟨(R u1 Z817 1),(R Z5516 u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1704 65),(R Z6496 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2837,(R Z4355 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4864 u117 117),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1079,(R (R Z5661 u36 36) u100 100),Z1079,Z1079⟩,⟨(R u71 Z2023 71),(R Z7588 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3325⟩,⟨⟨(R u1 Z398 1),(R Z5278 u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u84 Z1226 84),(R (R Z5811 u107 107) u117 117),(R u84 Z1226 84),(R u84 Z1226 84)⟩,(R (R Z2293 u100 100) u107 107),Z3570⟩,⟨⟨Z612,(R Z5424 u93 93),Z612,Z612⟩,⟨(R u62 (R u30 Z1504 30) 62),Z6188,(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,Z2631,Z3824⟩,⟨⟨(R Z887 u20 20),(R Z5534 u93 93),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1762 u100 100),Z6592,(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R u116 Z2911 116),(R Z4455 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4648 u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z938 u20 20),(R (R Z5576 u93 93) u127 127),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1895,Z6852,Z1895,Z1895⟩,(R u121 Z2963 121)⟩,⟨⟨(R Z269 u14 14),Z5209,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1129,(R (R Z5684 u36 36) u100 100),Z1129,Z1129⟩,⟨Z2136,(R Z7763 u28 28),Z2136,Z2136⟩,Z3384⟩,⟨⟨Z476,(R Z5330 u93 93),Z476,Z476⟩,⟨(R Z1339 u94 94),(R Z5872 u127 127),(R Z1339 u94 94),(R Z1339 u94 94)⟩,(R u126 (R u78 Z2390 78) 126),Z3661⟩,⟨⟨(R u7 Z720 7),(R (R Z5446 u36 36) u100 100),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1585,Z6292,Z1585,Z1585⟩,(R u116 (R u84 Z2696 84) 116),Z3875⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4787 u36 36) u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R (R Z5595 u36 36) u100 100),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1955,Z6898,Z1955,Z1955⟩,(R u57 Z3034 57)⟩,⟨⟨(R u71 Z321 71),(R (R Z5234 u93 93) u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1169 71),(R (R (R (R Z5704 u36 36) u100 100) u117 117) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2188,Z3437⟩,⟨⟨Z540,Z5349,Z540,Z540⟩,⟨Z1388,Z6030,Z1388,Z1388⟩,(R Z2451 u127 127),Z3729⟩,⟨⟨(R u80 Z790 80),(R Z5498 u127 127),(R u80 Z790 80),(R u80 Z790 80)⟩,⟨(R u1 Z1666 1),Z6428,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u126 Z2813 126),(R Z4240 u117 117)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4840 u36 36) u100 100) u107 107),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1044,(R Z5647 u117 117),Z1044,Z1044⟩,⟨(R u40 (R u7 Z1987 7) 40),(R Z7250 u28 28),(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,Z3231⟩,⟨⟨(R u7 Z340 7),(R (R Z5251 u36 36) u100 100),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1207 u20 20),(R Z5752 u127 127),(R Z1207 u20 20),(R Z1207 u20 20)⟩,Z2252,Z3506⟩,⟨⟨(R u80 Z578 80),Z5379,(R u80 Z578 80),(R u80 Z578 80)⟩,⟨(R u84 Z1434 84),Z6120,(R u84 Z1434 84),(R u84 Z1434 84)⟩,(R (R (R Z2581 u52 52) u54 54) u58 58),Z3778⟩,⟨⟨(R u65 Z847 65),(R (R Z5520 u93 93) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1734 u36 36),Z6520,(R Z1734 u36 36),(R Z1734 u36 36)⟩,Z2848,(R (R (R Z4376 u36 36) u93 93) u100 100)⟩⟩,⟨⟨⟨Z141,(R Z4869 u107 107),Z141,Z141⟩,⟨(R u30 Z1087 30),(R (R Z5665 u36 36) u100 100),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R u40 (R Z2052 u36 36) 40),(R Z7593 u28 28),(R u40 (R Z2052 u36 36) 40),(R u40 (R Z2052 u36 36) 40)⟩,Z3335⟩,⟨⟨(R u65 Z418 65),Z5290,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u57 Z1239 57),(R Z5828 u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2313,Z3591⟩,⟨⟨(R Z621 u14 14),(R Z5428 u93 93),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u62 (R u30 Z1515 30) 62),Z6204,(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,(R u116 Z2640 116),Z3828⟩,⟨⟨(R u84 Z894 84),(R (R Z5542 u93 93) u107 107),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R Z1787 u36 36),Z6628,(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R u57 Z2940 57),(R (R Z4476 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4707 u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z945 84),(R (R Z5581 u93 93) u117 117),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1908,Z6884,Z1908,Z1908⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u78 Z291 78),(R Z5222 u93 93),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u7 Z1139 7),(R (R (R Z5689 u36 36) u100 100) u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2159 u46 46) u58 58),Z7795,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3390⟩,⟨⟨(R u78 Z484 78),(R Z5334 u93 93),(R u78 Z484 78),(R u78 Z484 78)⟩,⟨Z1358,Z5968,Z1358,Z1358⟩,Z2401,Z3671⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R (R (R Z5450 u36 36) u100 100) u117 117),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z6364 u28 28),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,(R u116 Z2703 116),Z3883⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4816 u93 93),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z1010 84),(R Z5613 u117 117),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1960,(R Z6993 u28 28),Z1960,Z1960⟩,Z3071⟩,⟨⟨(R u71 Z326 71),(R Z5238 u107 107),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1175 71),(R Z5708 u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2198,Z3446⟩,⟨⟨(R Z545 u107 107),(R (R (R Z5354 u36 36) u100 100) u107 107),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1392,Z6048,Z1392,Z1392⟩,(R u40 Z2459 40),Z3737⟩,⟨⟨(R u80 (R u78 Z798 78) 80),(R Z5508 u127 127),(R u80 (R u78 Z798 78) 80),(R u80 (R u78 Z798 78) 80)⟩,⟨(R u65 Z1689 65),Z6452,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R Z2821 u117 117),(R (R Z4267 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4846 u36 36) u100 100),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1070 u93 93),(R Z5652 u127 127),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u7 Z1995 7),(R Z7358 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3317⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R (R Z5255 u36 36) u100 100),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R u84 Z1213 84),(R Z5758 u107 107),(R u84 Z1213 84),(R u84 Z1213 84)⟩,Z2261,Z3522⟩,⟨⟨(R u80 Z583 80),(R (R Z5414 u117 117) u127 127),(R u80 Z583 80),(R u80 Z583 80)⟩,⟨(R u84 Z1438 84),Z6136,(R u84 Z1438 84),(R u84 Z1438 84)⟩,(R u116 Z2589 116),Z3787⟩,⟨⟨(R u65 Z854 65),(R (R (R Z5524 u36 36) u93 93) u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1746,(R Z6544 u28 28),Z1746,Z1746⟩,(R (R Z2873 u117 117) u127 127),(R Z4402 u93 93)⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R Z4888 u127 127),(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨Z1105,(R (R Z5670 u36 36) u100 100),Z1105,Z1105⟩,⟨Z2083,(R Z7648 u28 28),Z2083,Z2083⟩,Z3351⟩,⟨⟨(R u65 Z427 65),(R (R Z5309 u117 117) u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1265 121),(R Z5833 u117 117),(R u121 Z1265 121),(R u121 Z1265 121)⟩,Z2336,Z3620⟩,⟨⟨(R Z651 u93 93),Z5432,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1556,Z6232,Z1556,Z1556⟩,(R u116 Z2646 116),Z3835⟩,⟨⟨(R u84 Z902 84),(R (R Z5554 u93 93) u107 107),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R (R Z1813 u100 100) u107 107),Z6664,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,(R u57 Z2947 57),(R (R Z4488 u36 36) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4524,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z907,(R Z5561 u93 93),Z907,Z907⟩,⟨Z1871,(R Z6738 u28 28),Z1871,Z1871⟩,(R u121 Z2956 121)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z5197,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1118,(R (R (R (R Z5676 u36 36) u100 100) u107 107) u117 117),Z1118,Z1118⟩,⟨(R u57 Z2100 57),(R Z7737 u28 28),(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3359⟩,⟨⟨Z443,(R (R Z5315 u36 36) u100 100),Z443,Z443⟩,⟨Z1288,(R Z5864 u117 117),Z1288,Z1288⟩,Z2347,Z3641⟩,⟨⟨(R u80 (R u78 Z689 78) 80),(R Z5439 u117 117),(R u80 (R u78 Z689 78) 80),(R u80 (R u78 Z689 78) 80)⟩,⟨Z1568,(R Z6256 u28 28),Z1568,Z1568⟩,Z2655,Z3860⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4727 u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z998 84),(R (R Z5588 u36 36) u100 100),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R Z1923 u117 117),Z6890,(R Z1923 u117 117),(R Z1923 u117 117)⟩,(R u57 Z3021 57)⟩,⟨⟨(R u7 Z309 7),(R Z5227 u93 93),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1148 7),(R (R Z5696 u36 36) u100 100),(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2171,Z3420⟩,⟨⟨Z499,(R (R Z5340 u36 36) u100 100),Z499,Z499⟩,⟨Z1373,(R Z5992 u28 28),Z1373,Z1373⟩,Z2413,Z3694⟩,⟨⟨(R u71 Z745 71),Z5456,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1637,Z6400,Z1637,Z1637⟩,Z2735,(R (R Z4002 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4826 u36 36) u100 100),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R Z5631 u127 127),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R Z1974 u104 104),(R Z7097 u28 28),(R Z1974 u104 104),(R Z1974 u104 104)⟩,(R u116 Z3117 116)⟩,⟨⟨(R u71 Z331 71),Z5244,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1197,(R Z5717 u107 107),Z1197,Z1197⟩,Z2213,Z3491⟩,⟨⟨Z561,(R (R (R Z5359 u36 36) u100 100) u117 117),Z561,Z561⟩,⟨Z1424,Z6068,Z1424,Z1424⟩,(R u57 Z2509 57),Z3756⟩,⟨⟨(R u80 Z809 80),(R Z5513 u93 93),(R u80 Z809 80),(R u80 Z809 80)⟩,⟨(R u65 Z1700 65),Z6472,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2832,(R (R Z4324 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4857,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1076,(R (R Z5658 u36 36) u100 100),Z1076,Z1076⟩,⟨(R u71 Z2019 71),Z7538,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3322⟩,⟨⟨Z387,Z5270,Z387,Z387⟩,⟨Z1223,(R (R Z5792 u107 107) u117 117),Z1223,Z1223⟩,(R (R Z2290 u100 100) u107 107),Z3550⟩,⟨⟨(R u80 Z591 80),(R Z5421 u93 93),(R u80 Z591 80),(R u80 Z591 80)⟩,⟨Z1461,Z6172,Z1461,Z1461⟩,Z2625,Z3806⟩,⟨⟨Z882,(R (R (R Z5529 u36 36) u93 93) u100 100),Z882,Z882⟩,⟨(R Z1759 u100 100),Z6572,(R Z1759 u100 100),(R Z1759 u100 100)⟩,(R u40 Z2888 40),(R Z4416 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4640,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z917,(R (R Z5568 u93 93) u117 117),Z917,Z917⟩,⟨Z1888,Z6825,Z1888,Z1888⟩,(R u121 Z2960 121)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z5206,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1126 u94 94),(R (R Z5681 u36 36) u100 100),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u121 Z2119 121),(R Z7744 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3378⟩,⟨⟨(R Z462 u14 14),(R Z5327 u93 93),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1328,(R Z5869 u117 117),Z1328,Z1328⟩,(R u126 (R u78 Z2384 78) 126),Z3647⟩,⟨⟨Z705,(R (R Z5443 u36 36) u100 100),Z705,Z705⟩,⟨Z1578,Z6272,Z1578,Z1578⟩,Z2659,Z3864⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4776,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z1002 84),(R (R Z5592 u36 36) u100 100),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1931,Z6894,Z1931,Z1931⟩,(R u57 Z3031 57)⟩,⟨⟨(R u71 Z318 71),(R (R Z5231 u93 93) u117 117),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1163 71),(R (R (R Z5701 u36 36) u100 100) u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2185,Z3427⟩,⟨⟨Z515,Z5344,Z515,Z515⟩,⟨Z1384,Z6016,Z1384,Z1384⟩,(R (R Z2448 u107 107) u127 127),Z3710⟩,⟨⟨(R u71 Z751 71),(R Z5484 u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z6412 u28 28),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,(R (R Z2744 u54 54) u61 61),(R Z4200 u93 93)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4836,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1027,(R Z5643 u117 117),Z1027,Z1027⟩,⟨(R u40 (R u7 Z1981 7) 40),Z7223,(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,(R u126 Z3198 126)⟩,⟨⟨(R u7 Z335 7),(R (R Z5248 u36 36) u100 100),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1204 u20 20),Z5736,(R Z1204 u20 20),(R Z1204 u20 20)⟩,Z2246,Z3501⟩,⟨⟨Z574,Z5368,Z574,Z574⟩,⟨(R u84 Z1429 84),Z6100,(R u84 Z1429 84),(R u84 Z1429 84)⟩,(R u121 Z2542 121),Z3763⟩,⟨⟨(R u1 Z823 1),(R (R Z5517 u93 93) u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1706,Z6500,Z1706,Z1706⟩,Z2838,(R Z4356 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4865,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u30 Z1081 30),(R (R (R Z5662 u36 36) u100 100) u127 127),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R Z2024 u104 104),(R Z7589 u28 28),(R Z2024 u104 104),(R Z2024 u104 104)⟩,Z3326⟩,⟨⟨(R u1 Z404 1),(R (R Z5281 u107 107) u117 117),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1228,(R (R Z5815 u107 107) u127 127),Z1228,Z1228⟩,(R Z2294 u100 100),Z3572⟩,⟨⟨Z615,(R Z5425 u93 93),Z615,Z615⟩,⟨(R u62 (R u30 Z1507 30) 62),Z6192,(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,Z2632,Z3825⟩,⟨⟨(R Z890 u20 20),(R Z5537 u93 93),(R Z890 u20 20),(R Z890 u20 20)⟩,⟨(R Z1764 u100 100),Z6600,(R Z1764 u100 100),(R Z1764 u100 100)⟩,(R u116 Z2917 116),(R Z4456 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4672 u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z940 u20 20),(R (R Z5577 u93 93) u117 117),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1897,Z6855,Z1897,Z1897⟩,(R u121 Z2964 121)⟩,⟨⟨Z270,(R (R Z5210 u36 36) u100 100),Z270,Z270⟩,⟨(R u7 Z1132 7),(R (R Z5685 u36 36) u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2145,(R Z7765 u28 28),Z2145,Z2145⟩,Z3385⟩,⟨⟨(R u78 Z478 78),(R (R Z5331 u93 93) u107 107),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R Z1340 u94 94),Z5956,(R Z1340 u94 94),(R Z1340 u94 94)⟩,(R u126 Z2391 126),Z3663⟩,⟨⟨(R u7 Z722 7),(R (R Z5447 u36 36) u100 100),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1600 u93 93),Z6352,(R Z1600 u93 93),(R Z1600 u93 93)⟩,(R u116 Z2697 116),Z3880⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4790 u107 107),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R (R Z5596 u36 36) u100 100),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1956,Z6900,Z1956,Z1956⟩,(R u121 Z3046 121)⟩,⟨⟨(R u71 Z322 71),(R (R Z5235 u36 36) u100 100),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1171 71),(R (R Z5705 u36 36) u100 100),(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2191,Z3441⟩,⟨⟨(R Z541 u107 107),(R Z5351 u127 127),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨Z1389,Z6032,Z1389,Z1389⟩,(R (R Z2452 u107 107) u127 127),Z3732⟩,⟨⟨(R u80 Z794 80),(R Z5502 u127 127),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨(R u1 Z1672 1),Z6436,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u126 Z2815 126),Z4256⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4842 u36 36) u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1046,(R Z5648 u117 117),Z1046,Z1046⟩,⟨(R u7 Z1990 7),(R Z7253 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R u40 (R u7 Z341 7) 40),(R (R Z5252 u36 36) u100 100),(R u40 (R u7 Z341 7) 40),(R u40 (R u7 Z341 7) 40)⟩,⟨(R Z1208 u20 20),(R Z5755 u107 107),(R Z1208 u20 20),(R Z1208 u20 20)⟩,Z2254,Z3517⟩,⟨⟨(R u80 Z579 80),(R Z5393 u117 117),(R u80 Z579 80),(R u80 Z579 80)⟩,⟨(R u84 Z1435 84),Z6124,(R u84 Z1435 84),(R u84 Z1435 84)⟩,(R (R (R Z2582 u52 52) u54 54) u58 58),Z3780⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5521 u36 36) u93 93) u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1735 u36 36),Z6524,(R Z1735 u36 36),(R Z1735 u36 36)⟩,Z2849,(R Z4380 u93 93)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4875 u107 107) u127 127),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1088,(R (R Z5667 u36 36) u100 100),Z1088,Z1088⟩,⟨(R u40 (R Z2053 u36 36) 40),(R Z7594 u28 28),(R u40 (R Z2053 u36 36) 40),(R u40 (R Z2053 u36 36) 40)⟩,Z3337⟩,⟨⟨(R u65 Z421 65),(R Z5291 u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u57 Z1242 57),Z5829,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R (R Z2316 u46 46) u61 61),Z3609⟩,⟨⟨(R Z623 u14 14),(R Z5429 u93 93),(R Z623 u14 14),(R Z623 u14 14)⟩,⟨(R u62 (R u30 Z1518 30) 62),Z6208,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,(R u116 Z2642 116),Z3829⟩,⟨⟨Z895,(R Z5544 u93 93),Z895,Z895⟩,⟨(R Z1788 u36 36),Z6632,(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u57 Z2941 57),(R (R (R Z4478 u36 36) u100 100) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4709 u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z948 84),(R (R (R Z5583 u93 93) u117 117) u127 127),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1919,Z6885,Z1919,Z1919⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R u78 Z293 78),(R (R (R Z5223 u36 36) u93 93) u100 100),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u7 Z1141 7),(R (R Z5691 u36 36) u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R (R Z2161 u46 46) u58 58),Z3412⟩,⟨⟨(R u78 Z485 78),(R (R Z5336 u93 93) u117 117),(R u78 Z485 78),(R u78 Z485 78)⟩,⟨(R Z1363 u28 28),Z5976,(R Z1363 u28 28),(R Z1363 u28 28)⟩,Z2402,Z3672⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R (R Z5451 u36 36) u100 100),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R Z1604 u127 127),Z6368,(R Z1604 u127 127),(R Z1604 u127 127)⟩,(R u116 (R u84 Z2705 84) 116),Z3884⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4817 u93 93) u107 107),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u116 (R u84 Z1011 84) 116),Z5614,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1969,(R Z6995 u28 28),Z1969,Z1969⟩,(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,⟨⟨(R u71 Z327 71),Z5240,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1177,Z5710,Z1177,Z1177⟩,Z2200,Z3447⟩,⟨⟨Z546,(R (R Z5355 u36 36) u100 100),Z546,Z546⟩,⟨Z1393,Z6052,Z1393,Z1393⟩,(R (R (R Z2477 u16 16) u46 46) u64 64),Z3738⟩,⟨⟨(R u80 (R u78 Z800 78) 80),(R (R (R Z5509 u36 36) u93 93) u100 100),(R u80 (R u78 Z800 78) 80),(R u80 (R u78 Z800 78) 80)⟩,⟨(R u65 Z1692 65),(R Z6456 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2825,Z4292⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4847 u36 36) u100 100),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1072 u117 117),(R (R Z5653 u36 36) u100 100),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u7 Z1996 7),(R Z7359 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3318⟩,⟨⟨(R u71 Z363 71),(R (R Z5256 u36 36) u100 100),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u84 Z1215 84),(R Z5759 u107 107),(R u84 Z1215 84),(R u84 Z1215 84)⟩,(R Z2264 u36 36),Z3524⟩,⟨⟨(R u80 Z585 80),(R Z5416 u127 127),(R u80 Z585 80),(R u80 Z585 80)⟩,⟨Z1443,Z6144,Z1443,Z1443⟩,(R u116 Z2598 116),Z3789⟩,⟨⟨(R u65 Z856 65),(R (R (R Z5525 u36 36) u93 93) u100 100),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1755,(R Z6548 u28 28),Z1755,Z1755⟩,(R (R Z2875 u117 117) u127 127),(R (R Z4405 u93 93) u117 117)⟩⟩,⟨⟨⟨(R Z189 u100 100),Z5193,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1106,(R (R (R Z5671 u36 36) u100 100) u127 127),Z1106,Z1106⟩,⟨(R u57 Z2086 57),(R Z7651 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3352⟩,⟨⟨(R u65 Z428 65),(R Z5311 u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1270 121),(R (R Z5834 u117 117) u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2342,Z3632⟩,⟨⟨(R u80 (R u78 Z679 78) 80),(R Z5434 u107 107),(R u80 (R u78 Z679 78) 80),(R u80 (R u78 Z679 78) 80)⟩,⟨Z1557,Z6240,Z1557,Z1557⟩,(R u116 Z2647 116),Z3837⟩,⟨⟨(R u84 Z903 84),(R (R (R Z5555 u93 93) u107 107) u117 117),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R Z1814 u100 100),Z6672,(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z4495 u36 36) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4533,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z908,(R (R Z5562 u93 93) u117 117),Z908,Z908⟩,⟨Z1876,(R Z6754 u28 28),Z1876,Z1876⟩,(R u121 Z2957 121)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z5198,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1121,(R (R (R Z5678 u36 36) u100 100) u107 107),Z1121,Z1121⟩,⟨(R u57 Z2102 57),(R Z7738 u28 28),(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3372⟩,⟨⟨Z454,Z5316,Z454,Z454⟩,⟨(R u30 Z1293 30),Z5866,(R u30 Z1293 30),(R u30 Z1293 30)⟩,(R u126 Z2377 126),Z3642⟩,⟨⟨(R u80 (R u78 Z691 78) 80),Z5440,(R u80 (R u78 Z691 78) 80),(R u80 (R u78 Z691 78) 80)⟩,⟨Z1569,Z6260,Z1569,Z1569⟩,Z2656,Z3861⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4772 u36 36) u100 100),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z999 84),(R (R (R Z5589 u36 36) u100 100) u107 107),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1924,(R Z6891 u28 28),Z1924,Z1924⟩,(R u57 Z3022 57)⟩,⟨⟨(R u7 Z311 7),(R Z5228 u93 93),(R u7 Z311 7),(R u7 Z311 7)⟩,⟨(R u7 Z1149 7),(R (R (R Z5697 u36 36) u100 100) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2175,Z3422⟩,⟨⟨Z500,Z5341,Z500,Z500⟩,⟨Z1375,Z5996,Z1375,Z1375⟩,Z2422,Z3696⟩,⟨⟨(R u71 Z746 71),(R Z5463 u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u80 Z1638 80),Z6404,(R u80 Z1638 80),(R u80 Z1638 80)⟩,Z2738,(R Z4048 u127 127)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4828,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R Z5634 u117 117),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z1975,(R Z7133 u28 28),Z1975,Z1975⟩,(R Z3120 u128 128)⟩,⟨⟨(R u71 Z332 71),Z5245,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1198,(R Z5728 u117 117),Z1198,Z1198⟩,Z2242,Z3495⟩,⟨⟨(R (R Z569 u16 16) u28 28),(R (R Z5360 u36 36) u100 100),(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨(R u84 Z1425 84),Z6076,(R u84 Z1425 84),(R u84 Z1425 84)⟩,(R u57 Z2512 57),Z3757⟩,⟨⟨Z811,(R Z5514 u93 93),Z811,Z811⟩,⟨(R u65 Z1701 65),Z6484,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2834,Z4328⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4862,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1077,(R (R (R Z5659 u36 36) u100 100) u117 117),Z1077,Z1077⟩,⟨(R u71 Z2021 71),(R Z7568 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3323⟩,⟨⟨(R u1 Z389 1),Z5272,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1224,(R (R Z5795 u107 107) u127 127),Z1224,Z1224⟩,(R Z2291 u107 107),Z3564⟩,⟨⟨Z596,(R (R Z5422 u93 93) u107 107),Z596,Z596⟩,⟨Z1464,Z6180,Z1464,Z1464⟩,Z2626,Z3821⟩,⟨⟨(R Z885 u20 20),(R (R (R Z5530 u36 36) u93 93) u100 100),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R Z1760 u100 100),Z6576,(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R Z4420 u93 93) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4645 u127 127),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z932,(R Z5569 u93 93),Z932,Z932⟩,⟨Z1893,(R Z6844 u28 28),Z1893,Z1893⟩,(R u121 Z2961 121)⟩,⟨⟨Z247,(R Z5207 u127 127),Z247,Z247⟩,⟨(R Z1127 u94 94),(R (R Z5682 u36 36) u100 100),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u121 Z2126 121),(R Z7750 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3380⟩,⟨⟨(R u78 Z472 78),(R (R (R Z5328 u36 36) u93 93) u100 100),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R Z1336 u94 94),(R (R Z5870 u117 117) u127 127),(R Z1336 u94 94),(R Z1336 u94 94)⟩,(R u126 Z2386 126),Z3649⟩,⟨⟨(R u7 Z716 7),(R (R Z5444 u36 36) u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1579,Z6280,Z1579,Z1579⟩,Z2665,Z3866⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4780 u117 117),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R (R Z5593 u36 36) u100 100),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R u40 Z1937 40),Z6895,(R u40 Z1937 40),(R u40 Z1937 40)⟩,(R u57 Z3032 57)⟩,⟨⟨(R u71 Z319 71),(R Z5232 u93 93),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1165 71),(R (R (R Z5702 u36 36) u100 100) u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2186,Z3428⟩,⟨⟨Z517,Z5345,Z517,Z517⟩,⟨Z1385,Z6020,Z1385,Z1385⟩,(R Z2449 u107 107),Z3713⟩,⟨⟨(R u80 (R u78 Z787 78) 80),(R Z5487 u127 127),(R u80 (R u78 Z787 78) 80),(R u80 (R u78 Z787 78) 80)⟩,⟨Z1659,Z6416,Z1659,Z1659⟩,(R u126 Z2809 126),(R (R Z4206 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4838 u36 36) u100 100),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1032,Z5644,Z1032,Z1032⟩,⟨(R u40 (R u7 Z1984 7) 40),Z7235,(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,(R u126 Z3207 126)⟩,⟨⟨(R u7 Z337 7),(R (R (R Z5249 u36 36) u100 100) u107 107),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1205 u20 20),(R Z5746 u127 127),(R Z1205 u20 20),(R Z1205 u20 20)⟩,Z2248,Z3503⟩,⟨⟨Z576,Z5375,Z576,Z576⟩,⟨(R u84 Z1431 84),Z6104,(R u84 Z1431 84),(R u84 Z1431 84)⟩,(R Z2556 u117 117),Z3775⟩,⟨⟨(R u65 Z843 65),(R Z5518 u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1712,Z6508,Z1712,Z1712⟩,Z2839,(R (R (R Z4374 u36 36) u93 93) u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4866,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1082,(R (R (R Z5663 u36 36) u100 100) u107 107),Z1082,Z1082⟩,⟨(R u40 Z2044 40),(R Z7590 u28 28),(R u40 Z2044 40),(R u40 Z2044 40)⟩,Z3328⟩,⟨⟨(R u1 Z405 1),(R (R Z5284 u107 107) u127 127),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1232,Z5818,Z1232,Z1232⟩,Z2295,Z3575⟩,⟨⟨Z618,(R Z5426 u93 93),Z618,Z618⟩,⟨(R u62 (R u30 Z1509 30) 62),(R Z6196 u28 28),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,(R Z2634 u52 52),Z3826⟩,⟨⟨(R u84 Z891 84),(R (R Z5538 u93 93) u117 117),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1765,Z6604,Z1765,Z1765⟩,(R (R Z2928 u104 104) u128 128),(R (R Z4472 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4693 u117 117),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z942 u20 20),(R Z5578 u93 93),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1899,Z6870,Z1899,Z1899⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R Z271 u14 14),(R Z5218 u117 117),(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R u7 Z1135 7),(R (R (R Z5686 u36 36) u100 100) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2151,(R Z7767 u28 28),Z2151,Z2151⟩,Z3386⟩,⟨⟨(R u78 Z479 78),(R Z5332 u93 93),(R u78 Z479 78),(R u78 Z479 78)⟩,⟨Z1341,Z5960,Z1341,Z1341⟩,(R u126 (R u78 Z2393 78) 126),Z3665⟩,⟨⟨(R u7 Z723 7),(R (R Z5448 u36 36) u100 100),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1601 u93 93) u127 127),Z6356,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,(R u116 (R u84 Z2699 84) 116),Z3881⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4801 u36 36) u100 100),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z1007 84),(R (R (R Z5597 u36 36) u100 100) u127 127),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1957,(R Z6907 u28 28),Z1957,Z1957⟩,(R u121 Z3048 121)⟩,⟨⟨(R u71 Z324 71),Z5236,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1172 71),(R (R (R Z5706 u36 36) u100 100) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2194,Z3443⟩,⟨⟨(R Z543 u107 107),(R (R Z5352 u36 36) u100 100),(R Z543 u107 107),(R Z543 u107 107)⟩,⟨Z1390,Z6036,Z1390,Z1390⟩,(R (R Z2453 u107 107) u127 127),Z3733⟩,⟨⟨(R u80 (R u78 Z796 78) 80),(R (R Z5505 u117 117) u127 127),(R u80 (R u78 Z796 78) 80),(R u80 (R u78 Z796 78) 80)⟩,⟨(R u1 Z1674 1),Z6440,(R u1 Z1674 1),(R u1 Z1674 1)⟩,(R u126 Z2816 126),(R Z4260 u93 93)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4843 u36 36) u100 100),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1047,(R (R Z5649 u117 117) u127 127),Z1047,Z1047⟩,⟨(R u7 Z1992 7),(R Z7256 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R u40 (R u7 Z344 7) 40),(R (R Z5253 u36 36) u100 100),(R u40 (R u7 Z344 7) 40),(R u40 (R u7 Z344 7) 40)⟩,⟨(R u84 Z1209 84),(R Z5756 u107 107),(R u84 Z1209 84),(R u84 Z1209 84)⟩,Z2255,Z3519⟩,⟨⟨Z581,Z5394,Z581,Z581⟩,⟨Z1436,Z6128,Z1436,Z1436⟩,(R (R Z2585 u54 54) u58 58),Z3782⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5522 u36 36) u93 93) u100 100),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1743,Z6532,Z1743,Z1743⟩,Z2850,(R Z4392 u93 93)⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4876,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u30 Z1090 30),(R (R (R Z5668 u36 36) u100 100) u117 117),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R u40 Z2054 40),(R Z7596 u28 28),(R u40 Z2054 40),(R u40 Z2054 40)⟩,Z3339⟩,⟨⟨(R u65 Z422 65),Z5304,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1244 57),(R Z5831 u127 127),(R u57 Z1244 57),(R u57 Z1244 57)⟩,(R (R Z2320 u46 46) u61 61),Z3610⟩,⟨⟨Z625,(R (R Z5430 u93 93) u127 127),Z625,Z625⟩,⟨Z1553,Z6212,Z1553,Z1553⟩,(R u116 Z2644 116),Z3830⟩,⟨⟨Z899,(R (R Z5547 u93 93) u117 117),Z899,Z899⟩,⟨(R Z1790 u36 36),Z6644,(R Z1790 u36 36),(R Z1790 u36 36)⟩,(R u57 Z2945 57),(R (R (R Z4480 u36 36) u100 100) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4718 u117 117) u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z950 84),(R (R Z5585 u93 93) u127 127),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R Z1920 u117 117),Z6887,(R Z1920 u117 117),(R Z1920 u117 117)⟩,Z3018⟩,⟨⟨Z296,(R Z5224 u93 93),Z296,Z296⟩,⟨(R u7 Z1143 7),(R (R (R Z5692 u36 36) u100 100) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R (R Z2162 u46 46) u58 58),Z3413⟩,⟨⟨Z486,(R Z5337 u93 93),Z486,Z486⟩,⟨(R Z1364 u28 28),Z5980,(R Z1364 u28 28),(R Z1364 u28 28)⟩,Z2404,Z3689⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R (R Z5452 u36 36) u100 100),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R (R Z1605 u93 93) u127 127),Z6376,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,(R u116 (R u84 Z2707 84) 116),Z3885⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4818 u93 93),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u116 (R u84 Z1012 84) 116),Z5615,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R Z1971 u104 104),(R Z6997 u28 28),(R Z1971 u104 104),(R Z1971 u104 104)⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨(R u71 Z328 71),Z5241,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1182,Z5712,Z1182,Z1182⟩,Z2207,Z3449⟩,⟨⟨Z548,(R (R Z5356 u36 36) u100 100),Z548,Z548⟩,⟨Z1421,Z6056,Z1421,Z1421⟩,(R u80 Z2487 80),Z3739⟩,⟨⟨(R u80 Z801 80),(R Z5510 u93 93),(R u80 Z801 80),(R u80 Z801 80)⟩,⟨(R u65 Z1694 65),Z6460,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2826,(R Z4300 u117 117)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4848 u36 36) u100 100) u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1073 u93 93) u117 117),(R (R (R Z5654 u36 36) u100 100) u107 107),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u7 Z1997 7),(R Z7491 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3319⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R (R (R Z5257 u36 36) u100 100) u127 127),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1217,Z5772,Z1217,Z1217⟩,(R Z2267 u36 36),Z3545⟩,⟨⟨Z587,(R Z5418 u93 93),Z587,Z587⟩,⟨(R u30 Z1449 30),Z6148,(R u30 Z1449 30),(R u30 Z1449 30)⟩,(R u116 Z2602 116),Z3801⟩,⟨⟨Z859,(R (R (R Z5526 u36 36) u93 93) u100 100),Z859,Z859⟩,⟨Z1756,(R Z6554 u28 28),Z1756,Z1756⟩,(R Z2876 u127 127),(R (R Z4406 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5194 u93 93),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1108,(R (R (R Z5672 u36 36) u100 100) u107 107),Z1108,Z1108⟩,⟨(R u57 Z2089 57),(R Z7693 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3353⟩,⟨⟨(R u65 Z430 65),(R Z5312 u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1271 121),(R Z5836 u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2344,Z3633⟩,⟨⟨(R u80 (R u78 Z680 78) 80),Z5435,(R u80 (R u78 Z680 78) 80),(R u80 (R u78 Z680 78) 80)⟩,⟨Z1560,Z6244,Z1560,Z1560⟩,(R u116 Z2649 116),Z3854⟩,⟨⟨(R u84 Z904 84),(R (R Z5556 u93 93) u107 107),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R (R Z1815 u100 100) u107 107),Z6692,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,(R u121 Z2949 121),(R (R (R Z4497 u36 36) u100 100) u117 117)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29135 ok29135)
