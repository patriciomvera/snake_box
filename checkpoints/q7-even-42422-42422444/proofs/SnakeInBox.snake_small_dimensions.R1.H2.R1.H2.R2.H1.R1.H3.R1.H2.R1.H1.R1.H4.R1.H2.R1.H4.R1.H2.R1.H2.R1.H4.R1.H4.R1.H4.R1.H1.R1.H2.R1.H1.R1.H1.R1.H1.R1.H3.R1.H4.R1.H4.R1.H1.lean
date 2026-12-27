import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1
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
private def s31289 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1053944574500093959) (lf 90117) (lf 90117)) (node (lf 335911) (lf 8043699250522946633782) (lf 335911) (lf 335911)) (node (lf 8707854109071898132676) (lf 1130496974353940492) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1085498367919390896) (lf 7453376395475658784780) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 918828892453707908) (lf 10469802012) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 4228243499) (lf 8855473085556978401338) (lf 4228243499) (lf 4228243499)) (node (lf 52232641372183) (lf 1130493677161185312) (lf 52232641372183) (lf 52232641372183)) (node (lf 2056413) (lf 8781650062872800903194) (lf 2056413) (lf 2056413))) (node (node (lf 117659959222418) (lf 8855473075661373751336) (lf 117659959222418) (lf 117659959222418)) (node (lf 34638710399019) (lf 8634085144969901506636) (lf 34638710399019) (lf 34638710399019)) (node (lf 8265136760400524181660) (lf 1130534360165761072) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3195173)) (node (node (lf 6375858207) (lf 8264961099116549947444) (lf 6375858207) (lf 6375858207)) (node (lf 12027736550504384708614) (lf 8855491117547673960538) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 925799) (lf 7969876220142187741192) (lf 925799) (lf 925799)) (lf 3375461))) (node (node (node (lf 106663500726404) (lf 112156897542155) (lf 106663500726404) (lf 106663500726404)) (node (lf 96768366002312) (lf 8634058111277509328950) (lf 96768366002312) (lf 96768366002312)) (node (lf 1071978771065159878) (lf 1103469879568367636) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 2007251) (lf 7305631310497920057364) (lf 2007251) (lf 2007251))) (node (node (lf 1543675923) (lf 9150566931048665137180) (lf 1543675923) (lf 1543675923)) (node (lf 16107577512) (lf 126458065109076) (lf 16107577512) (lf 16107577512)) (node (lf 1777753) (lf 1130500274499485732) (lf 1777753) (lf 1777753)) (node (lf 3227907) (lf 7969876235535350530084) (lf 3227907) (lf 3227907))) (node (node (lf 1269787) (lf 102266124582956) (lf 1269787) (lf 1269787)) (node (lf 1126004372998078618) (lf 8265123246295321624660) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1585320401457315920) (lf 1130534361507938372) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3375413)) (node (node (lf 11208532131) (lf 7822338320538517733428) (lf 11208532131) (lf 11208532131)) (node (lf 5436383241) (lf 1117024657037197412) (lf 5436383241) (lf 5436383241)) (node (lf 58830516477995) (lf 7674512144379207122956) (lf 58830516477995) (lf 58830516477995)) (lf 3391859))) (node (node (node (lf 13221601413) (lf 131948912345099) (lf 13221601413) (lf 13221601413)) (node (lf 128655344099490) (lf 116560715481146) (lf 128655344099490) (lf 128655344099490)) (node (lf 6107619411) (lf 1130534358286712852) (lf 6107619411) (lf 6107619411)) (node (lf 958549) (lf 7969732112650693017622) (lf 958549) (lf 958549))) (node (node (lf 1220629) (lf 98967321215016) (lf 1220629) (lf 1220629)) (node (lf 1482805) (lf 15033204832) (lf 1482805) (lf 1482805)) (node (lf 16711885015) (lf 1130507971215212582) (lf 16711885015) (lf 16711885015)) (node (lf 3260685) (lf 8191264189316566958122) (lf 3260685) (lf 3260685))) (node (node (lf 119859250946194) (lf 918828888695078956) (lf 119859250946194) (lf 119859250946194)) (node (lf 12819316918) (lf 8855491114249139077204) (lf 12819316918) (lf 12819316918)) (node (lf 7181492323) (lf 1130522267685158992) (lf 7181492323) (lf 7181492323)) (lf 3195211)) (node (node (lf 55528894275589) (lf 8634058110177997701172) (lf 55528894275589) (lf 55528894275589)) (node (lf 15772262603) (lf 1130480481410842632) (lf 15772262603) (lf 15772262603)) (node (lf 16175177963) (lf 6272613637970259607564) (lf 16175177963) (lf 16175177963)) (lf 3408255))) (node (node (node (lf 352267) (lf 810733701544968220) (lf 352267) (lf 352267)) (node (lf 95119232770189) (lf 9150539925943575281722) (lf 95119232770189) (lf 95119232770189)) (node (lf 12544308434414017740820) (lf 1130525562327777302) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16712130743) (lf 7453250302382673575962) (lf 16712130743) (lf 16712130743))) (node (node (lf 14295670933) (lf 119858042454056) (lf 14295670933) (lf 14295670933)) (node (lf 34638307680279) (lf 8265096220299510841420) (lf 34638307680279) (lf 34638307680279)) (node (lf 120410684874907) (lf 1130512369530224682) (lf 120410684874907) (lf 120410684874907)) (node (lf 3195163) (lf 8191327250706466537534) (lf 3195163) (lf 3195163))) (node (node (lf 121506572230797) (lf 1008900881242652716) (lf 121506572230797) (lf 121506572230797)) (node (lf 15235375299) (lf 8634112172065223917654) (lf 15235375299) (lf 15235375299)) (node (lf 131407143526599) (lf 5903624711100845686792) (lf 131407143526599) (lf 131407143526599)) (lf 3408215)) (node (node (lf 88859811120685952419553286) (lf 7896044233139708969014) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1495237412451287052) (lf 1130512367248523272) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 132507192090855) (lf 7305676342096147333132) (lf 132507192090855) (lf 132507192090855)) (lf 1053936877918584843)))) (node (node (node (node (lf 286731) (lf 14630469639) (lf 286731) (lf 286731)) (node (lf 335909) (lf 9150503894947532996662) (lf 335909) (lf 335909)) (node (lf 8707854107422429315212) (lf 1103490769752735756) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 958563) (lf 7969903243938975268876) (lf 958563) (lf 958563))) (node (node (lf 9961448981879765155846) (lf 136349911810076) (lf 9961448981879765155846) (lf 9961448981879765155846)) (node (lf 7449600047) (lf 9150666026733141884986) (lf 7449600047) (lf 7449600047)) (node (lf 122610110881991) (lf 1130507970812559392) (lf 122610110881991) (lf 122610110881991)) (node (lf 137455329968348) (lf 8191210140623480274976) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 10805764233) (lf 6715425585324827770924) (lf 10805764233) (lf 10805764233)) (node (lf 34638576115739) (lf 1080976068271964236) (lf 34638576115739) (lf 34638576115739)) (node (lf 6510338135) (lf 1130514569895690302) (lf 6510338135) (lf 6510338135)) (lf 3309863)) (node (node (lf 1297054836638056464) (lf 8043618184630142189620) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 15503909063) (lf 1053965465221365856) (lf 15503909063) (lf 15503909063)) (node (lf 8121098341) (lf 8781650052977196253192) (lf 8121098341) (lf 8121098341)) (lf 3539301))) (node (node (node (lf 2483101701) (lf 116554944118795) (lf 2483101701) (lf 2483101701)) (node (lf 58827831894059) (lf 8855446061760190873654) (lf 58827831894059) (lf 58827831894059)) (node (lf 62128917192781) (lf 1103478675661520916) (lf 62128917192781) (lf 62128917192781)) (node (lf 2023635) (lf 7231979442191768993812) (lf 2023635) (lf 2023635))) (node (node (lf 3422773267) (lf 1053928081826021404) (lf 3422773267) (lf 3422773267)) (node (lf 3959857203) (lf 123159664394326) (lf 3959857203) (lf 3959857203)) (node (lf 6510288983) (lf 1103490771363348516) (lf 6510288983) (lf 6510288983)) (node (lf 3318163) (lf 8191291207615796346916) (lf 3318163) (lf 3318163))) (node (node (lf 85231410240267290920763402) (lf 9150422824656682041388) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4094124085) (lf 9150566961834990714964) (lf 4094124085) (lf 4094124085)) (node (lf 123710025179297) (lf 1130517868967493702) (lf 123710025179297) (lf 123710025179297)) (lf 3178809)) (node (node (lf 11476983971) (lf 8633995059783214399540) (lf 11476983971) (lf 11476983971)) (node (lf 729169) (lf 137997837049864) (lf 729169) (lf 729169)) (node (lf 1630361895557480490) (lf 7010438364923710062604) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3449251))) (node (node (node (lf 7231862348606289805445) (lf 6641584557038233780252) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 33538124898341) (lf 12483067962) (lf 33538124898341) (lf 33538124898341)) (node (lf 14295916691) (lf 1130493676490096662) (lf 14295916691) (lf 14295916691)) (node (lf 2007221) (lf 7674737329858134196246) (lf 2007221) (lf 2007221))) (node (node (lf 10182981046450943836164) (lf 100066832859176) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 3557072917) (lf 136354475212896) (lf 3557072917) (lf 3557072917)) (node (lf 1117015867454570708) (lf 1130514568285077542) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3244303) (lf 7305793463174249873470) (lf 3244303) (lf 3244303))) (node (node (lf 33537319477275) (lf 8265096202707324796972) (lf 33537319477275) (lf 33537319477275)) (node (lf 1597507) (lf 8486484176279750525014) (lf 1597507) (lf 1597507)) (node (lf 15772442819) (lf 1103512764549021776) (lf 15772442819) (lf 15772442819)) (lf 3375437)) (node (node (lf 99517413499043) (lf 8634085131775761973300) (lf 99517413499043) (lf 99517413499043)) (node (lf 14698504387) (lf 1130491476527284232) (lf 14698504387) (lf 14698504387)) (node (lf 16175177901) (lf 7453205258689818394636) (lf 16175177901) (lf 16175177901)) (lf 3539327))) (node (node (node (lf 42334217805837) (lf 9150395794262824747036) (lf 42334217805837) (lf 42334217805837)) (node (lf 130304007577741) (lf 8265123232001670463546) (lf 130304007577741) (lf 130304007577741)) (node (lf 119311307415701) (lf 1130494776270176282) (lf 119311307415701) (lf 119311307415701)) (node (lf 1117028512710705334) (lf 8781415875692177211418) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 117110136283269) (lf 128654135607336) (lf 117110136283269) (lf 117110136283269)) (node (lf 855784546461073558) (lf 9150539935839179931724) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 9224362949183415074970) (lf 1130522265135022122) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3375389) (lf 7969903274725300846660) (lf 3375389) (lf 3375389))) (node (node (lf 990879889489084556) (lf 1053936877919043628) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 6778626117) (lf 1008926170010091610) (lf 6778626117) (lf 6778626117)) (node (lf 135805189808295) (lf 6272586614173472079880) (lf 135805189808295) (lf 135805189808295)) (lf 3391835)) (node (node (lf 127005875314855) (lf 9150422830154240180278) (lf 127005875314855) (lf 127005875314855)) (node (lf 130306155323595) (lf 1130517864806744072) (lf 130306155323595) (lf 130306155323595)) (node (lf 131957436268774) (lf 8191120057635816423436) (lf 131957436268774) (lf 131957436268774)) (lf 918833285130780683)))) (node (node (node (node (lf 548899) (lf 15435874315) (lf 548899) (lf 548899)) (node (lf 335881) (lf 8486457137089800208438) (lf 335881) (lf 335881)) (node (lf 1827025) (lf 1130517865075179532) (lf 1827025) (lf 1827025)) (node (lf 974899) (lf 8191291194421656813580) (lf 974899) (lf 974899))) (node (node (lf 5435957261) (lf 8855355975473992138780) (lf 5435957261) (lf 5435957261)) (node (lf 91882494582086001678942224) (lf 123158993305676) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 118211661586583) (lf 1130517866417356832) (lf 118211661586583) (lf 118211661586583)) (node (lf 7449862207) (lf 7969759141945038684196) (lf 7449862207) (lf 7449862207))) (node (node (lf 14563942549) (lf 810742497637990444) (lf 14563942549) (lf 14563942549)) (node (lf 11584834534455804051482) (lf 9150639015030982262860) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 15101321435) (lf 999903578733396030) (lf 15101321435) (lf 15101321435)) (lf 3375405)) (node (node (lf 15100813469) (lf 117659824472116) (lf 15100813469) (lf 15100813469)) (node (lf 4765294601) (lf 9150621011627589025888) (lf 4765294601) (lf 4765294601)) (node (lf 8120999977) (lf 6051198665889813790732) (lf 8120999977) (lf 8120999977)) (lf 3457387))) (node (node (node (lf 2483200005) (lf 1080981565829988363) (lf 2483200005) (lf 2483200005)) (node (lf 102815948431523) (lf 1080963973644058678) (lf 102815948431523) (lf 102815948431523)) (node (lf 16174948557) (lf 1103490770289606676) (lf 16174948557) (lf 16174948557)) (node (lf 2056371) (lf 7969876226739257507860) (lf 2056371) (lf 2056371))) (node (node (lf 12013707411) (lf 9150620974244193681436) (lf 12013707411) (lf 12013707411)) (node (lf 12148170915) (lf 131955757547606) (lf 12148170915) (lf 12148170915)) (node (lf 66526963769429) (lf 1130517866685792292) (lf 66526963769429) (lf 66526963769429)) (node (lf 3178761) (lf 7674737338654227218470) (lf 3178761) (lf 3178761))) (node (node (lf 102814874558611) (lf 119858310889516) (lf 102814874558611) (lf 102814874558611)) (node (lf 4094074909) (lf 9150593983432754987092) (lf 4094074909) (lf 4094074909)) (node (lf 1013431976714764496) (lf 1130534361642156102) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3522875)) (node (node (lf 15235113123) (lf 9150539922645040398388) (lf 15235113123) (lf 15235113123)) (node (lf 50032947060803) (lf 137999716098084) (lf 50032947060803) (lf 50032947060803)) (node (lf 131407411962027) (lf 6272586616372495335436) (lf 131407411962027) (lf 131407411962027)) (lf 3391869))) (node (node (node (lf 581639) (lf 9150341751067296202780) (lf 581639) (lf 581639)) (node (lf 33538124849165) (lf 136351925076026) (lf 33538124849165) (lf 33538124849165)) (node (lf 14698569923) (lf 1130500273559961622) (lf 14698569923) (lf 14698569923)) (node (lf 8121147447) (lf 7231844337501482516506) (lf 8121147447) (lf 8121147447))) (node (node (lf 99516339626131) (lf 8486322021404397453352) (lf 99516339626131) (lf 99516339626131)) (node (lf 134152566751396) (lf 16643981412) (lf 134152566751396) (lf 134152566751396)) (node (lf 50033349713947) (lf 1130525563401519142) (lf 50033349713947) (lf 50033349713947)) (node (lf 3178773) (lf 8781532989073698357310) (lf 3178773) (lf 3178773))) (node (node (lf 10478020867438799962124) (lf 9150539918246993887276) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 13356277955) (lf 1008923970986836054) (lf 13356277955) (lf 13356277955)) (node (lf 6778806309) (lf 1103512765085892696) (lf 6778806309) (lf 6778806309)) (lf 3539277)) (node (node (lf 99517413499013) (lf 1053941275965554740) (lf 99517413499013) (lf 99517413499013)) (node (lf 1053962173263995074) (lf 1103475376321282056) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 62129856929895) (lf 7453223273088327909388) (lf 62129856929895) (lf 62129856929895)) (lf 837764092583575563))) (node (node (node (lf 95118293049477) (lf 102265050841116) (lf 95118293049477) (lf 95118293049477)) (node (lf 1062946280693907596) (lf 8855419042361449857082) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 9003002017000365523092) (lf 1130511268944838682) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16712122612) (lf 7969849208440028119066) (lf 16712122612) (lf 16712122612))) (node (node (lf 10256632915856606773254) (lf 954855486690852904) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1107989974220062870) (lf 9150548943038434689100) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 14832853197) (lf 1103489672657010736) (lf 14832853197) (lf 14832853197)) (node (lf 3490077) (lf 8781650085962545086532) (lf 3490077) (lf 3490077))) (node (node (lf 2214846487) (lf 9150620983040286703660) (lf 2214846487) (lf 2214846487)) (node (lf 117111747289221) (lf 9150593986731289870426) (lf 117111747289221) (lf 117111747289221)) (node (lf 1108012517094375590) (lf 7674593206973476683784) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3539291)) (node (node (lf 126456052383911) (lf 119858981978166) (lf 126456052383911) (lf 126456052383911)) (node (lf 121509793849485) (lf 1130534357481406472) (lf 121509793849485) (lf 121509793849485)) (node (lf 62129856716849) (lf 7231979437793722482700) (lf 62129856716849) (lf 62129856716849)) (lf 1116991671687872523)))) (node (node (node (node (lf 1597573) (lf 16643981319) (lf 1597573) (lf 1597573)) (node (lf 97318121808009) (lf 8265105215404137693238) (lf 97318121808009) (lf 97318121808009)) (node (lf 1958091) (lf 1130534357749841932) (lf 1958091) (lf 1958091)) (node (lf 13651122103079349665842) (lf 7305604288900155785236) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 3288604689) (lf 8634040082585348653084) (lf 3288604689) (lf 3288604689)) (node (lf 132503030833321) (lf 117661971955796) (lf 132503030833321) (lf 132503030833321)) (node (lf 9076798002144061571222) (lf 1103473179177041956) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 210014103650366) (lf 7674701308757696561188) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 118757994446996) (lf 100067101294636) (lf 118757994446996) (lf 118757994446996)) (node (lf 105015911276699) (lf 963886875201421396) (lf 105015911276699) (lf 105015911276699)) (node (lf 1843297) (lf 1103492972534120516) (lf 1843297) (lf 1843297)) (lf 3178801)) (node (node (lf 2885984291) (lf 126455917625396) (lf 2885984291) (lf 2885984291)) (node (lf 729159) (lf 1080990361923141732) (lf 729159) (lf 729159)) (node (lf 925737) (lf 7010429357724455305228) (lf 925737) (lf 925737)) (lf 3309935))) (node (node (node (lf 11074084997) (lf 123152013983755) (lf 11074084997) (lf 11074084997)) (node (lf 102266125508770) (lf 9150620988537844842550) (lf 102266125508770) (lf 102266125508770)) (node (lf 1728595) (lf 1130517865612050452) (lf 1728595) (lf 1728595)) (node (lf 9224480056518695862450) (lf 8191291198819703324692) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14161207443) (lf 8043555127638289121320) (lf 14161207443) (lf 14161207443)) (node (lf 12282388627) (lf 126458467762266) (lf 12282388627) (lf 12282388627)) (node (lf 136903762043093) (lf 1130534359360454692) (lf 136903762043093) (lf 136903762043093)) (node (lf 3293449) (lf 7674701312056231444522) (lf 3293449) (lf 3293449))) (node (node (lf 102265051635858) (lf 128654404042796) (lf 102265051635858) (lf 102265051635858)) (node (lf 4228341807) (lf 1117009263874310228) (lf 4228341807) (lf 4228341807)) (node (lf 1013430876934635680) (lf 999910175803162698) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3211591)) (node (node (lf 29140078370853) (lf 8634040095779488186420) (lf 29140078370853) (lf 29140078370853)) (node (lf 12175328511995280900106) (lf 138002266234954) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 9224444023324234498218) (lf 7453178237092054122508) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 3506557))) (node (node (node (lf 11342520453) (lf 9150359765465805717532) (lf 11342520453) (lf 11342520453)) (node (lf 11068316686594672459788) (lf 8633995063081749282874) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 46734814781461) (lf 1130514567211335702) (lf 46734814781461) (lf 46734814781461)) (node (lf 7986798679) (lf 7969732114849716273178) (lf 7986798679) (lf 7986798679))) (node (node (lf 12147990677) (lf 8264979106917989695528) (lf 12147990677) (lf 12147990677)) (node (lf 1499191) (lf 131957099724906) (lf 1499191) (lf 1499191)) (node (lf 1558295504352788506) (lf 855777395541000234) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3227927) (lf 8781541996272953114686) (lf 3227927) (lf 3227927))) (node (node (lf 88521223397517) (lf 9150548925446248644652) (lf 88521223397517) (lf 88521223397517)) (node (lf 13624729795) (lf 1035945568885309526) (lf 13624729795) (lf 13624729795)) (node (lf 7449927751) (lf 5682227753418909384712) (lf 7449927751) (lf 7449927751)) (lf 3473749)) (node (node (lf 810742502000967812) (lf 9150620987438333214772) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 42336231399437) (lf 855758703843328008) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449960551) (lf 8191102043237306908684) (lf 7449960551) (lf 7449960551)) (lf 954857684640038923))) (node (node (node (lf 94568470126724) (lf 112160655638556) (lf 94568470126724) (lf 94568470126724)) (node (lf 3288719399) (lf 1035930175722520634) (lf 3288719399) (lf 3288719399)) (node (lf 52232775720983) (lf 1103500666297057306) (lf 52232775720983) (lf 52232775720983)) (node (lf 2056411) (lf 7969903251635556663322) (lf 2056411) (lf 2056411))) (node (node (lf 84023517546408279781031942) (lf 9150593959243499175976) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 8120623145) (lf 8855419052257054507084) (lf 8120623145) (lf 8120623145)) (node (lf 15101304989) (lf 1130517867491098672) (lf 15101304989) (lf 15101304989)) (node (lf 3244321) (lf 8191327260602071187536) (lf 3244321) (lf 3244321))) (node (node (lf 4228112411) (lf 6863008549512073887796) (lf 4228112411) (lf 4228112411)) (node (lf 116561454579844) (lf 1117012562409193562) (lf 116561454579844) (lf 116561454579844)) (node (lf 8121016421) (lf 7674701293364533772296) (lf 8121016421) (lf 8121016421)) (lf 3408225)) (node (node (lf 22542605918217) (lf 128655075131446) (lf 22542605918217) (lf 22542605918217)) (node (lf 114912724033677) (lf 1130491476795719692) (lf 114912724033677) (lf 114912724033677)) (node (lf 132507191877809) (lf 7969849200743446724620) (lf 132507191877809) (lf 132507191877809)) (lf 918836583665713159))))) (node (node (node (node (node (lf 155653) (lf 13690830859) (lf 155653) (lf 155653)) (node (lf 3288670245) (lf 918834386253217846) (lf 3288670245) (lf 3288670245)) (node (lf 8117504253868195217548) (lf 1130500272888872972) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132507124760752) (lf 8191246158425383026700) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 139275) (lf 126454307012636) (lf 139275) (lf 139275)) (node (lf 7449468971) (lf 9150620990736868098106) (lf 7449468971) (lf 7449468971)) (node (lf 103367511432038939215151174) (lf 1130494776672829472) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2007277) (lf 6272631663363885400096) (lf 2007277) (lf 2007277))) (node (node (lf 10805764245) (lf 9150620980841263448104) (lf 10805764245) (lf 10805764245)) (node (lf 34638710399003) (lf 9150593979034708475980) (lf 34638710399003) (lf 34638710399003)) (node (lf 1826911) (lf 882809988421550142) (lf 1826911) (lf 1826911)) (lf 3162407)) (node (node (lf 1318945) (lf 8486322028001467220020) (lf 1318945) (lf 1318945)) (node (lf 14430036163) (lf 9150639022727563657306) (lf 14430036163) (lf 14430036163)) (node (lf 991335) (lf 7674737322161552801800) (lf 991335) (lf 991335)) (lf 3424613))) (node (node (node (lf 1089541) (lf 1053954470104891403) (lf 1089541) (lf 1089541)) (node (lf 96768365985928) (lf 9150566945342316298294) (lf 96768365985928) (lf 96768365985928)) (node (lf 1712209) (lf 1130491477332590612) (lf 1712209) (lf 1712209)) (node (lf 2007219) (lf 7674566191972782178324) (lf 2007219) (lf 2007219))) (node (node (lf 1812111379) (lf 1008892085149630492) (lf 1812111379) (lf 1812111379)) (node (lf 131953275011240) (lf 128657088397396) (lf 131953275011240) (lf 131953275011240)) (node (lf 53332287348821) (lf 1103486373316771876) (lf 53332287348821) (lf 53332287348821)) (node (lf 3252619) (lf 8191246171619522560036) (lf 3252619) (lf 3252619))) (node (node (lf 50029725442067) (lf 7527109346167288709164) (lf 50029725442067) (lf 50029725442067)) (node (lf 1126004372998013082) (lf 981901273710936148) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1585320401457315872) (lf 1130514570432561222) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3424565)) (node (node (lf 11476967587) (lf 8265060178308352278580) (lf 11476967587) (lf 11476967587)) (node (lf 729157) (lf 9150639029324633423974) (lf 729157) (lf 729157)) (node (lf 1630363545429098570) (lf 7969660049559096819724) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3424627))) (node (node (node (lf 11074183301) (lf 1080992560946429963) (lf 11074183301) (lf 11074183301)) (node (lf 1417261) (lf 117660227125306) (lf 1417261) (lf 1417261)) (node (lf 14430150867) (lf 1130488178931875862) (lf 14430150867) (lf 14430150867)) (node (lf 958517) (lf 7305766419586253045782) (lf 958517) (lf 958517))) (node (node (lf 46732801187861) (lf 7822230227550390878248) (lf 46732801187861) (lf 46732801187861)) (node (lf 3557187621) (lf 126458870415456) (lf 3557187621) (lf 3557187621)) (node (lf 15101272277) (lf 1103489671985922086) (lf 15101272277) (lf 15101272277)) (node (lf 3293453) (lf 8781650071668893925418) (lf 3293453) (lf 3293453))) (node (node (lf 1286173) (lf 8486421102795223040044) (lf 1286173) (lf 1286173)) (node (lf 1564858) (lf 9150639019429028773972) (lf 1564858) (lf 1564858)) (node (lf 15772475619) (lf 999913474338046032) (lf 15772475619) (lf 15772475619)) (lf 3244363)) (node (node (lf 88253503491431971867082756) (lf 9150566944242804670516) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 120410282221763) (lf 1130484879457419272) (lf 120410282221763) (lf 120410282221763)) (node (lf 15906726093) (lf 7010483400919983849484) (lf 15906726093) (lf 15906726093)) (lf 3441023))) (node (node (node (lf 614411) (lf 8486313007608072929308) (lf 614411) (lf 614411)) (node (lf 130303739125925) (lf 8043744288718243676218) (lf 130303739125925) (lf 130303739125925)) (node (lf 12544308436063486509076) (lf 1130534358420930582) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 16577781975) (lf 7674611231267590848538) (lf 16577781975) (lf 16577781975))) (node (node (lf 99516339626117) (lf 123156577386536) (lf 99516339626117) (lf 99516339626117)) (node (lf 34638307581975) (lf 954875277900152908) (lf 34638307581975) (lf 34638307581975)) (node (lf 9224371956933029675210) (lf 1130514568553513002) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3244315) (lf 8781623061066245931070) (lf 3244315) (lf 3244315))) (node (node (lf 88521223348365) (lf 8634085127377715462188) (lf 88521223348365) (lf 88521223348365)) (node (lf 8338874188302428700867) (lf 9150621006130030886998) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 127008828350631) (lf 7305586267904576503816) (lf 127008828350631) (lf 127008828350631)) (lf 3424599)) (node (node (lf 88859811120685952352403462) (lf 8043618185729653817398) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1495239061920055308) (lf 1103492968507588616) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 16175194347) (lf 7453250294686092181516) (lf 16175194347) (lf 16175194347)) (lf 1080958476085461003)))) (node (node (node (node (lf 548875) (lf 14630469643) (lf 548875) (lf 548875)) (node (lf 3288670217) (lf 8043735279319965663286) (lf 3288670217) (lf 3288670217)) (node (lf 8707854109071898083468) (lf 1130512367516958732) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 958547) (lf 8191264172823892541452) (lf 958547) (lf 958547))) (node (node (lf 1140957193) (lf 8265060165114212745244) (lf 1140957193) (lf 1140957193)) (node (lf 1450033) (lf 116561923440716) (lf 1450033) (lf 1450033)) (node (lf 122610110881943) (lf 1103489671583268896) (lf 122610110881943) (lf 122610110881943)) (node (lf 7986864223) (lf 7010528450110397169700) (lf 7986864223) (lf 7986864223))) (node (node (lf 14563942551) (lf 98967589650476) (lf 14563942551) (lf 14563942551)) (node (lf 34638576050203) (lf 1117004865827799116) (lf 34638576050203) (lf 34638576050203)) (node (lf 6376087639) (lf 936853183950094398) (lf 6376087639) (lf 6376087639)) (lf 3326247)) (node (node (lf 10625756950164884652048) (lf 9150422829054728552500) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 126458200121538) (lf 1080987063388242016) (lf 126458200121538) (lf 126458200121538)) (node (lf 925797) (lf 5534689831825006821388) (lf 925797) (lf 925797)) (lf 3359083))) (node (node (node (lf 4630585349) (lf 981902372551442443) (lf 4630585349) (lf 4630585349)) (node (lf 90067113590792198824411146) (lf 9150593966940080570422) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7584096337) (lf 1130500273425743892) (lf 7584096337) (lf 7584096337)) (node (lf 2023603) (lf 7969849205141493235732) (lf 2023603) (lf 2023603))) (node (node (lf 5570256915) (lf 1080949679992897564) (lf 5570256915) (lf 5570256915)) (node (lf 3959873587) (lf 14362116182) (lf 3959873587) (lf 3959873587)) (node (lf 66526963769431) (lf 1130512369127571492) (lf 66526963769431) (lf 66526963769431)) (node (lf 3416479) (lf 8781623046772594769956) (lf 3416479) (lf 3416479))) (node (node (lf 85232590831888008332066826) (lf 112161729380396) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4094124077) (lf 1008922871475208276) (lf 4094124077) (lf 4094124077)) (node (lf 123710025113761) (lf 1103500669249847366) (lf 123710025113761) (lf 123710025113761)) (lf 3359035)) (node (node (lf 12013854883) (lf 9150503893848021368884) (lf 12013854883) (lf 12013854883)) (node (lf 663561) (lf 137998105485324) (lf 663561) (lf 663561)) (node (lf 131407546245323) (lf 7453160222693544607756) (lf 131407546245323) (lf 131407546245323)) (lf 3187075))) (node (node (node (lf 73735) (lf 6715371533333206204444) (lf 73735) (lf 73735)) (node (lf 24741897609229) (lf 126456320278586) (lf 24741897609229) (lf 24741897609229)) (node (lf 14698602707) (lf 1103473178237517846) (lf 14698602707) (lf 14698602707)) (node (lf 2023543) (lf 7969930271034297679894) (lf 2023543) (lf 2023543))) (node (node (lf 10537312403) (lf 7527091329569755938856) (lf 10537312403) (lf 10537312403)) (node (lf 33538661720085) (lf 15435874404) (lf 33538661720085) (lf 33538661720085)) (node (lf 1794139) (lf 1103496269055787046) (lf 1794139) (lf 1794139)) (node (lf 3260687) (lf 7674728344649111994430) (lf 3260687) (lf 3260687))) (node (node (lf 15944730714125) (lf 954857685714108460) (lf 15944730714125) (lf 15944730714125)) (node (lf 5033746499) (lf 8634058128869695373398) (lf 5033746499) (lf 5033746499)) (node (lf 15772442787) (lf 1130534362313244752) (lf 15772442787) (lf 15772442787)) (lf 3391821)) (node (node (lf 99517413531813) (lf 8855446060660679245876) (lf 99517413531813) (lf 99517413531813)) (node (lf 15772246211) (lf 1103472077786349576) (lf 15772246211) (lf 15772246211)) (node (lf 15906480301) (lf 7674566187574735667212) (lf 15906480301) (lf 15906480301)) (lf 774704900767711243))) (node (node (node (lf 80999653353768227677749252) (lf 100066027552796) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 130303739076749) (lf 981886980059775034) (lf 130303739076749) (lf 130303739076749)) (node (lf 9003002018649834406084) (lf 1130496975293464602) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2039929) (lf 8191147086930162090010) (lf 2039929) (lf 2039929))) (node (node (lf 7822230220957683957892) (lf 131952670539816) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1107989974220161190) (lf 8043744298613848326220) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 9224371956382669815962) (lf 1130525563669954602) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3391773) (lf 7969930296323065118788) (lf 3391773) (lf 3391773))) (node (node (lf 990878240020267148) (lf 1080958476085919788) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 6778691653) (lf 8486511200076538052698) (lf 6778691653) (lf 6778691653)) (node (lf 1108016365720846534) (lf 7453178234893030866952) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3440987)) (node (node (lf 127005875298467) (lf 112162400469046) (lf 127005875298467) (lf 127005875298467)) (node (lf 114912724082829) (lf 1103500665089097736) (lf 114912724082829) (lf 114912724082829)) (node (lf 1974385) (lf 8781415867995595816972) (lf 1974385) (lf 1974385)) (lf 98962757812235)))) (node (node (node (node (lf 77978150488493595035746308) (lf 15704342535) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 97318121824421) (lf 8855392018564662329398) (lf 97318121824421) (lf 97318121824421)) (node (lf 1958097) (lf 1103500665357533196) (lf 1958097) (lf 1958097)) (node (lf 811091) (lf 8781650055176219508748) (lf 811091) (lf 811091))) (node (node (lf 2214731785) (lf 9150503880653881835548) (lf 2214731785) (lf 2214731785)) (node (lf 11216124826914795126800) (lf 13691027532) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 135804116066455) (lf 1103500666699710496) (lf 135804116066455) (lf 135804116066455)) (node (lf 210014640652382) (lf 8191120070829955956772) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 14563844233) (lf 8486313016404165951532) (lf 14563844233) (lf 14563844233)) (node (lf 11584825526706189451290) (lf 9150666036628746534988) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 15101321431) (lf 1130525565012131902) (lf 15101321431) (lf 15101321431)) (lf 3457325)) (node (node (lf 15033704604) (lf 119858847760436) (lf 15033704604) (lf 15033704604)) (node (lf 5973352519) (lf 9150639026026098540640) (lf 5973352519) (lf 5973352519)) (node (lf 827433) (lf 6124985642184786214924) (lf 827433) (lf 827433)) (lf 3506539))) (node (node (node (lf 4630683653) (lf 1008926169741606923) (lf 4630683653) (lf 4630683653)) (node (lf 129204227498147) (lf 1116992771199893558) (lf 129204227498147) (lf 129204227498147)) (node (lf 16175079633) (lf 1130512368053829652) (lf 16175079633) (lf 16175079633)) (node (lf 1859795) (lf 7674755343157132083220) (lf 1859795) (lf 1859795))) (node (node (lf 14161191059) (lf 9150638988642703196188) (lf 14161191059) (lf 14161191059)) (node (lf 12148170899) (lf 136353804124246) (lf 12148170899) (lf 12148170899)) (node (lf 8120901717) (lf 1103500666968145956) (lf 8120901717) (lf 8120901717)) (node (lf 3211529) (lf 8781587019075087368230) (lf 3211529) (lf 3211529))) (node (node (lf 120407060603027) (lf 123156845821996) (lf 120407060603027) (lf 120407060603027)) (node (lf 4094009373) (lf 1035944469373681748) (lf 4094009373) (lf 4094009373)) (node (lf 1013431976714764448) (lf 936859781019861066) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3277119)) (node (node (lf 8338730055520019054755) (lf 8043744285419708792884) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 58829979623499) (lf 138000118751274) (lf 58829979623499) (lf 58829979623499)) (node (lf 131407411765419) (lf 7010456379322219577356) (lf 131407411765419) (lf 131407411765419)) (lf 3416479))) (node (node (node (lf 1122313) (lf 94568469331996) (lf 1122313) (lf 1122313)) (node (lf 11068316686594672508964) (lf 8043699252721969889338) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 14698569875) (lf 1103486372377247766) (lf 14698569875) (lf 14698569875)) (node (lf 974951) (lf 7305631313796454940698) (lf 974951) (lf 974951))) (node (node (lf 117108525670547) (lf 9150404808059149271080) (lf 117108525670547) (lf 117108525670547)) (node (lf 134152566751380) (lf 128658296356966) (lf 134152566751380) (lf 134152566751380)) (node (lf 1558297154224275530) (lf 1103512761730449446) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3195157) (lf 7674737351848366751806) (lf 3195157) (lf 3195157))) (node (node (lf 10478020865789331144716) (lf 8043744281021662281772) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 13624713411) (lf 8486511197877514797142) (lf 13624713411) (lf 13624713411)) (node (lf 6778560549) (lf 1071978764957499486) (lf 6778560549) (lf 6778560549)) (lf 3375445)) (node (node (lf 810742502202319010) (lf 1080962874132430900) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 1679437) (lf 1130496974085505032) (lf 1679437) (lf 1679437)) (node (lf 7584211051) (lf 7674584201973245181964) (lf 7584211051) (lf 7584211051)) (lf 11543085063))) (node (node (node (lf 112710479093893) (lf 7527109337371195686940) (lf 112710479093893) (lf 112710479093893)) (node (lf 1062944631225090188) (lf 9150566947541339553850) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 9003002018649834291348) (lf 1130512368456482842) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 136905708437720) (lf 8191210137324945391642) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 10256777031044682629126) (lf 9150539916047970631720) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 9076653868811560468630) (lf 8265123241897275113548) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14832853149) (lf 1130512369932877872) (lf 14832853149) (lf 14832853149)) (node (lf 3522845) (lf 7969930297422576746566) (lf 3522845) (lf 3522845))) (node (node (lf 4228128799) (lf 8855491092258906521644) (lf 4228128799) (lf 4228128799)) (node (lf 116561924366530) (lf 1035947767908565082) (lf 116561924366530) (lf 116561924366530)) (node (lf 1108016365720617126) (lf 7453250292487068925960) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3277151)) (node (node (lf 126456052375714) (lf 123157516910646) (lf 126456052375714) (lf 126456052375714)) (node (lf 130305886871693) (lf 1130484879725854732) (lf 130305886871693) (lf 130305886871693)) (node (lf 7583965233) (lf 7305766414088694906892) (lf 7583965233) (lf 7583965233)) (lf 12214255627)))) (node (node (node (node (lf 1335443) (lf 16643981323) (lf 1335443) (lf 1335443)) (node (lf 792726454291169416) (lf 8486466144289054965814) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1827015) (lf 1103464382010146836) (lf 1827015) (lf 1827015)) (node (lf 2023669) (lf 7674539170375017906196) (lf 2023669) (lf 2023669))) (node (node (lf 5436088337) (lf 9150548916650155622428) (lf 5436088337) (lf 5436088337)) (node (lf 11879678120) (lf 119860995244116) (lf 11879678120) (lf 11879678120)) (node (lf 9076770979996205891734) (lf 1130494776941264932) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3162371) (lf 8191210142822503530532) (lf 3162371) (lf 3162371))) (node (node (lf 118757323341960) (lf 8264961094718503436332) (lf 118757323341960) (lf 118757323341960)) (node (lf 105015911211163) (lf 8634040113371674230868) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332690018337) (lf 1103496271069052996) (lf 53332690018337) (lf 53332690018337)) (lf 3211569)) (node (node (lf 2886000675) (lf 128654940913716) (lf 2886000675) (lf 2886000675)) (node (lf 5973270537) (lf 1117019159478976612) (lf 5973270537) (lf 5973270537)) (node (lf 991273) (lf 7231790286609372577804) (lf 991273) (lf 991273)) (lf 3457393))) (node (node (node (lf 13221568645) (lf 1053965465221333003) (lf 13221568645) (lf 13221568645)) (node (lf 128654404575394) (lf 8855491097756464660534) (lf 128654404575394) (lf 128654404575394)) (node (lf 5839167571) (lf 1103500665894404116) (lf 5839167571) (lf 5839167571)) (node (lf 2007157) (lf 5903651740395191353366) (lf 2007157) (lf 2007157))) (node (node (lf 12013756563) (lf 8264916056523206393896) (lf 12013756563) (lf 12013756563)) (node (lf 12550824099) (lf 128657491050586) (lf 12550824099) (lf 12550824099)) (node (lf 14564384981) (lf 1130496976098770982) (lf 14564384981) (lf 14564384981)) (node (lf 3178765) (lf 7969849217236121141290) (lf 3178765) (lf 3178765))) (node (node (lf 119857237680274) (lf 131952938975276) (lf 119857237680274) (lf 119857237680274)) (node (lf 4228341791) (lf 8634112170965712289876) (lf 4228341791) (lf 4228341791)) (node (lf 1859683) (lf 1130525565817438282) (lf 1859683) (lf 1859683)) (lf 3227975)) (node (node (lf 55528357437477) (lf 9150548929844295155764) (lf 55528357437477) (lf 55528357437477)) (node (lf 12175328519691862294538) (lf 138003608412254) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 9224444023324234301610) (lf 7674539165976971395084) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3539325))) (node (node (node (lf 11275411588) (lf 98966515908636) (lf 11275411588) (lf 11275411588)) (node (lf 97318390292645) (lf 9150503897146556252218) (lf 97318390292645) (lf 97318390292645)) (node (lf 48933972254741) (lf 1130517865746268182) (lf 48933972254741) (lf 48933972254741)) (node (lf 7986667575) (lf 6494019610548032061466) (lf 7986667575) (lf 7986667575))) (node (node (lf 14295474325) (lf 112161460944936) (lf 14295474325) (lf 14295474325)) (node (lf 4228309031) (lf 136355146301546) (lf 4228309031) (lf 4228309031)) (node (lf 12765570287405265141786) (lf 1130507971483648042) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3277079) (lf 7674755366246876266558) (lf 3277079) (lf 3277079))) (node (node (lf 121506840682651) (lf 8265123224305089069100) (lf 121506840682651) (lf 121506840682651)) (node (lf 14161600707) (lf 1053959967663226966) (lf 14161600707) (lf 14161600707)) (node (lf 7449927719) (lf 5903588682303826657288) (lf 7449927719) (lf 7449927719)) (lf 3490133)) (node (node (lf 810742502202318980) (lf 9150639001836842729524) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 44535388872717) (lf 1130507969201946632) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449960495) (lf 8781397853597086302220) (lf 7449960495) (lf 7449960495)) (lf 981879282806915083))) (node (node (node (lf 112160656171140) (lf 116558702215196) (lf 112160656171140) (lf 112160656171140)) (node (lf 4228259887) (lf 1080966172667314234) (lf 4228259887) (lf 4228259887)) (node (lf 48934106488855) (lf 1130525562596212762) (lf 48934106488855) (lf 48934106488855)) (node (lf 2056379) (lf 8191264180520473935898) (lf 2056379) (lf 2056379))) (node (node (lf 12282159251) (lf 1035920280117870632) (lf 12282159251) (lf 12282159251)) (node (lf 8120606761) (lf 9150566957436944203852) (lf 8120606761) (lf 8120606761)) (node (lf 14832804045) (lf 1103500667773452336) (lf 14832804045) (lf 14832804045)) (node (lf 3277089) (lf 8781623070961850581072) (lf 3277089) (lf 3277089))) (node (node (lf 6375596059) (lf 100067638165556) (lf 6375596059) (lf 6375596059)) (node (lf 116561924366468) (lf 8634112174264247173210) (lf 116561924366468) (lf 116561924366468)) (node (lf 843877) (lf 8781505937789120135176) (lf 843877) (lf 843877)) (lf 3440993)) (node (node (lf 2751782949) (lf 131953610063926) (lf 2751782949) (lf 2751782949)) (node (lf 130306155323533) (lf 1103472078054785036) (lf 130306155323533) (lf 130306155323533)) (node (lf 132507057660081) (lf 8191210129628363997196) (lf 132507057660081) (lf 132507057660081)) (lf 981886979388424199))))) (node (node (node (node (node (lf 286725) (lf 14227767307) (lf 286725) (lf 286725)) (node (lf 26940786647049) (lf 8486421108292781178934) (lf 26940786647049) (lf 26940786647049)) (node (lf 8707800064226900869260) (lf 1130507969470382092) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 132506990543024) (lf 8781541968785162420236) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 253963) (lf 128653330300956) (lf 253963) (lf 253963)) (node (lf 4228243495) (lf 8855491099955487916090) (lf 4228243495) (lf 4228243495)) (node (lf 103367511432038939215151126) (lf 1130496975696117792) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2007261) (lf 8781397864592202580000) (lf 2007261) (lf 2007261))) (node (node (lf 10134659209) (lf 9150638995239772962856) (lf 10134659209) (lf 10134659209)) (node (lf 33539064422427) (lf 1035940071327170636) (lf 33539064422427) (lf 33539064422427)) (node (lf 53332690034775) (lf 1130511271360757822) (lf 53332690034775) (lf 53332690034775)) (lf 3227943)) (node (node (lf 53328528793629) (lf 9150404814656219037748) (lf 53328528793629) (lf 53328528793629)) (node (lf 15503777987) (lf 9150666044325327929434) (lf 15503777987) (lf 15503777987)) (node (lf 8121016361) (lf 7969885227341442498568) (lf 8121016361) (lf 8121016361)) (lf 3457381))) (node (node (node (lf 872488965) (lf 1080976068271767563) (lf 872488965) (lf 872488965)) (node (lf 1400875) (lf 1008906378800791606) (lf 1400875) (lf 1400875)) (node (lf 6510223437) (lf 1130494775867523092) (lf 6510223437) (lf 6510223437)) (node (lf 2056439) (lf 7453250299084138692628) (lf 2056439) (lf 2056439))) (node (node (lf 1812127763) (lf 9150593952646429409308) (lf 1812127763) (lf 1812127763)) (node (lf 1466419) (lf 136353669906516) (lf 1466419) (lf 1466419)) (node (lf 5973401685) (lf 1130507971080994852) (lf 5973401685) (lf 5973401685)) (node (lf 3260675) (lf 7969903257133114802212) (lf 3260675) (lf 3260675))) (node (node (lf 50031738724379) (lf 8043618180232095678508) (lf 50031738724379) (lf 50031738724379)) (node (lf 1126002723126591642) (lf 8486484175180238897236) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1585320401457250336) (lf 936857581996605510) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3506485)) (node (node (lf 12013838499) (lf 918833286741590068) (lf 12013838499) (lf 12013838499)) (node (lf 5973254153) (lf 9150666050922397696102) (lf 5973254153) (lf 5973254153)) (node (lf 1630363545429098538) (lf 8191020978444014092300) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3506547))) (node (node (node (lf 13221666949) (lf 1117021358502264839) (lf 13221666949) (lf 13221666949)) (node (lf 26941055131685) (lf 119859250413626) (lf 26941055131685) (lf 26941055131685)) (node (lf 14698586323) (lf 1130491477466808342) (lf 14698586323) (lf 14698586323)) (node (lf 2040053) (lf 7969849206241004863510) (lf 2040053) (lf 2040053))) (node (node (lf 46732801122309) (lf 9150395800859894513704) (lf 46732801122309) (lf 46732801122309)) (node (lf 3557187605) (lf 128657893703776) (lf 3557187605) (lf 3557187605)) (node (lf 16711885013) (lf 1103490771497566246) (lf 16711885013) (lf 16711885013)) (node (lf 3162383) (lf 7969876242132420296752) (lf 3162383) (lf 3162383))) (node (node (lf 18143888236565) (lf 8633995055385167888428) (lf 18143888236565) (lf 18143888236565)) (node (lf 1564854) (lf 9150666041026793046100) (lf 1564854) (lf 1564854)) (node (lf 15504007363) (lf 1130525566220091472) (lf 15504007363) (lf 15504007363)) (lf 3293515)) (node (node (lf 95119098552483) (lf 1008905279289163828) (lf 95119098552483) (lf 95119098552483)) (node (lf 129206375243971) (lf 1130485978969063432) (lf 129206375243971) (lf 129206375243971)) (node (lf 15906726061) (lf 7231844329804901122060) (lf 15906726061) (lf 15906726061)) (lf 3473791))) (node (node (node (lf 1155085) (lf 8633886960198017777692) (lf 1155085) (lf 1155085)) (node (lf 130303739125901) (lf 8265105217603160948794) (lf 130303739125901) (lf 130303739125901)) (node (lf 119311307530437) (lf 1130491477735243802) (lf 119311307530437) (lf 119311307530437)) (node (lf 16577781943) (lf 7969759136447480545306) (lf 16577781943) (lf 16577781943))) (node (node (lf 117108525670533) (lf 11275108392) (lf 117108525670533) (lf 117108525670533)) (node (lf 105015642841255) (lf 8486457149184428113996) (lf 105015642841255) (lf 105015642841255)) (node (lf 9224371956933029675162) (lf 1130517867088445482) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3277083) (lf 7674737355146901635140) (lf 3277083) (lf 3277083))) (node (node (lf 121506840682637) (lf 9150593961442522431532) (lf 121506840682637) (lf 121506840682637)) (node (lf 1613893) (lf 9150639020528540401750) (lf 1613893) (lf 1613893)) (node (lf 135805726941383) (lf 7674521149379438624776) (lf 135805726941383) (lf 135805726941383)) (lf 3490135)) (node (node (lf 100616656707747) (lf 8486340043499488362550) (lf 100616656707747) (lf 100616656707747)) (node (lf 114912724082885) (lf 1130514566271811592) (lf 114912724082885) (lf 114912724082885)) (node (lf 16175194343) (lf 7674611223571009454092) (lf 16175194343) (lf 16175194343)) (lf 1116987273641295879)))) (node (node (node (node (lf 286739) (lf 15033171979) (lf 286739) (lf 286739)) (node (lf 401449) (lf 8265096208204882935862) (lf 401449) (lf 401449)) (node (lf 1712331) (lf 1130514566540247052) (lf 1712331) (lf 1712331)) (node (lf 974947) (lf 8781559983183671934988) (lf 974947) (lf 974947))) (node (node (lf 2214731789) (lf 8486421093999130017820) (lf 2214731789) (lf 2214731789)) (node (lf 62125695672361) (lf 117661435084876) (lf 62125695672361) (lf 62125695672361)) (node (lf 135804250415303) (lf 1130512368859136032) (lf 135804250415303) (lf 135804250415303)) (node (lf 7986864191) (lf 7453250307880231714852) (lf 7986864191) (lf 7986864191))) (node (node (lf 14563860617) (lf 7527082324569524437036) (lf 14563860617) (lf 14563860617)) (node (lf 32439015923739) (lf 8855473095452583051340) (lf 32439015923739) (lf 32439015923739)) (node (lf 12913153249393756520478) (lf 1130517868430622782) (lf 12913153249393756520478) (lf 12913153249393756520478)) (lf 3195179)) (node (node (lf 10625756950164884652048) (lf 112162266251316) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 5436399685) (lf 1117015860944076896) (lf 5436399685) (lf 5436399685)) (node (lf 7584129065) (lf 5682263784414951669772) (lf 7584129065) (lf 7584129065)) (lf 3391851))) (node (node (node (lf 1409392645) (lf 1008923970718318603) (lf 1409392645) (lf 1409392645)) (node (lf 90068884532267570048622602) (lf 1035927976699265078) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 6510223377) (lf 1130507970007253012) (lf 6510223377) (lf 6510223377)) (node (lf 2056419) (lf 8191210134026410508308) (lf 2056419) (lf 2056419))) (node (node (lf 10134659219) (lf 1116978477548732444) (lf 10134659219) (lf 10134659219)) (node (lf 12282405043) (lf 126458199326806) (lf 12282405043) (lf 12282405043)) (node (lf 8120901719) (lf 1130514568150859812) (lf 8120901719) (lf 8120901719)) (node (lf 3482023) (lf 7231979452087373643814) (lf 3482023) (lf 3482023))) (node (node (lf 85232590957989897477251082) (lf 116559775957036) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 4094124061) (lf 8486511196778003169364) (lf 4094124061) (lf 4094124061)) (node (lf 123709890961617) (lf 1130525565549002822) (lf 123709890961617) (lf 123709890961617)) (lf 3391803)) (node (node (lf 15235080355) (lf 8265096207105371308084) (lf 15235080355) (lf 15235080355)) (node (lf 729097) (lf 137999045009434) (lf 729097) (lf 729097)) (node (lf 131407546245291) (lf 8781325796003048243212) (lf 131407546245291) (lf 131407546245291)) (lf 3219847))) (node (node (node (lf 188423) (lf 92369446043676) (lf 188423) (lf 188423)) (node (lf 33538124898317) (lf 128655343566906) (lf 33538124898317) (lf 33538124898317)) (node (lf 14430134467) (lf 1130494776001740822) (lf 14430134467) (lf 14430134467)) (node (lf 991351) (lf 6272613645666841002010) (lf 991351) (lf 991351))) (node (node (lf 12147925139) (lf 7822239234749645635624) (lf 12147925139) (lf 12147925139)) (node (lf 93091568025196665124454420) (lf 15704342628) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 52232909905995) (lf 1130517866820010022) (lf 52232909905995) (lf 52232909905995)) (node (lf 3293455) (lf 7969876249829001691198) (lf 3293455) (lf 3293455))) (node (node (lf 18143888187405) (lf 8486457131592242069548) (lf 18143888187405) (lf 18143888187405)) (node (lf 5570650179) (lf 8855419057754612645974) (lf 5570650179) (lf 5570650179)) (node (lf 1053968771877191842) (lf 1103503968992739416) (lf 1053968771877191842) (lf 1053968771877191842)) (lf 3457357)) (node (node (lf 95119098552453) (lf 9150593965840568942644) (lf 95119098552453) (lf 95119098552453)) (node (lf 15772377291) (lf 1130493675550572552) (lf 15772377291) (lf 15772377291)) (node (lf 1080994218401956012) (lf 6272631652368769122316) (lf 1080994218401956012) (lf 1080994218401956012)) (lf 10469212171))) (node (node (node (lf 81000833945388945089052676) (lf 819740900799725596) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 792728653582860428) (lf 8486484160886587736122) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 9003002018649834406036) (lf 1130500273828397082) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 991351) (lf 7231979445490303877146) (lf 991351) (lf 991351))) (node (node (lf 1237015) (lf 136350717116456) (lf 1237015) (lf 1237015)) (node (lf 1107989974220161174) (lf 8265105227498765598796) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 15101305051) (lf 1130534359763107882) (lf 15101305051) (lf 15101305051)) (node (lf 3440925) (lf 8781587035567761784900) (lf 3440925) (lf 3440925))) (node (node (lf 990879889489035404) (lf 1116987273641754668) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 55531042086981) (lf 8634085152666482901082) (lf 55531042086981) (lf 55531042086981)) (node (lf 1108016365720846502) (lf 6494001586253917896712) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3473755)) (node (node (lf 100066833784994) (lf 116560447045686) (lf 100066833784994) (lf 100066833784994)) (node (lf 130305886871749) (lf 1130525561388253192) (lf 130305886871749) (lf 130305886871749)) (node (lf 7584211025) (lf 7453277316283856453644) (lf 7584211025) (lf 7584211025)) (lf 1053941275965161483)))) (node (node (node (node (lf 1204357) (lf 15704342539) (lf 1204357) (lf 1204357)) (node (lf 92919941079177) (lf 9150539923744552026166) (lf 92919941079177) (lf 92919941079177)) (node (lf 1663175) (lf 1130522263121756172) (lf 1663175) (lf 1663175)) (node (lf 811059) (lf 7010456383720266088468) (lf 811059) (lf 811059))) (node (node (lf 3288473609) (lf 954848889621086236) (lf 3288473609) (lf 3288473609)) (node (lf 11216124826914795094032) (lf 128656551526476) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 9076798002144061571270) (lf 1130525562998865952) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 210014640652350) (lf 7969786163542802956324) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 14563942537) (lf 8633886968994110799916) (lf 14563942537) (lf 14563942537)) (node (lf 11584834533905444192282) (lf 8043744303011894837332) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 14967070935) (lf 1130534361105285182) (lf 14967070935) (lf 14967070935)) (lf 3506477)) (node (node (lf 1335331) (lf 123157382692916) (lf 1335331) (lf 1335331)) (node (lf 663623) (lf 9150666047623862812768) (lf 663623) (lf 663623)) (node (lf 991345) (lf 6272559594774731063308) (lf 991345) (lf 991345)) (lf 3539307))) (node (node (node (lf 9463472261) (lf 1053962166686400519) (lf 9463472261) (lf 9463472261)) (node (lf 129205167038635) (lf 8634112154473037873206) (lf 129205167038635) (lf 129205167038635)) (node (lf 132506252353741) (lf 1130514567077117972) (lf 132506252353741) (lf 132506252353741)) (node (lf 1859763) (lf 8191264177221939052564) (lf 1859763) (lf 1859763))) (node (node (lf 10403111059) (lf 9150666010240467468316) (lf 10403111059) (lf 10403111059)) (node (lf 12550856883) (lf 123159932829786) (lf 12550856883) (lf 12550856883)) (node (lf 8120967257) (lf 1103503965503078436) (lf 8120967257) (lf 8120967257)) (node (lf 3227913) (lf 7969786166841337839658) (lf 3227913) (lf 3227913))) (node (node (lf 120409073885339) (lf 11543543852) (lf 120409073885339) (lf 120409073885339)) (node (lf 1564735) (lf 1053958868151599188) (lf 1564735) (lf 1564735)) (node (lf 1013431976714698912) (lf 1130517869235929162) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3350935)) (node (node (lf 1351717) (lf 8265105214304626065460) (lf 1351717) (lf 1351717)) (node (lf 58829979607107) (lf 138001460928574) (lf 58829979607107) (lf 58829979607107)) (node (lf 129207851638955) (lf 7231817308207136849932) (lf 129207851638955) (lf 129207851638955)) (lf 3441021))) (node (node (node (lf 2751602697) (lf 8486276978811053899804) (lf 2751602697) (lf 2751602697)) (node (lf 11068316686594672508940) (lf 918836585276473402) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 8043744303020015894674) (lf 1130507970141470742) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 974935) (lf 7674566195271317061658) (lf 974935) (lf 974935))) (node (node (lf 117110136283283) (lf 102265856147496) (lf 117110136283283) (lf 117110136283283)) (node (lf 1098977826827436180) (lf 131956831289446) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1558297154224275482) (lf 1130534359494672422) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3227925) (lf 7969885257028256448574) (lf 3227925) (lf 3227925))) (node (node (lf 10478020867438799912972) (lf 8265105209906579554348) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 14161584323) (lf 8855446079352376918102) (lf 14161584323) (lf 14161584323)) (node (lf 13134604253569890156580) (lf 1130534363252768862) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3391829)) (node (node (lf 774711505958748292) (lf 1116991671688265780) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 44535388921925) (lf 1103478674856214536) (lf 44535388921925) (lf 44535388921925)) (node (lf 7584211047) (lf 7969732107153134878732) (lf 7584211047) (lf 7584211047)) (lf 11543085067))) (node (node (node (lf 112711552835717) (lf 8043618171436002656284) (lf 112711552835717) (lf 112711552835717)) (node (lf 1062946280693858444) (lf 1008908577824047162) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1761367) (lf 1130514567479771162) (lf 1761367) (lf 1761367)) (node (lf 16712106200) (lf 7453367395972985421850) (lf 16712106200) (lf 16712106200))) (node (node (lf 10256777044238822162438) (lf 8265105207707556298792) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 3691421737) (lf 981896875664425036) (lf 3691421737) (lf 3691421737)) (node (lf 15101305045) (lf 1130514568956166192) (lf 15101305045) (lf 15101305045)) (node (lf 3178785) (lf 7969930299621600002122) (lf 3178785) (lf 3178785))) (node (node (lf 6375612447) (lf 9150638997438796218412) (lf 6375612447) (lf 6375612447)) (node (lf 954875284410613892) (lf 1053962166686482522) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 9076870067985174806694) (lf 7231979435594699227144) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3318163)) (node (node (lf 1384489) (lf 12214632502) (lf 1384489) (lf 1384489)) (node (lf 121510062301381) (lf 1130485979237498892) (lf 121510062301381) (lf 121510062301381)) (node (lf 1657386792661942320) (lf 7453340366678639755276) (lf 1657386792661942320) (lf 1657386792661942320)) (lf 12482723847)))) (node (node (node (node (lf 1597587) (lf 981896874993221643) (lf 1597587) (lf 1597587)) (node (lf 96768366002340) (lf 9150548930943806783542) (lf 96768366002340) (lf 96768366002340)) (node (lf 1958087) (lf 1130485979774369812) (lf 1958087) (lf 1958087)) (node (lf 2056437) (lf 7010483405318030360596) (lf 2056437) (lf 2056437))) (node (node (lf 5436219409) (lf 981870487385358364) (lf 5436219409) (lf 5436219409)) (node (lf 131953275011240) (lf 123159530176596) (lf 131953275011240) (lf 131953275011240)) (node (lf 9076798002144061472918) (lf 1130496975964553252) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3187075) (lf 7305793448880598712356) (lf 3187075) (lf 3187075))) (node (node (lf 118757994446984) (lf 8633895976193365557292) (lf 118757994446984) (lf 118757994446984)) (node (lf 102816351084699) (lf 8855401042256591503444) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332689952801) (lf 1103500669115629636) (lf 53332689952801) (lf 53332689952801)) (lf 3260721)) (node (node (lf 3422904355) (lf 131953475846196) (lf 3422904355) (lf 3422904355)) (node (lf 581641) (lf 1080992560946430052) (lf 581641) (lf 581641)) (node (lf 61030076801099) (lf 7305577262904345001996) (lf 61030076801099) (lf 61030076801099)) (lf 3482023))) (node (node (node (lf 10000375941) (lf 1080987063388209163) (lf 10000375941) (lf 10000375941)) (node (lf 128655344107691) (lf 9150639002936354357302) (lf 128655344107691) (lf 128655344107691)) (node (lf 6107603027) (lf 1130525562193559572) (lf 6107603027) (lf 6107603027)) (node (lf 991349) (lf 7010456384819777716246) (lf 991349) (lf 991349))) (node (node (lf 14161240211) (lf 8633850937998068514856) (lf 14161240211) (lf 14161240211)) (node (lf 12550824083) (lf 131956025983066) (lf 12550824083) (lf 12550824083)) (node (lf 136904298930391) (lf 1130500274633703462) (lf 136904298930391) (lf 136904298930391)) (node (lf 3195149) (lf 8191210146121038413866) (lf 3195149) (lf 3195149))) (node (node (lf 119859250954395) (lf 136350985551916) (lf 119859250954395) (lf 119859250954395)) (node (lf 11732412989545260630046) (lf 8855473099850629562452) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 6913040483) (lf 1130534361910591562) (lf 6913040483) (lf 6913040483)) (lf 3293511)) (node (node (lf 55528894308389) (lf 8265123228703135580212) (lf 55528894308389) (lf 55528894308389)) (node (lf 13758980291) (lf 138004682154094) (lf 13758980291) (lf 13758980291)) (node (lf 9224435015574619766954) (lf 8191048000041778364428) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 3359103))) (node (node (node (lf 106507) (lf 7527082315773431414812) (lf 106507) (lf 106507)) (node (lf 97318390292621) (lf 954865382295502906) (lf 97318390292621) (lf 97318390292621)) (node (lf 12544308436063486623812) (lf 1103500666028621846) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 16712130791) (lf 7010528444612839030810) (lf 16712130791) (lf 16712130791))) (node (node (lf 12147925125) (lf 116559507521576) (lf 12147925125) (lf 12147925125)) (node (lf 4228309015) (lf 136355548954736) (lf 4228309015) (lf 4228309015)) (node (lf 122610245066907) (lf 1103489672254357546) (lf 122610245066907) (lf 122610245066907)) (node (lf 3293463) (lf 7969930293024530235454) (lf 3293463) (lf 3293463))) (node (node (lf 86322065875085) (lf 8634058105779951190060) (lf 86322065875085) (lf 86322065875085)) (node (lf 15235342531) (lf 1080981565830103126) (lf 15235342531) (lf 15235342531)) (node (lf 6912794663) (lf 6272523563778688778248) (lf 6912794663) (lf 6912794663)) (lf 3539285)) (node (node (lf 88858040197222780681601030) (lf 9150666023434607001652) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1495239061920104516) (lf 1103489669972656136) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 7449927727) (lf 7010528436916257636364) (lf 7449927727) (lf 7449927727)) (lf 1008900880973791243))) (node (node (node (lf 112161729912964) (lf 117658213859356) (lf 112161729912964) (lf 112161729912964)) (node (lf 7449485359) (lf 1116994970223149114) (lf 7449485359) (lf 7449485359)) (node (lf 52232641470535) (lf 1130534358689366042) (lf 52232641470535) (lf 52232641470535)) (node (lf 25502318652) (lf 7969930273233320935450) (lf 25502318652) (lf 25502318652))) (node (node (lf 14429905047) (lf 1080956277062664232) (lf 14429905047) (lf 14429905047)) (node (lf 171527438237736) (lf 1008918473428697164) (lf 171527438237736) (lf 171527438237736)) (node (lf 14832803997) (lf 1130522265537675312) (lf 14832803997) (lf 14832803997)) (node (lf 3293473) (lf 8781650092559614853200) (lf 3293473) (lf 3293473))) (node (node (lf 4228112407) (lf 7822239241346715402292) (lf 4228112407) (lf 4228112407)) (node (lf 1630279) (lf 8855473103149164445786) (lf 1630279) (lf 1630279)) (node (lf 6913040425) (lf 7305793433487435923464) (lf 6913040425) (lf 6913040425)) (lf 3490145)) (node (node (lf 3288670247) (lf 136351656640566) (lf 3288670247) (lf 3288670247)) (node (lf 121509793800333) (lf 1130493675819008012) (lf 121509793800333) (lf 121509793800333)) (node (lf 132507124990160) (lf 7453367388276404027404) (lf 132507124990160) (lf 132507124990160)) (lf 1008908577555300359))))) (node (node (node (node (node (lf 155659) (lf 14362001419) (lf 155659) (lf 155659)) (node (lf 3288670245) (lf 8633995060882726027318) (lf 3288670245) (lf 3288670245)) (node (lf 8707854109071898132620) (lf 1103489670241091596) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 974965) (lf 7674755338759085572108) (lf 974965) (lf 974965))) (node (node (lf 385035) (lf 131951865233436) (lf 385035) (lf 385035)) (node (lf 7449468967) (lf 9150639005135377612858) (lf 7449468967) (lf 7449468967)) (node (lf 119311441748167) (lf 1130500274231050272) (lf 119311441748167) (lf 119311441748167)) (node (lf 1941725) (lf 7453250305681208459296) (lf 1941725) (lf 1941725))) (node (node (lf 14563860629) (lf 9150666016837537234984) (lf 14563860629) (lf 14563860629)) (node (lf 34638576115755) (lf 1053954470105088076) (lf 34638576115755) (lf 34638576115755)) (node (lf 6510338139) (lf 1130512370872401982) (lf 6510338139) (lf 6510338139)) (lf 3260711)) (node (node (lf 53328528777233) (lf 102266661453876) (lf 53328528777233) (lf 53328528777233)) (node (lf 127008023044291) (lf 1035951066443448416) (lf 127008023044291) (lf 127008023044291)) (node (lf 843817) (lf 7969930263337716285448) (lf 843817) (lf 843817)) (lf 3506533))) (node (node (node (lf 1409359877) (lf 1008922871206674443) (lf 1409359877) (lf 1409359877)) (node (lf 58827831877675) (lf 8634085132875273601078) (lf 58827831877675) (lf 58827831877675)) (node (lf 7583965261) (lf 1130496974890811412) (lf 7583965261) (lf 7583965261)) (node (lf 2023651) (lf 8191120062033862934548) (lf 2023651) (lf 2023651))) (node (node (lf 3422740499) (lf 1035913683048103964) (lf 3422740499) (lf 3422740499)) (node (lf 3691421747) (lf 119861129461846) (lf 3691421747) (lf 3691421747)) (node (lf 66526426882133) (lf 1103489671851704356) (lf 66526426882133) (lf 66526426882133)) (node (lf 3293443) (lf 7969930278730879074340) (lf 3293443) (lf 3293443))) (node (node (lf 50031738740763) (lf 8633913990591875072044) (lf 50031738740763) (lf 50031738740763)) (node (lf 9224227823600260169882) (lf 8634058127770183745620) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 123710025179345) (lf 1103496271203270726) (lf 123710025179345) (lf 123710025179345)) (lf 3522869)) (node (node (lf 15235063971) (lf 8486421107193269551156) (lf 15235063971) (lf 15235063971)) (node (lf 565257) (lf 9150666053121420951658) (lf 565257) (lf 565257)) (node (lf 1630363545428901930) (lf 8781316788803793485836) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3252619))) (node (node (node (lf 13221798021) (lf 1117021358502264843) (lf 13221798021) (lf 13221798021)) (node (lf 26941055131661) (lf 123157785346106) (lf 26941055131661) (lf 26941055131661)) (node (lf 14295916739) (lf 1103472078725873686) (lf 14295916739) (lf 14295916739)) (node (lf 2007253) (lf 8191210135125922136086) (lf 2007253) (lf 2007253))) (node (node (lf 10182836931262867980292) (lf 6863008542915004121128) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 4094074901) (lf 131956428636256) (lf 4094074901) (lf 4094074901)) (node (lf 16711950553) (lf 1130512369261789222) (lf 16711950553) (lf 16711950553)) (node (lf 3211535) (lf 7969930285327948841008) (lf 3211535) (lf 3211535))) (node (node (lf 18143888236557) (lf 9150503889449974857772) (lf 18143888236557) (lf 18143888236557)) (node (lf 12819316918) (lf 981902373222563926) (lf 12819316918) (lf 12819316918)) (node (lf 15504007331) (lf 1071971068376105040) (lf 15504007331) (lf 15504007331)) (lf 3342667)) (node (node (lf 99517145063587) (lf 8486511179185817124916) (lf 99517145063587) (lf 99517145063587)) (node (lf 129207314784459) (lf 1130488177992351752) (lf 129207314784459) (lf 129207314784459)) (node (lf 16175177933) (lf 7305631306099873546252) (lf 16175177933) (lf 16175177933)) (lf 3506559))) (node (node (node (lf 42333143965709) (lf 8855247889082935050268) (lf 42333143965709) (lf 42333143965709)) (node (lf 97318390243469) (lf 9150548933142830039098) (lf 97318390243469) (lf 97318390243469)) (node (lf 117112149942421) (lf 1130493676758532122) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577650871) (lf 8191120065332397817882) (lf 16577650871) (lf 16577650871))) (node (node (lf 117110136348821) (lf 126455112319016) (lf 117110136348821) (lf 117110136348821)) (node (lf 105015642742935) (lf 8855392030659290234956) (lf 105015642742935) (lf 105015642742935)) (node (lf 9224371956933029609626) (lf 1103500667370799146) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3293467) (lf 7969885260326791331908) (lf 3293467) (lf 3293467))) (node (node (lf 990879889489084564) (lf 1035922479141126188) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 5704884293) (lf 9150666042126304673878) (lf 5704884293) (lf 5704884293)) (node (lf 131407143297191) (lf 5903651732698609958920) (lf 131407143297191) (lf 131407143297191)) (lf 3359067)) (node (node (lf 127004935774371) (lf 8633913996089433210934) (lf 127004935774371) (lf 127004935774371)) (node (lf 121510062301387) (lf 1103496267042521096) (lf 121510062301387) (lf 121510062301387)) (node (lf 16040943847) (lf 7969759128750899150860) (lf 16040943847) (lf 16040943847)) (lf 12080021515)))) (node (node (node (node (lf 548883) (lf 819211) (lf 548883) (lf 548883)) (node (lf 3288670217) (lf 954863183272247350) (lf 3288670217) (lf 3288670217)) (node (lf 1712327) (lf 1103496267310956556) (lf 1712327) (lf 1712327)) (node (lf 974931) (lf 7969930265536739541004) (lf 974931) (lf 974931))) (node (node (lf 3288473613) (lf 8633995046589074866204) (lf 3288473613) (lf 3288473613)) (node (lf 11215841098488869093392) (lf 119860458373196) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 119311441649815) (lf 1130514567882424352) (lf 119311441649815) (lf 119311441649815)) (node (lf 7986733119) (lf 7674611236765148987428) (lf 7986733119) (lf 7986733119))) (node (node (lf 10805747849) (lf 7822230229749414133804) (lf 10805747849) (lf 10805747849)) (node (lf 11584834534455804051498) (lf 9150621000632472748108) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 123710025195735) (lf 1130522266477199422) (lf 123710025195735) (lf 123710025195735)) (lf 3309867)) (node (node (lf 1297089471455674384) (lf 116560312827956) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 581701) (lf 8855473106447699329120) (lf 581701) (lf 581701)) (node (lf 991333) (lf 5903624713299868942348) (lf 991333) (lf 991333)) (lf 3441003))) (node (node (node (lf 2483134469) (lf 1053959967663112203) (lf 2483134469) (lf 2483134469)) (node (lf 90068884532267569981440010) (lf 1053942375477182518) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 15101206733) (lf 1103489670777962516) (lf 15101206733) (lf 15101206733)) (node (lf 2056403) (lf 7674728321559367811092) (lf 2056403) (lf 2056403))) (node (node (lf 10403094675) (lf 8634112140179386712092) (lf 10403094675) (lf 10403094675)) (node (lf 12550840499) (lf 128657222615126) (lf 12550840499) (lf 12550840499)) (node (lf 6510288981) (lf 1103496268921569316) (lf 6510288981) (lf 6510288981)) (node (lf 3383707) (lf 7305766428382346068006) (lf 3383707) (lf 3383707))) (node (node (lf 85232590957989897410068490) (lf 117659287601196) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 4094074925) (lf 8855446078252865290324) (lf 4094074925) (lf 4094074925)) (node (lf 123709622460577) (lf 1103512763877933126) (lf 123709622460577) (lf 123709622460577)) (lf 3506491)) (node (node (lf 12013887651) (lf 954862083760619572) (lf 12013887651) (lf 12013887651)) (node (lf 1663051) (lf 137999447662624) (lf 1663051) (lf 1663051)) (node (lf 130307900137643) (lf 6125012663782550487052) (lf 130307900137643) (lf 130307900137643)) (lf 3375485))) (node (node (node (lf 319495) (lf 8264898035527627112476) (lf 319495) (lf 319495)) (node (lf 26941055082509) (lf 131953878499386) (lf 26941055082509) (lf 26941055082509)) (node (lf 14430134419) (lf 1130496975025029142) (lf 14430134419) (lf 14430134419)) (node (lf 8121147479) (lf 7010483408616565243930) (lf 8121147479) (lf 8121147479))) (node (node (lf 14295408787) (lf 8264961092519480180776) (lf 14295408787) (lf 14295408787)) (node (lf 99517816152213) (lf 16107044964) (lf 99517816152213) (lf 99517816152213)) (node (lf 52232909840411) (lf 1130522264866586662) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326223) (lf 8191237178713918963774) (lf 3326223) (lf 3326223))) (node (node (lf 10478020867438799962132) (lf 8855392013067104190508) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 6644392003) (lf 9150566962934502342742) (lf 6644392003) (lf 6644392003)) (node (lf 6778806341) (lf 1130525566756962392) (lf 6778806341) (lf 6778806341)) (lf 3490125)) (node (node (lf 99517145063557) (lf 1035926877187637300) (lf 99517145063557) (lf 99517145063557)) (node (lf 129207314768067) (lf 1130494775062216712) (lf 129207314768067) (lf 129207314768067)) (node (lf 1957999) (lf 7231862344203410636812) (lf 1957999) (lf 1957999)) (lf 11274616843))) (node (node (node (lf 81000834017446539126980612) (lf 9150404801462079504412) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1062946280693907620) (lf 8634058113476532584506) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 9002984002601856041108) (lf 1130507970409906202) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 991321) (lf 7674701303260138422298) (lf 991321) (lf 991321))) (node (node (lf 47832446984211) (lf 9150503887250951602216) (lf 47832446984211) (lf 47832446984211)) (node (lf 1107986125593821334) (lf 963882477154910284) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 14832853205) (lf 1130507971886301232) (lf 14832853205) (lf 14832853205)) (node (lf 3473693) (lf 8191327254005001420868) (lf 3473693) (lf 3473693))) (node (node (lf 2214846491) (lf 8634112148975479734316) (lf 2214846491) (lf 2214846491)) (node (lf 117111747289283) (lf 8855446081551400173658) (lf 117111747289283) (lf 117111747289283)) (node (lf 1071983720075411622) (lf 7305658325498614562824) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3490139)) (node (node (lf 126455112851618) (lf 117659958689846) (lf 126455112851618) (lf 126455112851618)) (node (lf 112713566560397) (lf 1103512759717183496) (lf 112713566560397) (lf 112713566560397)) (node (lf 7584210993) (lf 7969786150348663422988) (lf 7584210993) (lf 7584210993)) (lf 1080962874132037643)))) (node (node (node (node (lf 1335429) (lf 16107044875) (lf 1335429) (lf 1335429)) (node (lf 97318121824393) (lf 8043744286519220420662) (lf 97318121824393) (lf 97318121824393)) (node (lf 1827019) (lf 1130525561656688652) (lf 1827019) (lf 1827019)) (node (lf 679987) (lf 7231817312605183361044) (lf 679987) (lf 679987))) (node (node (lf 5435957257) (lf 9150539909450900865052) (lf 5435957257) (lf 5435957257)) (node (lf 11216124826914660876304) (lf 136353133035596) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 8191327264458147414166) (lf 1130534359092019232) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 210014640521278) (lf 7231979450987862016036) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 87970997764232) (lf 9150395803058917769260) (lf 87970997764232) (lf 87970997764232)) (node (lf 105015911276715) (lf 8265105231896812109908) (lf 105015911276715) (lf 105015911276715)) (node (lf 123160269373654) (lf 1103490773510832196) (lf 123160269373654) (lf 123160269373654)) (lf 3522861)) (node (node (lf 2617548835) (lf 12080414772) (lf 2617548835) (lf 2617548835)) (node (lf 5436399625) (lf 1053968763756265572) (lf 5436399625) (lf 5436399625)) (node (lf 8121098281) (lf 6493920523659648335884) (lf 8121098281) (lf 8121098281)) (lf 3285391))) (node (node (node (lf 10000343173) (lf 1053962166686400523) (lf 10000343173) (lf 10000343173)) (node (lf 129205167022243) (lf 8855473083357955145782) (lf 129205167022243) (lf 129205167022243)) (node (lf 131956429430988) (lf 1103496267847827476) (lf 131956429430988) (lf 131956429430988)) (node (lf 1728691) (lf 7969930269934786052116) (lf 1728691) (lf 1728691))) (node (node (lf 12013723795) (lf 7895981175048344272936) (lf 12013723795) (lf 12013723795)) (node (lf 12282388643) (lf 14630551642) (lf 12282388643) (lf 12282388643)) (node (lf 123709622509781) (lf 1130525563267301412) (lf 123709622509781) (lf 123709622509781)) (node (lf 3260681) (lf 7231979454286396899370) (lf 3260681) (lf 3260681))) (node (node (lf 120409073868947) (lf 126455380754476) (lf 120409073868947) (lf 120409073868947)) (node (lf 4228341815) (lf 1080980466318475348) (lf 4228341815) (lf 4228341815)) (node (lf 1013431976446263456) (lf 1103500669518282826) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3547567)) (node (node (lf 55528894275619) (lf 963869283015376948) (lf 55528894275619) (lf 55528894275619)) (node (lf 12175256454401242972170) (lf 138001997799494) (lf 12175256454401242972170) (lf 12175256454401242972170)) (node (lf 9224444023324234498250) (lf 7305604284502109274124) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 3473789))) (node (node (node (lf 9740061023700435124228) (lf 8633850931400998748188) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 11068316684945203691532) (lf 8486421110491804434490) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1744981) (lf 1130512368188047382) (lf 1744981) (lf 1744981)) (node (lf 974903) (lf 6272631660065350516762) (lf 974903) (lf 974903))) (node (node (lf 10537312389) (lf 8043618178033072422952) (lf 10537312389) (lf 10537312389)) (node (lf 134152566636692) (lf 136354877866086) (lf 134152566636692) (lf 134152566636692)) (node (lf 1558297154224209946) (lf 1130500274902138922) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3162391) (lf 8191246185913173721150) (lf 3162391) (lf 3162391))) (node (node (lf 88521223397525) (lf 8634040091381441675308) (lf 88521223397525) (lf 88521223397525)) (node (lf 15235326147) (lf 9150593984532266614870) (lf 15235326147) (lf 15235326147)) (node (lf 1892455) (lf 5460866824533992112136) (lf 1892455) (lf 1892455)) (lf 3424597)) (node (node (lf 810740302977712260) (lf 8634112153373526245428) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 44535388921869) (lf 1130500272620437512) (lf 44535388921869) (lf 44535388921869)) (node (lf 7584210991) (lf 7453232280287582666764) (lf 7584210991) (lf 7584210991)) (lf 918828887084204043))) (node (node (node (lf 112711552966797) (lf 8633913981795782049820) (lf 112711552966797) (lf 112711552966797)) (node (lf 3288719403) (lf 9150593969139103825978) (lf 3288719403) (lf 3288719403)) (node (lf 52232775721031) (lf 1130517866014703642) (lf 52232775721031) (lf 52232775721031)) (node (lf 2056427) (lf 7969876230037792391194) (lf 2056427) (lf 2056427))) (node (node (lf 10256777044239291965446) (lf 9150548923247225389096) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 8120623157) (lf 8634058123372137234508) (lf 8120623157) (lf 8120623157)) (node (lf 15101305037) (lf 1103496269726875696) (lf 15101305037) (lf 15101305037)) (node (lf 3211553) (lf 8191291228506517274698) (lf 3211553) (lf 3211553))) (node (node (lf 2080595991) (lf 9150666019036560490540) (lf 2080595991) (lf 2080595991)) (node (lf 112163408068740) (lf 1080983764853358682) (lf 112163408068740) (lf 112163408068740)) (node (lf 7584145509) (lf 7305766411889671651336) (lf 7584145509) (lf 7584145509)) (lf 3375457)) (node (node (lf 26940786663461) (lf 126456051843126) (lf 26940786663461) (lf 26940786663461)) (node (lf 130306155323589) (lf 1130488178260787212) (lf 130306155323589) (lf 130306155323589)) (node (lf 132507192107185) (lf 7674701295563557027852) (lf 132507192107185) (lf 132507192107185)) (lf 12482723851)))) (node (node (node (node (lf 1597603) (lf 1008918473160097803) (lf 1597603) (lf 1597603)) (node (lf 92919873962120) (lf 8486484158687564480566) (lf 92919873962120) (lf 92919873962120)) (node (lf 1958111) (lf 1130488178797658132) (lf 1958111) (lf 1958111)) (node (lf 2007267) (lf 7231844334202947633172) (lf 2007267) (lf 2007267))) (node (node (lf 1204243) (lf 8634058096983858167836) (lf 1204243) (lf 1204243)) (node (lf 16107577516) (lf 14227898452) (lf 16107577516) (lf 16107577516)) (node (lf 9076798001593970114710) (lf 1103478676735262756) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3195139) (lf 7674728330355460833316) (lf 3195139) (lf 3195139))) (node (node (lf 118757994430600) (lf 9150404810258172526636) (lf 118757994430600) (lf 118757994430600)) (node (lf 1126004372998078634) (lf 9150548947436481200212) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 53332287299617) (lf 1103512763743715396) (lf 53332287299617) (lf 53332287299617)) (lf 3309873)) (node (node (lf 6644129827) (lf 136351522422836) (lf 6644129827) (lf 6644129827)) (node (lf 663621) (lf 1117021358502264932) (lf 663621) (lf 663621)) (node (lf 61030076604459) (lf 7453151215494289850380) (lf 61030076604459) (lf 61030076604459)) (lf 3359091))) (node (node (node (lf 11074117765) (lf 128649974808587) (lf 11074117765) (lf 11074117765)) (node (lf 1053944578930204834) (lf 9150666024534118629430) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 5704933395) (lf 1103512760522489876) (lf 5704933395) (lf 5704933395)) (node (lf 958565) (lf 7010483406417541988374) (lf 958565) (lf 958565))) (node (node (lf 7748434236364146507923) (lf 9150359772062875484200) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 6863008549520194945170) (lf 136354072559706) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 15101272279) (lf 1103486373450989606) (lf 15101272279) (lf 15101272279)) (node (lf 3244301) (lf 8781505956480817807402) (lf 3244301) (lf 3244301))) (node (node (lf 981886983818403986) (lf 8043699245025388494892) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 12819316918) (lf 9150621005030519259220) (lf 12819316918) (lf 12819316918)) (node (lf 7181475939) (lf 1103500669920936016) (lf 7181475939) (lf 7181475939)) (lf 3342663)) (node (node (lf 55528894341157) (lf 981883681524891700) (lf 55528894341157) (lf 55528894341157)) (node (lf 14698520779) (lf 1103458883646619656) (lf 14698520779) (lf 14698520779)) (node (lf 9224444022773874507946) (lf 8781343810401557757964) (lf 9224444022773874507946) (lf 9224444022773874507946)) (lf 3383707))) (node (node (node (lf 221195) (lf 7822230220953321111580) (lf 221195) (lf 221195)) (node (lf 130304007577771) (lf 8855392020763685584954) (lf 130304007577771) (lf 130304007577771)) (node (lf 12544308436063486623764) (lf 1130522263792844822) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 16712130775) (lf 7231889373497756303386) (lf 16712130775) (lf 16712130775))) (node (node (lf 14295408773) (lf 117659019165736) (lf 14295408773) (lf 14295408773)) (node (lf 3691307031) (lf 7896161338824648720460) (lf 3691307031) (lf 3691307031)) (node (lf 122610245001371) (lf 1103490771766001706) (lf 122610245001371) (lf 122610245001371)) (node (lf 3162395) (lf 8191291221909447508030) (lf 3162395) (lf 3162395))) (node (node (lf 121506572230805) (lf 9150566939844758159404) (lf 121506572230805) (lf 121506572230805)) (node (lf 14161633475) (lf 1117010363385938006) (lf 14161633475) (lf 14161633475)) (node (lf 61029808136231) (lf 5682263782215928414216) (lf 61029808136231) (lf 61029808136231)) (lf 3359063)) (node (node (lf 88859811084653856798556166) (lf 102266795671606) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1495239061920104460) (lf 1103490769484300296) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 13503521126143666995246) (lf 7231889365801174908940) (lf 13503521126143666995246) (lf 13503521126143666995246)) (lf 94564711235595))) (node (node (node (lf 112161730035853) (lf 119857237147676) (lf 112161730035853) (lf 112161730035853)) (node (lf 3154468903) (lf 8634112156672061128762) (lf 3154468903) (lf 3154468903)) (node (lf 65427317907527) (lf 1103472079396962336) (lf 65427317907527) (lf 65427317907527)) (node (lf 2056429) (lf 8191291202118238208026) (lf 2056429) (lf 2056429))) (node (node (lf 118209782145171) (lf 1116985074618499112) (lf 118209782145171) (lf 118209782145171)) (node (lf 1531963) (lf 8486511192379956658252) (lf 1531963) (lf 1531963)) (node (lf 14832738461) (lf 1130525564072607792) (lf 14832738461) (lf 14832738461)) (lf 3178789)) (node (node (lf 6375596055) (lf 8043600170231632674868) (lf 6375596055) (lf 6375596055)) (node (lf 6912925767) (lf 9150621008329054142554) (lf 6912925767) (lf 6912925767)) (node (lf 8121098343) (lf 7674728314962298044424) (lf 8121098343) (lf 8121098343)) (lf 3514795)) (node (node (lf 26940786663433) (lf 7896125297933001785398) (lf 26940786663433) (lf 26940786663433)) (node (lf 130305886822541) (lf 1130494775330652172) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507124990128) (lf 7969876222341210996748) (lf 132507124990128) (lf 132507124990128)) (lf 102261292744715))))))
set_option maxRecDepth 524288 in
private def p31289 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x187431286770ce22b348298ad2a0c731bc828c6770cf6414452650618cee19ec5268f8718de18c431282eb20a1417e02786770cf63e7c0ee8ff918d541563699054a0bb07a41755051866e414282ac67720aa0a6449c50558c4a187433b8ad90ce22b6c2c48acca09b15b420e85708da71b4c33b867b14991b4e33d83430da5411e32a85090d2d1b4e82a86d3209a31ba369d05520ba1b4c16c8f891f420b7c62a46d39f420b647c48c55009a090c30e86250cee19ec660905f194a08540d0821317b608fc3388cef208a336c04a824700ae301435990430f5a30b436980a1208e0bdc56d505f9f1a18c430e81b505a20b647c48677015e30b4164899aa0bb0b6482a867b068e31ba82dc195047d41661699057815e050282ac335066e187431886250cee27e41758acd03d22b4c33890538af22b6a828c67713f1413e16d8c68a09b3e8431886250cee0bb44fc504b9f420bb2824c24b048e329410c8ceea08f19e433d9043185a031c0a1813ca08719e433d9042a08b19e433d8025004e30146169043815e057409f504185560cdc188472b8e621cdc3b884d48d5f1abc395503f98d6167c63a503d83fa332281dc1fd18d13c9e7938bc6a07307f46685037815e3e325f9d03720722fcc0a28bf6a07305340a38c1ea06f308c632814b17f140d6647817118b140a6642816f02e231ac7d08c4ea03740a480d8c00a067338c20a8ce0a063066c2af81e2a05f1e9c382502d81e2313a815c095011e2f02814c24f048e3272813c6f90d6b1e9c35a4fc7809e07fc7e340f9809a02247ec80f8a04b027404450238ba60a52810c7bf0e55407e16f8a34a03b026404a8bc8a03709145fe4a3b8cee28ec2ea8a34a03333242af8d2285233e541484f1d8c3219f478e879ea02f1a5c3dec67d1e3a1ef280acd29083635123dac7b50cf9404e7dd8862a02304245f2471f8e3e1c12807c04f1fed40362078d34a017104463d50098d8a1eac35d500787f24016020807c914f023c127829090c700d403c485590aa218c0df88a6a00719ec33b85d314fd3eee34081091f7540063408035006e05aa674cce5072604346744fff8f4e1cea7fec66f19d13fee0278051198d3fe60ca82409fef066c0ef4ff58cf618c431282ef06813fce1a5848107013fc67c68fef803609027f6cfc9190d3fae67a841519e53fa620a8d2c9fcf015c00180f0852702741494fe58072016a7f1c04d1f7d3f8635e871b8f5a1c6a7efc7a70db13f7633b8ad90bb22b527edc0991f2d3f6636c871f8f4e1b22149c0890be21b3414986a98d521c7a45dc05f00c231aa394c16311750bf602682c905fa03c43948fd78f561b5a372c7970dc93f5633d86771fa13f4e1378fd18352090279fcf3f051d3f3e0fa81ed05b203c27e6c10518813f2e0bb80f09f9305647da4fc7804e015a7e2c03f1f87085402d47038f561c0a7e0c275034609027dfc0f10d471b643518fbd8d9202227cdc0990deb06240448f9b0de93eee08281669f73085c7dbc03500b53ed633d867902793ece0ee86db0f2e1c1a7d8c0f100ae3ebe36b87ab0d611bde37b87ad0da53eb604d8d4a9f5701340784fa9883634c27d3c6a90e113e963e0878d8f661e327d1c70901121aa43664fa18cf619e47ce41db8cf619dc11e41d383a6005c0ed4f9f833607727cec0b502813e6e3d586c49f3302747cbc28f1f2b1c6434ec69d0d8a02227c9c143028a051c6208c19117700f403c48b99a62105469e48b78cf218bc31288b90a16141c45b88bb097e12623cdc1a103d91ab6356879a9f23141c2904f8f8076016a7c6c67b0cf205027c5c62d0c4a15b27c4c67b068d3e1e33d83429f0b17fc20986049f07191c25c8672835b06ac0d686389f0313147ab4f7f8c8e1a227bec0fd05dd3dee32686969ef303647b1c6491ec53dde3308f758c8a19c2357c6af0f5f1ebc33e4f6d9eda14827b9c65906fe120a7b1c2ad05a51ec633e85251ec61ec27b8c6611ead3dbe2918f6d8ef21aae35587b10cf93dae291864108761dec3ab845e9ed3195c34b4f6781b23d9632282af05a53d8e3d987789ec3036c0b34f5f8c8e110c25d84fd01b611b27aec4230bf93d6e32382af01c20b4a7acc65f09823d5e32286728f471e8c30c47578f521d5a7aac6450cba19c27a9c7530ecf1efc3b34f5189061d4c3afc7bf0ebd3d3e33d832106460aec11d47238f521c8a7a6c641094a10ec22e4f4b9bfe093c7624f49864a3d1e0d1823a9e8b19241684f439e863d142bb8589161d3d16589857916193d0e5858b090afe2c127a0cf411b0e0e546c24f4187520e646c14f3f8e061eac38c43258cf60c9279ec7970db53cee15782d09e7319f43c187a90f6906960d281a70c71125e20a84969e6f197c28b4f35883e17f2799c4f7080d3cc628385249e5f13dc2054f2d8b961a2233ac6450ce93cae10c805a9e5303340e48020893b127431484969e4f2f942678bec9e4b13fc3444f2387663c862698f1f8cfa1d9c78ec7bf0f5d3c6e0d482389e33094c78bc67d0e261e743db4f1589ee1a22789c6370c5207a41774f1187661362787c5671e0d3c363df87bc965f18a431084c70ce52c7658e8b2f094e2d5258ec4ab09622c72785c33312753c26223844900413c1e0d481f29e0b1414781c44109a5286625684b514313c0655984a915913bfe213842b1605) (ReplayFast.packedGroup 6 0x1b1c3d686e10e1a1d041ce8fa9033a32aa116c17900be44120cfc41b083e34c20cec30b050205e402f84d12176167c1dc822f045a0f4c0068199033e0674121868d0252050c19980691e3a2eac5d883b1807e0202102c411083e352a091d0cb082e432c0918fd5221a3f5488541239f520a240bc90cb221e048c10283b09957106c69143b1a19605e402f83b117fb106c66343b18512012c04486770cf608f4121841b0d8a1eac38c828919e607fc1474205851205e402f804b01120ec465e80298d8a1eac358804b0cee19ec12081a3193600a410280568763012c33b867b0abe0e5c208824119f20654877412380be012c04490cb0cee19ec8139095047a090412181950246106c69186c70f5a1a7c36287ab0d76017c0258cab181600a41d8412380be012c04486c70f5a1a7c36287ab0d762ff401481f919922ffc1a5812283f3012c2af81f91f452ff636387ad0d3e1b143d586bb00be012c6568bfd06960094091c12300d5443e885910d88363382885c397082233927d4d0cb083e3ea41cb84111a95442636287ab0d6233b47ea8cd52146428235cc1ff05c61ae2883c27b050a32f2882c0a505c603e2872c5d91509432e87290cb21d710546968397081a3512865d0eb21ca355431686250cee19ec69d90cb012a022c04b8cff182e35147c38d13212a33ac2cf830b081e34b42b5855914fd440e6688d550c5a189433b867b1a5a43fe2ba90e78abe29fa865d0e51a76432c7c38d12a19743ac8728d5500be012c0bc828901121b1c3d686e10e1a439c7ea8ceb0b3e0c2c865822f001a04a2873d0eb21ca355402f817900960a2404486c70f5a1c3466890e719d6167c185819b045d439e8728cd121d6355402f817900960a2404490e719fe07fc87b85f121fe3512880c59d1e3943fe67f81ff009619dc33d8241032a103c7d1855f1a5943de14490aca1cf1b1c3d6869f0d8a1eac35d90e500be012c33b867b212a08f41208c170486065401283b1a1f201ac1d881238246004a872d0eb21ee439c7c390d7072e439287ed08b18b543ee7c38d06a1cf1a4420a8d31072e439a68acf871a293fa67f48d30a1f3009403750f7a1d6133c69e8f870d22342287ac2db199143ae20990eb1a8a10741cb8d2ca1e702540458c02a1e30e5c68650ef83fe3e8a858c247216143b62098d44a1d7133c8758419083a348a875c413099e10641cb8d34a1d335542408c62a1cf10346a550dfa1be34f2872cd131a1a133c85a50e399d63394267840d19c5438664b8d151f260c2c121812f001a08aa367c6cf0111437e3488d3aa1970c2c2cf84cf09a208b41178bbb0d1a0ccc86550dd98c2133c62c50db9aaa133c45c50d99a621a4469646a18f4e1a8286acfe721a9435e6838d13082a133c68450d599b60a0c68a50d3890203ca868c1111a81433e85f8ceca19b32140a28c26a197067c0ce8f1ca19341dc863d03f18f943166068c19099e430e2cf83baa1831a4469e50bf8d2233aa7f3c2811fcd42f61998f1ca1770a04185800f002204bc1da822ea1731a4467f50b7890203e285ac40d1a1142ce1ce8d06a1630c2c49050afa13e09ec66d50ad81121b143d58719052942ae855828705123302855ccd5050a34527f4c3911a4111fe7f48d3a88fb11fc23e8f1ca1531a4466d468b872e341a1a6c305061a1a2c1a650a78b3e29ba7d1cfa303bd0d361a6834f1e391e863d987a10c311b0e03586c30e11429633c867b13e20cdc52250a3809607e40148056867b0c2c19e50a199da409c65c50338d021894317806100c632146719033082a1034240849f0a6a339428e882ca13f0a0413b8cee9fcf0a246764fb185ba342238fc2dd19b51ae602586b90eea1c240ee800d000a3ec235cc04b0d721b747f341e18e3e078284ec69119d9426e19b87f6a13333bc1718c508e1f1dd43875097a12e31f2813c1a3204d425e1858cec8e7f1cd439f50958cee19ec12e823ca013402404450938f5a1b1c0445091814602846348fa11899423e66b830b19dd409e33b867b04b608fa0c4d02703114236316862520991ad635a86bea11702940785089861608aa843c4410a0a1352842c061045542062f2862d0c4a19fc84050839f1a02bc0b650818ad641fe20785fca0fb19fc33b867b20f7090413949b98f821cb63d9872c91d326e460f88e903ea41ec01b805aa0f741dc5e350798c6218941755077842223a283ac70f0d871dd436149b98182416447486810cee26e417d907520ee059c56d8885098a030c55150778c6218940858f8705d941d630e86250cee19cc56d49b9818218c430e82d30cee23a44dc859b13b526e633c86771382187431286730982131c4dc85170a1631ea353c7750d4d41ce63b839718e541c600a803502da04fa82cd0510cee27e430e86790c6219ec7c48c6f20b223a430e86790c4a19dc17c82f51382276c33984c1098e26e44e484410a16411c837c4d520db1f043b4c7b30ed123a633b86d311d141ae3668088a0cf31bc7d08c54a0c71d943bf87c68eab1ecc3aa5053897e14ca369c6d320aa3e1c8298fa120c631548338c8902e2013467786790cf6050400d906919b609dc0308fdaa0d319dc33d8240a0cf19e433b867b02823f2400d82410cfe19dc1388938a0cb090466d50639f424144318862505d941862f88a84a0a73e1c830906303d2)) (q (ReplayFast.packedGroup 6 0x48e7f7814080ab05f40c08c611f4231ea014cf8711ae048c01480950116025c02a820b0cf218b43128677081a29ac68a8d09081e444c2cf856b0ab22dea535c8d70616048c01480950116025c02a820b0cf619e4207861d0c5a18942b5867114d629b42bc8a729313330468a86790c5a189433b85751a0e157c5bd48d78052025404b8055170200a4045910b0052022c04b8fa9024600a404a808b012e0154105840f073a4362105c6790cee19ec67c8d0d1a9632ac185869114de35142cf84171a6901562098029012e022c04a80930246187433c86310c4a19ec67c8d0d192232ac185820b00aa235c1098cb105a219c44c48a73059219bc8688c3880ab0154014420b9a1a19e431886250cf6333417582db13c502a683c90a480533e1c1d5812300523f54877820b177a0eac542805f0096446405480291faa42bc04486c70f5a1d040918a711a1a34541db90b494e3082c5de83ab150a017c0259119015200a47ea90af01121b1c3d687410e1a1b84091830b025e04b4007800d0146050c1158243048e0914538805f0822103469090c50d2201e46208043197129c633d86790cee29bc33f860114e2352a105cbbd07562a1402f804b223202a40148fd5215e022436287ab0e32048c67690af0cf219dc105902315752ef61d58a8500be012c88c80a900523f5485780890d8e1eb438686e1177a2ff42098d0c97fb0eac091805f061604bc096800d0146050c1158243048e09142098c39182232c40218078977b3f542098ce4805300a45de8123075608948774bbd80520eac889802921d62ef466a8bfd21f92ef61d58a8521d642ac5de802921d6048c676910f22292ef688c86770cf642e2014c3ab150a017c02590eb2156022436487a70e0a1b1c3d6870d0dc244641be8029177a0c2c6608d1503fe157c7fb4bbd8c4a18b42ba812300be19e433b867b14de04bc0968a6d001a028c0a185d9045631047f48243048e011403c8c1896fb08fc121829080530eac8758a8500be012c855808922322df40148cba96fb048c05483ab21d62df4542805f009642ac04486c70f5a1d0488c86770cf610445de90b9a17208f25decced215234825bec6250c5a0df42ba86790cfe19dc66686011a96157c5de8b7ca1d70eac1ce90ea950b05e4542511b8aba3fda85cc243217144667c380a922320eac5c0ccf908222e0288cc0a90756104c67c511786160b8c4f1505b8486416a87ec69119a142e602f804b03fe3e5a5dec5d316f52ede2f88282970333bc85c8d0094e3174c53842838cf219dc5c085d916f902a6054828302f23e1c542ca8522110a0e0548bbd1faa19ec1ce9117068e0b64173805f009643b4886828301121b243d386d921fa103c5db50fd809643f288bc39d01522ef47ea812321df43bc875910d2226445634890a6a22734342078d06a21b43ac6a5840f1a6143b6672840f19c143ae209841d1a51430e20f90eca17b0c241819100a14f19e433b867b1a5a33ac6aa84150616429c69d4d218246017c6aa8ceb21d60edc69d40a99f0e02a25dbd08b18ad0ede1a590c2869b19e433d8a690a12298a054c397015205e4884841b1a0d02a61cb8bbd1faa02a486a812300be012c33c86770cf6022436387ad0e822edc5da8cdb1a0e345420a841b1a12344c2cf83b7069a29ba5dbcbbd1faa02a486a805f009602241cb8423024619e433f86770cf6348434880ab061629bc2e985fd14e102ae8868cea81532ef47ea812300be012c33c86770cf6107c20c841d22120e5c6838bb719c234b4691830b050229bc04485a10d1e1b1c3d686e10e1a04b4097800d015602a485e822aa21305e40bd8d128453108c34081830a3a14d411450b399120a0464242298cf219dc33d8a6916da08a419c8cda977b3e1c5de41e183c202226a0d0fb1a252ef61d58bbd1a1a103c8594bbd87562ef409186790c5a1894208841b083e08148778ccd0aea157c55c4bbd875635048558bbd21b2103c7fccd450d22352a5dec62d0c4a0df42ba911302f2017c02580890d921e9c38281230cf219dc33d8bbd0abe29b418583370d2233ac7fc81e2977b05e402f804b01121b1c3d6870d0dc2048c33c86770cf635545de8d4b22121034860830b033629bc096812f045642ee2d0868f015602a485e4d4182f20eac091805f00961064209841d1a6a35146668d2906960a1404486c70d921eb43d386e10e7615747f9838118b60e6c23a90bb1a810ede86183b719b60f5c84a8c04a177042c8664d218d8e1eb438686e102f2017c45c910921763482889ccd10d223352690c6c70f5a1d0437081790246017c45c9109076e0c2c1e983d507ae04b46908c1902864446020807a97ff32ec84a8bfea217301484a8cdaa19b18c431290cd05d60402866c17900be19dc33d801b013e02b4120812f02560c2c866510581123f6407950fb88223432865c4bf0a712a162088a84a00717ac2ea8a588247432c20d9003024643ea801c397219610440918a859f0e3432540ca590baa2a1252cc67b20062a0252bc6810cfe01941eb84070cee19ec52c85d914ad048e8658123012e43fe1ce90ef8822106c6944bab9a6a352c2cf8baa9f531044655cc11212a33925d8cced212a30620cec6e10e1a1d040ce4bab86fa18b431286770cf643fc6664123a196105c091828102f2432c02f804b0112) (ReplayFast.packedGroup 6 0x1c1436387ad0e1a1b8420f86310c4a0bac10581f51f3e33046648cd10ba3133c852420b883a3fec20f829b048606041858cc11a0e07e60cd855d03c50606115800d033604bc66484cf19a100ae84685e880531b2c3cb87730d8e1eb43708cdb19c631ac6728ceb190a133c28e850d08ea4332011cf870052012c33c86770cf607e40118c6f20ce3e840a08a6b0036027c0158d09082a341c20c840d082e29c412090d51a2601840bf868b011100ae014802320ce31bc33c867b0282027c00d81f914d6411483b8063005633047ea8cdb17fa167c68a818102fe07fe20f8d128303012c0c0402b80c600a4011906718de19e433d8141015e30b47da814303f229ac8228cef1f8e1acc3d686bd005605fc0b88d13191243ec7e48c0507ae01b2015c1f9004633bc0148c6f0cf219ec0a080af185a29ac7e386b10f561b1413c806300960222011c1f90052008c0ff8fd517fa106410583af005622e420b847e805719e4025867b0ba200ac0a08a6b013e103420b868b0112018402e8c4f19d630047e490328d17012c36487a70db20e5c62d90d31a8917467d0802a83ff008c01481ff0417105c02a41ff83f2441c0118415075e00a40ff8feb18e6331c04a8fa10d7107fe0118419072e103420b8ff88057105c3454023805241dc10580231faa298c7d08fa90416008c7ea8a630cf219ec0a080af013e006c0fc8a6b1f423f9c025802b18b230d4671802700c20606044804b0d8a1b243d587a70d621b645de402b8416008c7ea8a630cf219ec0a080af013e006c0fc8a6b1f4200a483b8fcf1fce012c0318089005241dc7ea804b0d8a1b243d587a70d621b64015859f184e40b401382d900ae07d40f6402b8d8a1eac358804b1882009c1078056804730cc10581f9005242ac0118fa1005605f402a841b18ad00ae10590ab03f230cc0c08023805231f45318c6d18ea31cc63480630046106c02a402383fe02540149077009619dc33d80890d8a1b243d587a70d621c140118c4305c607840ee85d1032a2df2011c1ff012a00a401180ad1f8e307a011c0290096428c02b8c67004600ac0d1802106a231c2619c20b03f200a483b8c331faa298c7d08a6b1f523f9c6558a630cf219ec0a0809f1f4200a483b804b1fb2018c04486c90f4e1b646908fe90b3e43a40794fe98096434c6754d219a42318a7ecc04b19c6316469d8061090244127e7ccf519ae167c6804c33805230cc02a8cab872e43fa619c1f9041642ac61981818cf219ec0a0809f00363e8453586770cf609040c04c3386fa18943168575005219fc63e8c7518d2157c61980550822180419d8a589867157c031802918da07fc04a804b05b6078235cc6b918ad2e062668f1c94d7024c04a8fed21e5082e0fc8029009619e433b867b0826107c20e8a6b00aa082c7d081410036027c057824117fa0e746798d2318ae30cc031802701121b1436487ab0f4e1ac436c8fc700ae03c45c08cc697fb427c8578cd6841700a4209841d20e507e60149077041607e468a8bfd0b3e342420a8d07081a43c25fec1f914e10ce620d833894c700a486441f9805241dc1d581f91faa298c88690ed0b3e3f3c8068d2294c7082c7ea8a631f4219e433d8141003632ac316862506fa15aa531c02920ee31dc63e840d207d07e601483ab21fe015410590770cf219dc33d90ab03f244345318fa10282006c04f824121da167c5fe8fcf882a10346944bfd830229ac2078d2294c731dc2078c7283f3082c1d581f9081a3fe20fcc02900aa082c85590770cf219dc33d81f91f42050400d809f04820604049808b219e298c2cf8c8f1f9230320fcc02920ee19dc33d8c7d18d231d481f8063204e42541208c6717ee065404581f888ff1a4423f4181805241dc025818100c2022436487a70db23f3c2cf8cc917fa31627e7c04b18c62ff466a41818096060465d8c4f00c60b8c0448fd920593ea60be8c6318b234862cf8c4e97fb0b8c0784a63992e3f2460c48d799da157c65d468b805231f419cc69118f5082e209868b0416104c53580290cf2189433d862f0832107c20e805511ae0e5c63b90c31a6a3e840a0806318b6127c04f848114c60ce469048d78052107c02a841d082629ac02586790cf6235c639806105023e840a0808918ae027c36286c90f561e9c35886d901e22ff41718cc69a430cdc07c4cab8c62189417681f2950b0a1465d420b8826082c345cd0d083a1a2a105c413041629ae01480930116025c6488c111f9231da105c029083e015420e820b05020184209804b0cf219ec04486c50d921eac3d386b10db229ac5fe839718ee430c7d08141150a316a5fec029009619e433d8c731f42050462b801b013e02bc6198027177b3f3c02b4b8183ea0b640f64a85813e434a535c20b00c20a04014841f00aa012c04486c70f5a1a7c20e841908262a141cb8ccd14d634d2542c061005241dc02586790cf631cc6638d230282066c1da809f015e004c0138c3294e70b8c85b420b8826082c7ea8ce5083a0e5c46b4a71805219e433b867b18de048c66d420b94e200a420c841f083a082c46b818100aa0a145354a718116025c6554a6b80c600a402580890d921e9c39d839718ee430c2ae8fa11fe6316a46bc0290cf219dc33d8c7302463382105c0290cf219dc33d8c69024632ea0c0c0290cf219dc33d8c7519c6))) (q (q (ReplayFast.packedGroup 6 0x133c2688d551776156c51a89e50b3a0c2618483030d1a3c72445c6251ff619ec01486770482006c11e8243212a409c11286810c6219fc4ff8411080e22e41758101020a0434084851302d62fcc43582db17fe333c6668c830a3e222c1eb90f493ff02ac33d80290cee090434789e780462fc42e8c69117d902ae33d80290cee090484a80230d0218c4312867f0c5e104c203841f083a02ac63d8c7318de31d45e38c6918ee2fdc34783d705e6310c24f82e3090227fa055c029083a107c33f8681212a104c203867b0cee090411280230cf2189431780ab17b63424686910b1a26341c34783d7099e315424f848115d502ae02f80ab082619dc014867b047a090c1209095204e3fec20f88b90d1e17446648c591a4634d46068d3b050a0b8c05280f98902024407c45d1883e189431882f31ff6017c84a84130cf619dc1208195047a090c8138989014a17446a28d2d196e305c350c34b005e0f5c048806f00261a8435f49898cfe1a0420386790cf6437462d8bf507ae294c19b8a009173008c1838be48d1f006c31886250c5e0bac45c8100860f008c5e78be9179a2f04142802f07ae02440cfd00900dd00a631686250cee19ec01480ab030205e48848d091982336c68a841b0b3e15d468389890abe049c53f40ab815631bc20f80548157107c88440298c62189401482f301560604183868f033e34246608d1518aa167c16f89e6913f008c5ed837d0cf219dc86b805b006e00d48008bf3113d279e1be86790cee288420d90d693c707d402d419f833e34f4348841b1a75067e318862505e60df40cf89e185b623a246bc4cf21ba0b8c668419f861619e433b867b13c6279c267859f033e3552347c307015618c4312802905e618b433b85750d1e34246608d071a2a31542af859f203d1a3e31280ab0c5a15d418381810c6200a4179867b06161a3c6648c591a7a406417189e48d1f0c1c05581810c62189401482f306161a3c312862d0aea235c474c2dd1899235e33b867b05c6315c6318d2121cd1a3e312862d0aea19dc33d89e713ca167c66a855d1a610c1e05581810c62189401482f319b6338c65d8c4f19da0b8c183841b217d0d3664e819703b90c1e6768bb30cf218b431286770cf633842ba88d713ca287c51a830186120c0c268868d220102ae318862500520bcc0558c6f18ea31ac20e8c6918860b8c47485a1175a19e4312867b0c5e107c639849f18f612044f08a170d1e0c041838b80815700a4055841d0c62189417981f9117619e4317841f093e298c1a68d091982341c6898c550902133c16f8a16869b18bc312841f093e104c33d830b069a429486e8a6b1992348c69d82e309022782535c62f0c4a127c33d90dd099e334469682e313c211ec08a8d4e869b18bc312849f1ff61a0429a834d21ba29b40528cc91a4634ec5358a72869b19e433d89e3069a33441718c6094db133c86e8cd1192a430c05282e301363efa531c6310c4a0bcc01186790cf62f3c5e28bdb1e4e445a055c6310c4a0bcc66d8ce31976313c171841d189e19e4312862f083e338424f8ceb0902133c50b4029805202ac0c044219a26322434086790cee14d4686851d16d9082e6aa86810a6a10846a54181a18e23a2055c02901560604084820a845f0b6c66a420b815600a40fc88bb0416106c2088ffb045e34246648d2314d634f404486c90f4e1c1487a9030845f1894014862d117602ac0c0820b083615d4208850303f219dc33d822f1982341c68a855f0b3e262453f81251f7622ba117cffb0cf219dc33d830b14c608bc537859f192e026c04486c70f5a1b8438690e10259298e5d59014845f0c2c312862d0aea3fec33b867b045e167c0ce8a7f0f5a1b1c044809b1906157c646422f99aa325c0cd809b01121b1c3d686e10e1a08ac1218f930252028c7e6420b84160df4207822f0d0214d40fc8a631a2633446aa8c951a8a429c027809b21260672531c6790cee133c87784211912345428e859f16d9108633c867b06161a44534851d192d082e2108423041608be86f8d088417082c6898d550616167c881420b8c4a18b42ba84cf21de082c4c4859f1a29082e33c867b06161a44536855d19a9060601186790c5a189433b867b179e2f6c5f28bf10616167c5378f27083615d48738be0805300a4011818102122f1a0c0c41f0052008c105818102122fb2105c0232021060620e8ffb005202ac0fc88bb03021eb436380890212133c20f841300461a0433c867b17b62fa4185842d14d2042c2984181883e042438686e1099e008c5e78bdb1752066c185822f030204bc85d812c8053104c0fc802918ee082c6324029882602ac0fc841f083a00a435e8a6b14c6325404d90c294d734d404d8c8e94c70c2c35c86810a6a189431784cf069a22e608684948d7b343404d8c888d73008c5e4809b17d102ae35c8ced00462f4c8548ceb0156104467446b980462f4c084841319ca07e4642820b813600a20fcc1f9050209fc66041f9950a336a014c41d1ff6107c20988bb011200a40fc820b209e31ba105c41d1ff6022436487a70e0a107c10581f50d16330488d8d068d170b6485290f5099e0b6c668420b883a3fec04486c70f5a1c34370841f08260a6c1218181061634341ca8d0683f310747fd80890d921e9c382820b18d207e4639420b883a3fec04486c90f4e) (ReplayFast.packedGroup 6 0xa4e85284d10cf60c2482842058cf219dc33d8a45149a133c2cf8d54825b00a4181910702f2017c0968cc919ea34f46478099040a430469d82931245081669e867f0cee19ec671830b149a1ccc2e984110c02293a096c029060604b44ff868f1246081420d887e8613167418489de90ff325c5d78c830cf218b431286770cf615d4646855f1572292c1808ad2840b441c1028cd50c5a189433f841108361804666857513c9081604c817900be0814149c04f0cee19ec208823d048609841498f9703ee32c2102c17900be013c33b867b040a08f412182611f3207dc65c468f80520c0c43f89e711ae1a3c01a8a01015205e402f8099009e441c04486c90f4e1cec4468a05081e013c0bc805f1a8a17c44f190f6940b13445dd804f0c5a189433b867b0aea34b41a5855f0702292c5698655217928064468d5490ff1a040b4887f11af223464a487f8cf219dc33d88d7111a2eec60b814710fe21c4180888491af19e46aa88d7183127fe883817900be008c5eb8cbd1a02223467f8923006a013c0118bd7190e19dc33d84110836090467c8cf3032a026c2af89e31f45248e33f86770cf63f0411e412d80520c0c31686250cfe26240968411083618042ba89ff0616248c33d85f3149d27fe6768ce513cb17c47ee4923975634a219ec0230cee19ec5f88bd30417167c1858a4c825b00a41818923067a23a44459107025a082c66849898cee19ec7e7908f14990c0e014910702f2017c33b867b060608f4120824303462624209841d199233d46568d351ff607dc7cc4989805219dc181867b047a090c883817900be107c20e8ffb131202a426790c320723e6234fc6810cf2321c67f84cf082614d434f8cf8867b0cf4347492399760cf435043038c62189433d830319c60c2c17590f513bd1cce33c867b148a1a0469d850b0a0e290c8298a468607104c181433d809e00a4883817900be248c4c480a9099e325404c80890d961e5c399833c9313223467f49238846438c05448e98d0219fc33d827102d223a41858923124a133c8588c16924b19e433d8a44924719e433d8c87180633fc0a384cf10e923a633c8c01190a33ac46bc147099e21fa445c0230cf219ec5e98f270e730c2c52243038606107c347c88d19a10c0e014868f0606107c39c433d85b60cf239cc04f220e05e439c888b0616066c4468d4500be33fc04e80890d8e1eb4370870d0456090c4318729028630f445cc0a30251222e4468cea8e731a0433c867f0cf609c42038739061622e44458cf91a8a091c26789249173305c446c4cf0151222e33c867b07ae248c5298247099e33fa39cc6790c62189433d8c0119d6339426783d714a60cdc1758a00860700a434791070606107c096c04f02f2017c350830b03361ce436387ad0dc21c34115824310c6404c0a1812d0252029486e47398e7233e4648809901111ce6044809d0136321a350c6810a6a19e46428ceb19ca133c34fc51d15690c0e340867f080e05a420f86790cf61a7c1858303099e291234fc6810a6a30046428ceb19ca0f5c28e8a908d1f441c0bc805f00462f3c5f48bd317ae013c04e830b0336022436387ad0dc21c341158243048e09145e08bcd007e1a3c3948bc300f2028c0a181288d1f0c2c20f822c8d17343468486810cfe19dc602840702d20f5c0a3888e88ff005c02d43398cfe17f46a58c1907ae3d0a105c4cf0d22082a183c5390a2d0c0e33d8c17192a35140a383d710e508b63408535004619e433d8f2717da2fa45e480ab8a3a29a2014c0ab045a31bc63e8339005208b40558c7d18d231d463790950d0218c431686250cfe15d4639855f06060bcc62182e31172101c348900a86071894055862d0aea08b463e8c6918ea31bc01490950d0218c433f89ff08220bac20382db140d08b6055867f045a3454181837d0836103c7c590d7222617f42f68282860700a4112822d2216409c652802f1982013c0558d151a12017c855867b0cee09040ca8d070696157c1818c55014a05dc009869f0f5a1b1c39c80891fe602446a04303998202ac68a8d070abe1894316857500462f6c01482252216342433d867704824254340867f0d1e10442038d0d020a04241eb816b17e62232116c05f015619ec0148677047a090c84a9027044a18c43128179045a0df420d840f06060c1c1798f8b0d1611fc69e468b8cfe17f4340840713121a2c35088d705c60a0c2f68ccc8d4322e4346c5d914751a2e66a82e30cf2352c5d890db07ae2802181c02306062f92183c029045a106c84a86810c6218941758105021205ac5f9868b10d50c0e0118bcf009e0c1a116c17900be02ac855867b005219dc84a86810cf218c431686250cfe15d444582f30d1a140c20884070d422ee46648c591a7a406469a8c0d05c6287c51a89e5140a0244181822d08823c8a350c67f0d02425420386770cf608f412182410c4a18b42ba8ffb032a08943508a0711d20b8c62d8bf5066e295a503d095044a19dc45c8a1717fe281c66648b98cf219dc45c8a1e942f19dc2af8d291816281e1eb85d9140d22e651a83b314091a8602f8c631a962ec48508d31014a1a82346c0ab21be02ac02f81790c4a222c31882f30d1a235c852468d8c4a18b42ba86790d1a33546638cd1099e156450f468d8c5e189424f86790d1a287c50b855b21d234c2346c6770cf6)) (q (ReplayFast.packedGroup 6 0x2a445d80230c3a18c4312867f17a6335c0f881f5042a19c41378c9d05a208a43948c270592267c08a8ffc8453300480d808f0fa63e5a0f8c0a9004600a47ea8bd30c3a18c43128109189e0bb408a810f0e3e19cc16989fd11920bec4bd4127805202a41148fd502f208ac1178217024e19fc0f882839f6e09ca0f8c21703e20a72117c30b004618b4312867f0cee19ec5f28bf10612167c208841b0bfa15ac540422b815200a47ea80230c3a19e431886250cf62f4c0938c9d0212313c087804d014a1c7c84582d105da309c36b803105921eac4bc897f0da2049406341f1842e18c4312810905da42040f84229805202a4055819d9f7206720ffc2dd21b9067610b8fd50cfe049c139829d033a005c84081ee833b085c02d4127842e18c4312879b02120bb2055c41d00462f84209839517d102a60148fd51176008c33f8677015202ac5ed8d0919de336c0938d150b3e04bc02d8037007200d4800826f20362fcc42b412f9a2a3f5466d8cef00462f6c33f8677042a17fc652826f0bde09144b94127882632240b78cef01323f545fe841d1a0e014404486cb0f2e1dcc66d8bb50d0219e433d8d0d083e14d468984cf0a3a1084534850d0b420c14186847c815702a40148fd50cfe19dc33d80ab19c60c2c5268733083e34f42e985ff149d02ae0148fd50156049c208812e825b041424d4127815600a4054819d02f23f545fe867f025a08ac185812705060854137822903fe1a0433f807d10c610040b3835101b60de20ffc0291faa02a4055822b06161a0433c867f0cee19ec20381ff0ff620041d987f883ff19fc0148fd501520674141821504de07d4055822b02f22ff445d81ff131217cc11742298c3a19fc13786250ce207d445d862d0ad608a418088630d02059c33c86250c5e3eec089849b060d0c0633f8681080e0ce480181fe850700a4054819d1faa02ac115830b024e016a115c67f0c0219e433b867b19ae33b45d98ce50be22b6455e8301149d04b609686a08157104c05541ff83fe08ac643808f17f108ae04c808d180508a633d87f483ff022436287ab0d7607fc6438ca11806051c017824b00d507fe80d8290824f1a0433c867f0cee19ec01b8035200200ec5f9840910ea21dc1d98872815700a4054819d1faa2ff445d841f11d21a8434f80350d0214d47ea841d024e05e402d81f5042a08ac055809d048a3e5a0cecfd51116107c19e40a9815210440ce8d0900523f5466d81ff1a2a167c0118bdb042e32247db868a833b02a4208819d00462f9401481ff045108b67d68c96833b02a420880291faa22ec05481ff033a08a633f85fd040b085c150419d82f23f5486a80230cf219dc33d8bf117a6167c1858a6f100206743d686c70112104435c41ff883e02a60148fd51176008c33c8677221202a45ed8d0919b632246898217099e07fc68a90d50b3e20d444f8d07076e1d043d686c7011202347db8c0483ff344c0118bdb19123f54209841d1a1a1af468382290a3a014404486cb0f2e1dcc286848108ee31540868d0e815300a47ea80a91a76338c18590c100462f9469d8c8f0d0219e4312867b0c5e104c20e85351a6a1474534850b14ca1254086849e815300a47ea80a9025f04bc0968cea825f4274096c30b040902a688480291faa22ec33c867b082602a420e8127025a085c14d8243045604bc04d8c8503fe3252115c6790cf6351467281ff899e1ce2097c0890d8e1eb438686e1025e0e54696412f899e04bc1ca8ce0825f0c2c844800d025d04b614090b319d633942678228824f1a0429a867b00a233846968d29191a0c2c28e87fc815719e433d8c9d196e320418584cf015502a60118bd3061608b2014c029024e31d40ff80a918da104463b8023178e31a4027806318de441c096902502fa042462140a983fe049c63a8063005231ec0118bc718d231bc31886250c5e08ac17580a905b6142c28389ef13e614bc0848498845731bc02a8c69009e441c6368c77204a04b636487a70e0a31a40968c6e83ff00a40938c6d18ca0264637817318d2013c63a8063220e022436487a70e0a04b681d82db20bd049e01480230cfe017c0968bdb1a123304677804f04f207fc181822b082243ec300812705064092093cd15198218b4312841b0aea341c5db855f024e2962115c22b0607107c68986310c4a0bac2678cc100462f6c30e8679022a343c339866f14460b7c0848c5485071b243d386d90212315405282df01e107fe0968cc1005233bc13c804f1a12017c644816f013207fc68a80890d8a1eac38c828303fa0a542f890fa8527195c78e42839a1208ae68984cf1a2a33bc31686250cfe17fc2b685ef050507fe6778c89013205bc6608279009e07f40ff805f0cf219dc33d84cf1f2e291455d8243044e08f466d412d860600a433f812d0526104430086310c4a08ac175868d0cf6293c19b89fa8d1b174c828420b8cee19ec105422f8cf633948588c108457441c0bc805f0cee19ec6808cd51a96013c04e80890d8e1b243d687a70dc21c34382822b045e07f47cb905b03b908ae0118bf102f2017c6769097033608ac12182471832218c3948143117231022e8c6770cf6174419b90e514b117463468a3689a3008c33b867b17a62fa4185859f20c10a4e18190df060618c43128a01111a33445dd82eb05b60a4a184c0230ba1) (ReplayFast.packedGroup 6 0x419c6448cef009a05c40548cc11faa08545fe8cdb194a09147ed40a98242419c0b8804d00c6416433d82df04f2277c7ed8243044e076c66d403183ba07d4014802b01f2018c0188fd5042a2ff40548f8d02fa2ff409086310c4a3e841769059013e02bc0f881e31902078461141e382fa013416e81e283e305f46508c2b03c30b7417e40a980c63e8409781e0806300a431886251f420bb401581dd01f202a401841e38cf602647cb808913be1b2411387a7184e1b6405540a99f42048482c80a903fe1a0430e86790c6219ec7da8141003602bc0b682d300ee07620eec029005603e4101802881f3008c5ed80f917ad00c67d086310c4a0bcc03181f502421b4c85283b51f42060488381e10cf219ec0a0809f015e078c6418c8118460b8c0cb803103ba004c353870883c719e433d8141015e3ed40a1817d220e3e840c08f9b030232f46158ca12132065c7d980aa83c33e846228c51189205cc04c8f97048609140ed8c4e81f309ec07c419d80c63ed40ab81431f923e840118bd7178a40ac5e08bc304f601340be802d033a4024035419d8046090c12381db17a504be7ea867700a2204c62b841d1a4103e67d0802317ae40745e28bc902fa008c7d08bc5009a018c7da81430de902ae05080f0805700a4090802b01f207d482a8217015503e601580291f420484318862505da41640f6847f015700ac7ea802317ca2f4c055859f17e100ae0148fa10242008c30e86790c62189433d82f300563f247da814102ae006c83481f903c603e48338bdb198230146168cdb043241241698ca520fa0b7c0f840f98cf219ec0a0801b20d2027c7da81571f92048482c8fa10d02187433f862f025e278407c81e108220454236820b0812067486f420b803a00541bc41e193c207820f8c2c91211078e014802b1f9204847d086310c4a0bcc82c86810cfe078c8338d091982301466d859f1a2a104c16f8d0d080e0f5c10088ca83c719e433d8141002a3f2409090591f42016c09741e183021a0433f8407033a338c62c8d35181a01840be80f101221a8a07cc6790cf6050404f812120b23e84340867f0826101c20f841d00aa06546718c591a6a303469d8d2300c203e20cac1e3214904be85280230d0219fc5e78be5178a2f4c17183b30b3e27ac5f880f78826101a015c0290056342433b867b1fe2018c644812120ce05c46608fa1030218c431282f320b207e466d859f1a2a104c35e80890d921e9c36c82df025e03c2015c0290cee19ec7f8802a81530654852402b8c3a00a47d086310c4a0bcc054820b0ce218b4015856d04320b440fa90ab03c207c481b811901ee332469e8cad186a0b242ad899881ef3e840c0812120b21a0430e862f1a4206740be82dd045210d47da816d07f211c4264847501ee1b6c3cb87071f3e0d320fdc66f1e0107c631686250ada048482c81f103f634f20f8d0371f42048482c8681033a3ed40b68077053d0786855802902423e84318862505e6416433f81f104e6410c0f09035195a316487a8c3501420bf2105c0291f4218c431282f30152080e02d81ff806e1a0433c867b20e107ee2e985d0833b429469083b3033a27aa0f0c18100c634840be81e10b3e310411680a103fd07860be8cbb190a33b46728c9d05c6026c2ad81fb03c107fe0c080631a42022436487a70db203c40cec2e31976167c66a402b80523e84318862505e602a4209819d03ea0864015829903b607c601481211f4218c431282f320b219ec0fc81f119c643d40ff41f1a14a3e840c0812120b21a0433f8063076607c4101817d05ba27ac203904304523e7c3848775041508a616e817d184a326c84882fc84171b3436e808901e20284611809b1871080e33d8c4d05b607fe4ef8227123100ae33b802a83e318743128671030232ec6429029189e339464e82e30136065c7d189fd0af227d20cec0290cee19ec7f8819c832b0ecc0ca82dd13d506760148fa10c62189417980a90cfe0674141829a83c70ecc4f5419d80523e84318862505e602a40cdc0391e55065662682db13d50606026804f189904be04f8f8c8153048482c8fa1004619dc33d8bcf17ca2f245e2828502e60b8c0548bf10b3e3fc45e9412780363e32054c063009e008c33b867b08261ae404486c90f4e1c1405481e3032a066c1208bd28153008c20e855d17c100a605480291faa060420e8c7308260e5463b40a980523f5401186790cfe02a40938bdb1a12336c0ce8cef03e20854652826f048a24c42678d13083e34542cf812e83e3049c01480a9033a33bc7ea8cdb1a12008c5ed86310c4a19fc33b810905da07c468a859f03fe32941378245040622f20ffc0231fca2f6a0f8ccef1faa336c33f81ed03423294137841f048a080c45b8d12833b008c0ce8bda824f02a40148fd50c62189433f812703e20c2c0ff8229042a09bc180822b083e0424176820b045d0c0633d8cf5060632b2115c30b060208ac33d8cb706070914490430199fe08ae267892483ff07c41858127015218c4312867b0452042417681ff045e082c1158c58845f19ec63182dd13bd07fe31886250cf60bb4852841f21ba07fc115cfb113bd07fe33d84cf03fe33fc10688c6845307c4185812700523f5433c867b04522914011841f1e4d08a60118bd717ca19fc5f883090822180426841f180523f540938bfd02f2)))) (q (q (q (ReplayFast.packedGroup 6 0x22f62e08688917714e445cc4110a6522de3208308913f18a47ab488d8c8221fc231437b808a0dda1b9c37300320dea445c3eb086d221e02083ef06a60dd243fc46b061921d6206853090e7197c7ab4835869a0f7a400c34d07c11ff628385228ff713bc22282e289b7142c26d47f9888a08a23fac6770d111f4e15782d48f7f0abc0fc47bb826a05aa3dcc0fd0cce127a3d2c2ad0f491ede33382ec8f67110c11647ad9e2e095a3d5c309076a16a23d4c44305c51e9e15682d48e230ce438847a58cce03f417647a38c921a223cfc2350649169e2e985a68f3b188c344479989e20f1c141479789e61df23c8c3df0b521e2e19c87488f0b1d5428487838ef214823bfc66701fa12ec24c477d826a0b5a3bac50709ad1dce3b5876f8eae117a3b2c1cb0d991d8e07282288eb70ce43d7474f888a0a0a3a6c61b0d111d2e31086888e8f039c16a474181b60b8a39ec0c302a51cee23e82568e73018c02e8737884e0f7a39ac23506010c4e3d782a920420c4a399c23503b91cc61a6876c8e5308d4393c2af03b91c7e15483128e37018c02e87128e2f018c030870c8e2710a41ef470d8a7e16a218ac2ab066e0c52384c43d09b10026027873d1ffe3e9c7de800903bd1c1627882848e0305dc0bd81791c8d1aee7eb86ba8df7150c0fe46f389f205b2378ce0d0abe3802375c03500f51b8628a844b05051b7e05a81388813172c20446dd81760abc09c4565889613b42878282827b04e409e80bd050503e62a580f88ac315842b286388db713ec7bf46d989fa1a2236bc35d06b618e236ac3a51ce91b4e286876b09a51b4679a85308d9b0ab47a246cb82ca1a22364c5c305a517ee2fd86888d8f13ec34446c586861b0e1a282b506491afe0568100804f009c02546bd8ce20de2357c6af061d031e03580c709c61afa35cc2a9061d1a9e1ed806c8d4b13ec17146a38aba380228fc51f03151a8600f83768d3f06940ea469b8c8a1a22347c45b01911a360d281d88d173ce42aa467d86a20dda339c35106f119c61ab83550c7109ae13586888c3b1ef4349461988e21482178c43d06ce1172174c2e90c560bc202ac01900a9067e02e819e8ba3013c7d145bf81ba3ca22dec061211116ee28190328b7309ec14a40ab82e202aa02bc05d21f1012e02580568aab18fc2aa412980be04a2037c05d00dd04ae02f812a80d7017403543b980c60ee21c0c0510701077e02781de81e7013407940f5809a03d2036c05d00d90b3632182cc88c7190423144618c82118222fc64108bd0eee03183ba88bb190422e45b79e16221a286c7a90f4513ae3d4876289d31ea43c144e78f661d2a272c7b30dd5138e3d386d4825f1eac09744d18e6e1cc223fc7370e4d11f639b871688e71cdc37944718efe1df2237c77f0edd11b63bf876488d71dfc3ad44218efe1d3a1dbc77f0de10ed63ce8790869b1e743a6433d8f3a1e12182c7bf06090ce63df878a864f1dd43cc43238f2e1bea190c7ad0e010c7e3dd867c861b1ee433e43098f6e19f2183c7a50c310c163cf861880271a94009412f8d36004a049c093009604ba052c0a5009a3f2a181c65f1f050b5632482d4860319dc2dc42fd8cf60c82171c64708d90b5e33c84e485a719dc2de42d18cf2139a142c67909d10a0e33c84e2845f191c239422d8c8e11ba115c64708d508a63238470840719dc2dd41ff8cee16fa0fec6770b6d07e632482d283e3192416b41e38cf60c9a0f0c67b0645077633d831e833b19e427541958cba3d5a0c4c6491e75008e0118bec8303008c5ed412f8312015a07cc549004103de2e1868881e31e7438940a984f60264147409f8e361c32044c5cb0801015600f81d880631cd43a3402b8d761eac36f4029804618c4312867f0cf600a40908fa100560bb482c803117ca31647d889df00aa3f546718227123209c47e2826e80ab18c431280291f420bb4015867b006231647d88cf51a12277c026827b02424164664903d0112323c7e48c0d011e01544918ce2811300c40158cf5207a3324318862500523e841768c591f62342433d89df0fe605f4026827b0242416404c805519c6076c1218fda80ab3e7c1138f3e806300a409086310c4a3e841769059005619e433d806300623f247da81410286055c00d805520ce33bc6028c2d009a023c01680891faa336c2cf82471a2a01ac20e86bf03e6341c3d3841f0aae1cec7f98d12811300a40188fc900aa30147da8157185a00b40909067009a00ac67786790cf6050400d814300c619dc66082df03fa419413c808f1f3e091c3614055806200a47da81571f92048431886251f420bb482c802b0cfe067485283b300aa3f545fe82710112027c054821520360b7448c40a9805200ac018819d0cf219ec0a0801500b5027e0148fa1005600c47e48fb502ae0484318862505da416485283b300aa3f545fe80890d0219fc7e782dd01ee0652044c67f1faa09c4031867b18a230745fa8c4f005a023c123812f12420cec0cf40558052048431886251f420bb482c802b0062067433c867b0282027c7da8fc900c61a0430e867f0c5e06044f09107032a101c208811500aa19cc24c819101f203c436d87970d9602240ee808f015230520eeccff19fa11e450c8a1c81f3189430e867318be02a650c8f008063018c01481210c6218947d082ed005603e40ee81f50062) (ReplayFast.packedGroup 6 0x18465e856f0fc21c5638a883e8adf1fa439c8cbd0c86017403084170ade33040da831f0e7632da660c06100c63a3402e8de30c861e5466083d319ae020401e8cc699af018c030805f1cc201746f1815d198f0b24712456f8fd2190c39c8cbd1982105c6638cd719b601740318c3502fe17dc706823b0ab606c4408841b0add336e20f84110c05335e3ca8cd587a6334603e8ccf802e08ea666c5410f5533262af85751021331e3218795197a33041e985cc99831724420875b0e2d32f619787e1196f1e54031805d197632dc3ef4cbb8f2a018c02e85c9108732dc42047e1908617243f04cb98852148241ac36d0fb11ce63f487950c86018c02e87390b8a32ec1848cb9106932ee19787d49973109c3ca47398e722052417c4c30a612086031882f1e0a20da3e8c329065e1f423ffc05d00c21ffc41087d08f970cc419787ca904b0cbc410c1bf04ad1f5e1978715837e095c65887148e6f018c02e87370fad1ce63eb87390f291cde3c984210e6d1fc609a8c848fdf190c3ad47ed906a0c223cac7950c8620842e585c70b861f7c420883f065e1d6c3ebc06300c2169a3cac05d00c2162c3f687d70b8e170c42187e30e2e06fc197873b0f291f5e3f6805d00c220943eb85c1037e0cbc41182570e221c5a3f6c5c90b9620923f5c2b505d51fa6031805d0fe21fbc2e085c70fda1fa43f58cb78e2e1e4c658c42106d20f823f8c7eb0aee16244088f550fe132b631a8570995718dc1774ca5855e0bf2650c2130f351afe35f811e993b0db45354c9b86620ccc48b4bb5976a39c264bc4f505c532562c58c8c9923199c332838a991f162c2c08595173531367a0839d189932362cc859511fd322659f836d161d01ae05e806a990f068c0ea4c85888a0b5a641c6390ce232062a3802098f702f4270814098ef170c2a483c503f90a8614d85c90541315627c8c5498e306840f94c6f808201e2636c2a71e39077e2af81de98cf13fc0b64c6589f608a2631c6210c36127a630c43d08b90ee60cb83b898bf14b4344417f80ba018c6eb40f382fe120407946e3874e0eac77244e3874e345a036c14d011a01b2064c02d02960322019c4e30dc500ae019802a98b731246be839f1b0531261ca8c4880df093c0374c5987320e8c6be4c57874e0eb4773427f84fe403a548c667152131562e48688877307dc1dc4c5182e2063a626c3ab075a3bca624c38f1afd31163248f248ae715cc313856e988713ec3d44a6994d2394c0a58dc694d305340a28db68e8b185c30884828e1f193434946f5878e07f2373c5cb00ee102a372c6e51ac2355c0a38d5e8dcb1b946ad814b1acd1b960a681451ab11b0621d845c85e70cd417946a78d2e186630c87c68bbf096c14d45bd88763dcc290875f0eed137600b81ec877309e42e843278c6618dc0d9417b856a0bf2015c09102f6052c26786a7005604a2185c19703bf0a1c0ef412b82e61bd2094c0a3029604aa035c4dd028100360d681ec800b0ee42ef83270e89000e1858247000a04a4001800d14d1001637386e50e1e1b042de800500d529a613b8a689883056403c4c3d889a30e61b0863884bb097461ac1a9047530ce05c8491020130b627883bf0dc12f1e5e385de985719247964c2786120ed42d14c25876a1db2611c67b0d11307e2218c1d8cce18e260cc44706ed305e27c85349823141c60886130c1e30562d18fa50d2530462838a4517f9116630984590aa9300e1998c02981700f403e4c0588421e1a601c06907c70c241a683e297ff199c24a4bfd8a0e134a5fcc04101012fde19986aa97c319041558be097eb10a47b64bf3861a11c45f8c4250a412fb62638f56897b12f44394be9837e0b325f2cf0d0d2928ee19b8a3a97c30cdc5d44bdb86da0c1e183846b08b92f5e27f840697a7173c34a4bcf865a2ece0928bb3063d2f36060816a979313d425b87a8978f0c9c8354bc5863e11cc0a94bc38766134a5e0c43d08bd2ef61d985a88ebb11fc3ae4bbb888a0a12012c02500952ee632b9016976f1ef434a4ba986561aba5c0cb8117512ed6715814b1bf12e065c08e1d0296370a5d4cba91c9d2ece26890409763141c26a4baf88960a125d6c14d028a36ea5d5c50d0f851dbe3b787b490ff21fc22e4ba99c2a05346d94b81828a051c6cc4b7d835207ba56cc1a1042607ba569c60d0c26120a548c0fd08862a1624c841b09352a062ec86ab0f8229ba357c2270d5d29fe0d781b10c7129ce31c81b1064929c606e81f094df194c34a43ed89ee0fb43444a6d84b6068c11c477d88961df2535c53f0aa929a6123806b20ea4212347c0330d1d29962e1830094c702ec0a04a59808e0082147c5450cca18e204fc277051e027c8424a578be20a52529c0b502010cfe18d833e949f0c6c11c4a4d8b4a291e19a822503b9291623787c70eda0ed42e985a31487183434946c586860c643624a3b844e174c75f4a3789fe01dc0b64a21940a14243a98f0d0d2528662628674942f14247b94a0789463daa502c43b0946117a500c4c70ce9278e21d89e293ff128c284904713cf148c4f2c4710f8d278e251904708be1d5c3e149e1898e13e4299498981b207e24bfc4fd0e8125e631580e103f125ce31581f8924b13d4344492389ea08aa484c44b05ad23a6057813891af174c34a47398f26108439c48cb888a08aa463c4b90ff5)) (q (ReplayFast.packedGroup 6 0x65244cc641061a1ed423584e90af215544578613113211727b9c2a705253dae19788791d1e22027aec62b1ee93a3e1b68641061a1ed43ec842109d20f841258c9c987319041b68e8e97ff0d7c61c49578c8225144b4897506da0c34235846308c2128421c843b19f2255a48ec0c3066219044a2896906da0c3417b846b123a118c23084a1094e10e45ff89569ea73cb44b84f43961e3d0618483b51e593cfe25384b116a13cee0df8ec1859a185c7604f2d8a8217642d14f01861a10841b383e092170ccc48548439e02333c6688c35026a05a41e4802105ae05ac7a781af0c52040c4214f2b89d23272794c2a705993c9e33287ea9d8312cc22f4915922a0ccc7604f0b89da1a6a3d6c0690f593b063208ec09e03006c11d4ec1922a27444d4836d1d2701a4747c30d08420f82746caa51a5334a44c74e878b1e2a7a741c9b10b1e26ba73ac7870f1211fc2358e579cae0b32738c5d91331395e30b84609ca7163c4cb4e2b8b9e3d72712cc9d180a0f824d3c9a5134e38762ec8c269c2b0be44604df984461bac13a4de588a604dc16b48998942129c44c844b19f9373614c86049b8f10ec3b74dc3898212526e0c36d0d8136fe331856a9b7710343024db78cf60ad41474db38a123dba6d7c13505ae188461146c382761b0a6c1c43b168d35ce2839016984f14fc6134d679b6636fc3488dbc9ac3166c2c188fa9abf198c2ba4d5b8c8e308a6acc1b50599355628584d29a9f195428590169a971f8c5684d4595763c1455747f18fe2266a6a0c509168d34ee1a98d3a8ec713ec1b887629a7b0bdc5184d3b898a08aa69ac63d0c7e27523c1c7690f0534c61948a509a5b17645b94d2985ee27b2691c2f713e134862ca858f16ed34562c58b849a27040c24e4d0f889a0082686c46308ba0b2422c4d09886a17f2680c46f0f8e1a4a67fc4f70d3533f6331849499f3197c24a4cf586d61182679c41919df10342fe4ced88d61e1a674c66505d5335621e84b118d633543b540b5816a04ea672c61708bd3386198888899af12fc24a4cd58eae0b1c22f4cc999822e0a3b9cc6b087a12c43b94cc782420bf2660cf1f18d532f615282fc9977194c2ea8692996f271c2bd89c496772cec5a04c7d8cba15aa59dc5d5167531d62e985d9171d2cf62e985d9167931ce2838509162931ae21e8bfc98d31174241838d0a41315e2278638989310f46088708983f27044e489db087a12c45fe8c119ea611725a9c50b16a52f16023837895232e4c2838b8294af18ac17e4a27911228862c7888093c30dac68e43138c860c4a35fc6bf0239277e0618a04910b0dac7a648678a7e1e82421c2ef0689210645a80c3168920fe31e8641136120e62ea8a6e906b2e4c17b8a26905312847ab47f1866222123f7c36b14d51fb631f87d88fd321842c588668fc70bdc4fa47e1932e163c4cf47df85ee277a3eec36b0aa91f6e2c588b486270ca418947d98a7e1eaa3ebc6410662030c5e2475b85ee27e213dc75b0b4d000e13d80028fa3027452b47cb8caa28823cac4bb1521032605180c880df00bc037477d873a31223a8c39d18ad1cee2e98c108e73191c60f47158322278226dc44109b516ee07685ba8b7302642dc46e789e61cea35bc4ef0fe101b6016806c8d4713fc373462d89e61df2055c04d0155015e04580568adf017c0318c75082a31cc0308c6b1faa31a420c8c7d0c5a189466444e18b5e0fcc1328cd0831717242e085c719a201fc03e882700320f42000c0010b821ce442087e90f2a017403180610b8a1f5c3f1417f807e0762000c7390fd21c54000805d00c6210c3ca40018002017c02e8063031636e40308de30ade382c2e48c3502fe08f418d8df509c2018c02e85e5083a1a8c40844e18d2238320c5c7e90e721e541e987e10b9a1fa439c856f0fc200043ca83d30d0e0174030818b09c2103420c84151bca37843a88dcd0d6e0e5c6ae475180ba01846f2805f1b6237a41648d9502ae370429a851d0fba06fc41c471f871a3792270c05f00ba30d420c8415047608f400f81b107a204d416b8daf1b7e36dc3148cc883171fa439c87e10f961fa43ca864300c601740c584e108461fb2270c7e9000201740308de509c210546f083971aba00e401b8dcd05923652270c00100ba01846f287e90e721f8402f8db10f2a0f4c3438419082a37841cb8d5d0d6e37341648d95015e044c09d80eb09c20f241bb822a8d6f074c10c860283171fa439c87e10e2a30d420c841500c601842b988110fde012e2a085a880031fa439c856f0e3e1c5465d879507a601f401e807f200a1a1c02f806300020cbc3e887df0e761c5c3ed879308de1364384843904521f62000c3d300fa00fc01a807f0286190c0418001010a017c031805d00c233547608e611d1a35cc0ac87511d0e012c35b8323031614743f6473b826a0b4238fc7e90e7215bc3ca83d30d0e1f84802807f00fa005c00c803f0e760f44206823b104e1f4438f48278d0e04d43ffc2d70c6e0c9238fc7950d0e017c030871f0ffe395c7498e8f02b214d4741851d10720db441347ff8ffe0d9c41447ff837e20d23a8c1bd03721f7a38fc05f00c6017403083e11cbe1d243a88135204211f438f87fe8fc332ec38ac79500c6017403087e1065e1c5238fc05f00c21c7a39dc019007a1fe41e8456f8e721fa43ca806300ba) (ReplayFast.packedGroup 6 0x1adc162858f09de26a44d28ac0935318f43d78f0d0b062b2c3f1859b056a199447281e905d63ecc19a80fd208e2aaa1dbc1550d6e28844b18e53075e055422284ef05ae048435b82c50b1e0eda4d3c22b0ff625be1a9837a876f18f45498935061a01a41db842112dd269621a882e93431034417496f87c2054c4b4c365018208a24b1c5c902aa13bc6ad495789de1114485c047008608a20aac90b02a909562ec8f2d1f4a29ba0aac15504aa0f441af8361127e0d1400f895704763d740ee4957883210344a2c5c90bf924fe322867b056a198431c490b8832171c67748af8b8e17f243dc50710bd095612a887b0b1e2a92447c29904e921ee12a8a9e90bf3cb47d2889890bb0a9c5ed485b887a10ec5a7482786be370a3ffc90b10b50b16198832f10a509560aa8cf30b92171c1e8801f0476103434382550a6a00740c8824884ab33cc2e481550b8e0f4400f801903b20d4c1b08419081a10541d782c518fa095449f87ff104e0db442e857b12dd21760df8e9d072a3a7a413c641128a2c0442f8af68fff19045ba896910be2e2212ac15519e6171c1e88361083210541628c7d0b92007c11d8353081a0ebc3ff887b111e0954413885d126d209e12a8641104e217c57f488f951e2174498487b915e223c21e825512ce2e1c1978367095e21fa3ffc99304aa2662162c15519e6171c2e483af10f60b144ab87ff12362e4a4abc9d1183e0db44d4487b82aa33cc2e485c708320f44341801f04760d841af841510f636dc1a281dd129b18ac2b5493f93a215ec4eb491d96ea15ec5bd491b8b1e2e22361c6931c561482162c64112ba27045ba8b8316da0cbc0df864d09621b0c186830908d60cf41628d0d08b224562a78f1c8fff19043ff8975065e3322489c36d10fd244633d8f24904f24fc4a18255887a19042a085d90ca63cb412a878f0f8214344138694911f2da44478b72915f2bd457e8b050a0e194c12a87c1113122a60c88c1690f70ebc43d8abf159231ac283846f0f8e226456b487b875e22a4320887b12660cbc18483b51e5a2b0a12ac541087a19043b4878d0f421c2412a804a90f719043ff8931065e0c241da887a9153264c4ca8c6b0a0e22a423789d90f8e2262454cc6b0a0e11bc3e38e710e1d22662ec86530d25223e2ec8367084a3bb243dcf2d157121e621e887e90cb0bdc48d486183d23c9a42fc32f19811ffe32087fe90bb0cbc7474827866a0a940ee47ff99aa3302361c6410d8606fc3da87230eae3b023b9c58f15991b0e4ae877312c5095611282548a3704840f043df8c36187c2b543b989ee3e6212ac12104a30a94192424982761b0c0f0415582aa2a8c67985c90b8e209c0aa824910f50936078834d076a09641ef85a30516108c2e786028493093412483310c8633cc0aa83af04aa0ee40df82510662171c5748643184e3dd42ec865d15c90ee619886430b920ebc4a88f5512990956198864316721ebc19c8f2d1f0509361248155049a33ca128c0690612309c078834d0b9e22ba126c5c90b8e163c1d78f7f1295092667985c90b8e209c0aa890f1342217c1998069135e18fc2e389a1075e32c20c5c2250e19055667985c7082a17241d7882703160554454886510ae226444741558b8e1724343864102aa24540618331049206fc126830d0f6a11ac39182cd0c2e117c250866f0cea2c42126c3311f19092619880c3123a255a0aac641160e27444b4806901860cc43eb8309061a04841a683b708d624241ef815516b6108c0c18a050a6a2e220c5ccf30b92171c413818b049209341d78f6a83170944124824d19e617242e3882703160004343806901860cbc3208de5075e0c2418687d701e20d341db812107be05543ff816f0136089461a8ccf199a095412b80eb0772364a128ccf30b92171c41382510b8e21e2128c249049a33cc2e38687075e2a4c0df80c3065e19043ec830d0f6a08941db846b0e461ffc79d82cd0242185c1528611029e117c0ee818309420cd433a8533202e146c581424d99e617242e38827049a33cc2e48852849b09341288249075e030c198836d0c820c24186834d08d60f741d4846284a333cc2e485c71255093667985c91269092667985c90b8e209c1d7891110c221741b68e8f04a21c3412682491c4909461b6878f0f2613a42108c9d04a20f8242ec3af10ba171c2c78f55135521864d28861066601a43208f0090bb21744898f8a90bb19042e3885d0666269a7c5c641139e3e2c430491390b60ccc747491199e617244898fbb19e617242c789109f773d5448b49138b9224442bd89129c3b142434948278d0e210c413494d929638744a64949896a2522634c47108da11ac32a8c689f73142480b4c69887614246344fb3856a3ec633282ee90ff190443f4fad939a411c4dd4fa98c820c2419e87ee9f470cd480b47118a7e29ac1b2840b0bfa181403285cf0516168c388825899cb33941664f9f86d6118a7cdc1bf0fdd078e090833503c53e6621a85309f2f17644ec4f938cca3dd23f5cc350fd5271e2ec89c6980b0f8460285549f1b01a461c4cb199620c327c5c3331e813e0e7aa8b32915f0f7c12c8423115d3dfe31e8331061a108418f847d151601a41ef8423153e06fc61382590b9e22be145860291330cbc0df836d113222cc320830d0f6a11ac27485550c2614f422e88af0942))) (q (q (ReplayFast.packedGroup 6 0x38ac558893b2053195419790169c57141c71550278a7e1692812c32f1269405680a90228a2b1454316502389e604d480f86290c6e33cc1928017186a3f647f6807d05de040c0b44a738cf629cc679501589e604d480a86290c6e0c9461a8fed113e0bbc085810702cd210e279813510860b4280fc4f3026a1e5c80ec4170509406e58c86551f71406609a8feca02b04d41df8704a0270cbc355501186d621e27fec1351ff9403e3848c250b452eee2508522925b10941b483dd14d60ebc0df892d126213f409a8bba9e570ecc1ee4c4986d60cbc43c47599e561ed20c5c3b306da3184624875902420ed40c58324a01b0db47c6500b8cb63c7222ac67b19e60c9400d801f08aa29fa22ec36d193a1e1c235845d08762a9a804c3671dd63ba41eb8dfe884f109c1ee480190021db2801c65b0909400615789888d871de43e086c29fff113431c4ff78a0e10f415784b11fee1dac3e18bb11ef6048419a8ca49fef1d5c7fb845e9ffb3d240c44ffb9e3e3f6a7fcc76709a93d3625787858f0a3d327fbc0c103f11b0e32a85090d853fce020816a9fdf0d9c43f4fed868a0bf27f5c5d30cae1a4a7f4c5d30c393f9e1b38f4c9fbb03047ec4251844a09425fec5070f062ff27edc43d09a93f6603e816a9fab10f47884bb1887a2ec27e7ce25133d385670a897a9f9b12bc5154fcb942a0bd447948cd85f60bdc4664d5f8712357a7e3c4b515393f167e289cd095e26c27e2c4b5096626b27e0c4b314193efe7cc8fbb93fa0bd44764f9985f60bdc4644f8d887621fa7c1cf831eff12bc25a8f7e9f173b040ee4f839f1612cc7c14f8b962e12b45984f83894a2d5a7bfc4a9163d1fc627e80db098a1fc41714f6b89fa036c802816a9ea70abc7a1c0e703f13d061d98e709e5b142428389b29a830ecc6a04f27876632c2780cec105f93bde76080211ddb04c46794ee592be421c4ac4ec185760af401044d98f5e1d9c84384d9151a0ecc5574e9f8f5e1d9c7884a4d87661cea2a0c5410bb229345374e9d8cba3e0228dc2250a3539c62128ef69c5714245534de58cca41726aac6611f0109ee1d9827b06121ebc11283b51e1a077419a8cf89a8b2b2417b89f299631ebc3b38309076a141c3ba8bfd0242184c30785a9202e08946584d418882142c52284d29a77142c3494d0d888235523f5c2b50fd533e62e985a30c1a1a52668c4f302d60efc6684bcd8c861ed4184872301e20b3412b80651799333e260819499070cd40bd4b7b865e1ef25b0c2b50cc21faa4d0c67b00420aec641491d974e162c5cf47f18c523e023d5c35307a112e624184eb0ed50ede2ca858f173905560aa89a1076e09344cd43b789722dec1e8836106be106420a824d02aa19ec1d78643199e17243d58ac515b60edc63e869b09fa1fc448e8b611e3e3c123d5cb7b049a2b1425c83d106a60d841af824d02aa0ebc3d58cef0fe11eae32187af0ece35143d5875a96c32d6c2bd8b60999f2dec25c8d0c8ee70cbc49c44b982aa12e43b94cc98b8e1a6a5edc5c918451dce1268adb049a1dca3d5c67b199d09362068419183e1eac0aa824d16da0f441af8d3a92670cbc49949af865e258e0df89ae9107141c6a047ab82aa093425cc4b9098a269225cc15509de33221dbc4b919f109360aa89a1076e2dec1e8836106be1064441841502aa191c1d7824d13862734283885f13b236dc2b589d5130a18ac33189bb1e0a1db423783b50f8e1c345238f68849b055412687ab0b9221ee32384fd18451eae1db8b7b0c860f4400e8883075e09241128ce10fda2afc5858b8d0f56141c5ed424d876e2dec0aa824d07a20d7c1a98cee849b0edc5bd888312c60f4400e813b003e0d8420c8415075e3d3c4a6833510f609346f24963866221661978858849b190c35583091e86258c3e083b51ea60934458850711311fae3f581dc9c4b0cbc49e4de584aa2dfa43dcb79171a21ec5cd4dc38cca151c31c4d5b868a3d3a52bc50b0a0e2d5a441c1551342220c1db8b7b07a20d4c1af81550c8e33bc1e8836106be007420c8415075e04ec4c98d5b14ae26626adc85f0a0e2652686c3d106a60d7c00e801f02aa08ec6778248999b18cc3148ccc929b2534679c23b0649307e34385fc91070edc5bd83d106a60d841af8419183e10540aa8cf319de0074323813b0af2220c52bcdb7068a295c2b54cf3876e2dec1e8835306be307c0aa888119df13f406d822899ab185c4b44ccf856a1ce2666c1eb0ae9307e31e83b7075e050c1988c1f0a7e2dec1e8801d0f57092411287aa9993171c6ad4cc1824232c619a81e0983f0edc0aa8b7b07a2307c4d0c4f51341307e0a1801d04920894198863d075e2b0455b8a930a0e1eac5edc6131e452dee0aa8b6d8c8e171c27d8c2296030ea41d183991dc92bfe2858b5095eb18d40ee49d1895a2d424d7c7b512d31c8c27482cd12d215524d3c0c102a5093619883090a7e01a40df824c934b13bc22289a692c73d045c843b782aa258c1db899f135e274427786b7088a26941628643159224f40df87b5061a13a42388a6b06ca0e8c1cf822b0a42142425d8ab2944310542b949d1935e055435b8963076e267c162864313a2224c42c81bf0f6a13a44ebc36914d527464d7853f12c60edc4cf83af152e24f40df806906d230124d7c3b715a126a63318638876f258c0aa8e53076e) (ReplayFast.packedGroup 6 0x1d6c25087408eb72f344b1899b16f60ad43ad4b7b93363b9427e8963179a0ad415286370c7e094c51e8975065e195c6168b830a0e405c4d787b505ba184c275848516f530b66168bcc9dcb266c5e682b50a36258c3ad499b979a0abc4cd89638b1e258a658c53f135f18fc4d749638a363d7c129893d04a632c4712851b09fa14fc5e682a50c6e18fc4b14cb1979a0abc31b82531962407c4e14e8f8a16331a6e0c58b17292f362c78bcc9abf198c31c8c818a8a32025e6c253179a2b22663c441061a353c2378335198e135269cc66f0a35348e2a381e70ae10bce3af8f0d0882142c242869701da0bca676c36f045133568318484999b3d0c28d4cc18c2e135265ec2250f1a409a5e6c58f0a363d7c5e64c758a063dba5e6cc750996146c27e8253131218fc4cf8e250f6a1ebc3b3850712f608945e681211dca13540df84390c2633525e6c63f0d561f0417e83351a9e1a5c4ac8611179932c628d864704a618fc4ed89bb1f9e14142208f231356275c49cc58b13b91f0e31f87c10f8624e43d04c758a36094c55f8c6d888a407a5bdcf5f16c928a60e381cf00411fae19a87ea929b10544a6451b84a62b44129851b12ca40044e681bf065e2e4c7d48a288fb30a9c32b850c8a37094c49e87d904a628a48008b7b054a0ad456d8abf0c7e3f3c3d787671762048421e853f18da3c7427f8cb10a36195c2cf8bcd13092dee1298adb04a628a480087d918da094c51490010fb23f3c31f87af06120cf43b38b7b02422ec47cd89c296f7094c80087d9064a33cc61a8b7a98db3f3c55f8abd152d2dee29f863f1f9e1ebc19c8325044a16942e786ab0f820bf419a90470362150427f8c6d0a0e405c3258611179a3eb45bd8f9698db2dfc6af8b4e96f70e242ba47d984a6400431f813509e630b417e832516f60cd4112891712ea38943ec86ab075e1f04142904708962562616c637203d2dee1298b7b15b52ee63338f7c96f704d41928cf30362005c61a822505fa0cd4129863f145240047e787b50eae13cc5bd88431fb2140c06084d91ab6278c2e785d917720db480b860f08c12ee65788b0f0cce15b25bdc253200204d417e8325044a33cc19a863f20320efc61687050dce140c20f841b09b233342ec8f9720522d8a579c44d0a8a26a2563c5d31fd63e942d24a2984a62a924e5ca2905ee272a562cd2313250a4613e82908e2310041d78710948724c43b549e7837e25623acc63f0eb1275e2e38910938333b464e49b5867a29aa499cced14d51cc639883dc84a724cc1298ac09267094c4998ac492bb14ec2aa495b866a2552499cf591265255632a84410a1641bc34b493392ba094c7b3893313ce290c5b083350c7e0c2419e895b1a9e25544da8aed037e275a4adc9bd12b606fc4e08a6a9487094c31f895d1ece14fc5214aa980363bb2499c9331329290e55a8aa9132a27cc32a8441126631b24f3c67b09fe33247b3895d0c7e094c55a8aa9132a2b1c32a850b12663fa24e0c36915e525a60398c6692bb13cc09a82530cf6407c811863719920bf41928cf3066a08946ad83bf0dce140c20f841b199a31d426c4939887225a2498c2a70cb61432496c5d51d5524ae4f38696923312841cf852090bf128c6e0481393820cbc4ae44d9a04e3e9434c42539eb2094a22aca430b49094e80a845504a6145c26c8acd15262adc1d988831e4e34e442f841507a210641b08c7d1595136612990251ece265a129c4551ece24b47ac850709b2094c49789390766217c78289370ed206543bc84a117e1094e283863f028624ac79386ab063e1ebc4cd8815155e204c3bc87c108fa1d9c0df8655208e1a4c7828919051208941298257011e0f5c0958f30925718fc197899b132214fc1d9865508823c143b5876d08de14341da87c7054a16a4523904689b3141c31f8a9512562a344c6853f0caa1104197901709b23c7419a8121197924b67b38455202a18fc4c98a8f157624c419781bf06120cf41a68c9d12592d361b5887e957b0ecc747497b8a0e077419283350242405c30784d49233421c66090468ee712a4290451b8a0e1904355851b0f82290a22acf5908a9146e28386ab0f5e1f043b383390d322ec42d283350a35115633d84ff199224645678919202a19ec27f8cc908aa04847b38883126a2adc4cb8b7b0c861dca48cc455024219ec27f8cc9202a3d9c48c493b86ca155248cc63f12f62674558893b157a0cbc48c497b9c5625ec4978931169a24e24bdc63f1c5625ec5bd87af0ece421c26a8bb1087240b454c4b7b865e26444cd8b4d8caa421c2e98d0092f725ec5bd899293f3141c2848b4c92f72a9c55d86550ba61a4a48ccf1f210d115680a867b09fe332422a8f67132e190c812877391062b345558acf0caa3fa222ad0150c8a115480a897b09fe19ec6648773066a0bf40f082a5044a18fc71589f9123224bc49d89311272195c79649f9865e2f323b9d01512f619ec27f8cc90c7e38ac8158f4f0ee62ee44fc4f4f9c5618fc29f85d30d321f043e1878d204e089419282a51e9e246449789310cae11042864f4f8c7e404a4bdc64512f6115615a86611f0211524bdc97b066a3d3a796c53f1fd611045d5497b9ece3cb433d84ff1992266c29f863f132625ec4ce89910cae3da42e984410f821e343d08251204d2f360df8bcca05b036c26282e2a057)) (q (ReplayFast.packedGroup 6 0x105c20342f38316133412984a105e5133680084cd031612cc69444ad896612b458d451b895a2a62266d001099a24f456d853f1f9e094c27c851b0d6e24e455f8781054e195c39c8443135d1e062c58a3e8e7306fc29f82a70f862acc56e850b1fd5194631f8e8f1299146e56d853f1f9e18fc129851b10262a944cf8abf087a1ed43ec89fc8a3719b428d43e987d21a2228dcadb0a7e3f3c31f8651157e146c15282a71d1e2872328c63f1376270c49982a51d1d1336129819110c9062e2c7818a85e713e47af80db0322227c529816684f704d4142418b84a6062c4ad819104a613e422e418b92b613340c5864704a613e433d87811f9e194415a8aa905e62f2422188130cce1ce4072822b14e619c44d0854d02ae1a342f48a7f106a0f4413d897513b62e9c5d181bf125909ee31f897b13361e240df895f04f625da179c2f303161734323867b04a6268e27c868885e71e04179858b174d0bce0c58651056a1adc3c0895b04a613e455f80db0322325c117816d0c52111c1b2837107f23bdc29b841b053e313402d81e5043a06d41798a6a8d6f1adc129499b93ba270c13d89aa8ca3062c4ad8f5f04a613e43288f6114a6227e06d81188f03256c4c0895b1ee2094c0c584f90cf61a6c4ad85cd1fda10bc29c8157113e325a35bc5110d6d06f60df81bd117d0bce2c5878105e62d9a4c7c1910a7126063158f5692f73a44752859f1d55256e12984c303151e264a381bf13551d661a8838a8a2b14fc2d144cd9ea6062a25ec57b17490bce32a82f285270ecc578418b8b1e062a126ca291e89062e0c5824d0526188c4eb82b5055e18fc7e784bd154a133456d853f0eb210f428a8f73123d1d664af875915f513367e784cc8a2b06fc3c4836d152d0a4e0c5824d052513364d589db122e2af44e14293856a0abc152825312b6204c1498939099a25d46248b82899b094c4098514852718fc4a88b43136228545a28b29065e14fc14985d30c7e1aac61387c1099a3faa4adc2b5055e0a9425e851b0a7e2b6a28dcfcf0c7e2afc28d89631e3924ce31f89c313b626ec4c2851b0a7e402a25ec2b5026a356a126c253036318ac5f6418b836212f456d81b1049a12f40c589328eb306fc3ac418b84a6204c55f818b152d254e2e68688926706c425e8aa49027143c316424d836212f412645159a2a0dac2c5878908fb25dc0df89dc849b2b6c28a881310ba094c21a85c70cf63114126847d1f9e40423c4c93318c111f60328fcf12be270c0df836b14d61e2423e82590516181249fc58b12ed21762c58adc9027094c40984351087162c5a2481392a22d0c12984f90cf6204c2c58b450b8e275c29c8531188a140c4d8824d02b225ea409c4bf04a51fae1d58bca8e233d2c75044bd897a094a328c19104a506c638881b1154a194455f8a9703162b6a328c253026a0c94288884288bb10cc29c41b18362048409a845d1ece19445518aaf087a142c26a876b0eae31841b68a948ca32bdc5a58b271026403222ec1b1026a3d9c22e86511532062c546465183620484220850b0fd619444ad8b608ca31104328898e88bb217458a895315d626cc0df845c90bb14fc54d8f770876195431f8a8f13e221744c941b184a633cc1928fed03622cbc49f47118fc61c424a6c58b16cd1e5e7fc87ae8e232b6c1298797129a1c424bdc1bf1e923cd465a47118cf6171c6228fcf086a2afc28d84f912f626ec58f8959037e1c424bdcfcf157e18fc74747118b8e18fc43f830906ca0cf4388494d8b8e253412947978cda2afc56e85d3156619543cb49638caa195c50e424d8b8e10d479984170499253627c85111b5d219627c84c7106b10bc29c47eb86d6304426a47e38cf6094c27c8cc90b163dd432e857b15a91e5e285875b0d2604843e08cbd06491d6e32a850b088241bc349474188762d32336c253077e144437346518c7e2a2c55189ed15323c4429f8a428a3710f42208b1e88bf309478842538ca22b0412986511599094e12986510a36117c7af845f04a6194428a866d08aa199c31e8935132e2adc197864d0a0e1fac80b445f88be31b4129863d0ca21d047a1845f8eb6094c328845f0c7a3de43a0c997204a2aac55b8e2b198d117e09a82fd066a407c21c832509e6194412987410c7a3ff44cb9025061a406c235845f0182059c668818318ea1b9a3adc2530ca211547a1865104a6115432882531ffa19b23a0cf3f09562c62336ca9f1fee2ada28dc2b5055e11563f1899684a71944129896d0cda275419786430a36115431b82b51466407c5bc85071e4e1aac58587c116da3fac5d044558ca2094c4b6866d13aa0cbc321851b18da2de42838f270d560c243d78b0b0f820ed43b38b6d12f62e8411285d308a919b61578ccc8ca3094c5e682af056a1d043288835139119463ad866d0ca213f43a08bcd056a0a9431b8cb110c91d6e3a08bcd055e2652336c2530e822f3415789cd0c6e194427e8965054a32c2328cd390a361d045e682b5054a1944432853f0c7e06fc19782f7061a0c243d787b5141a19b4235833d060a1c8c22c8f3a8ca3146c29f8741179a0ad41578623054a18fc4c089ad0ca21d6c4de843d0b120c1c4e5836d13ae268a3adc51b0e822f3415782b51302194429f82bb0c6a18dc09a84f30f2e0a1428183af182a173c4a689c68e832f3431b8ee509fa) (q (ReplayFast.packedGroup 6 0x27ba16dc2db197e0b7c62942db85ba0b6c62548c38c8a191c32488c31f9626c2461c647119a191c324897d05f2230a7ffc0a101e93ff632286490e713fe613381d29fef192401c81d70346074c3418fb7033609c27e6c0471f493f1e1fc83729f830fe48884fbb818626aa7d6c6450c92275406188ac9f3319145684f358c8a19244dd86450c8e2c7c061889a8da32ce42578b8c8a27144c7cc452b8d0617f430d86211e6a107424a45138a260eb41d184a10a561b427d4c03b0ce53e9632386728da31914323889e8a571a1434186d10c36191c310843506e62f747d281090a5612627d2c6851171144e7d28f9b09421a143228649095e3ea44ea8b8d0186144c4564fa99f361a1432286490b1627745ca80c3116a144e0c885130a653e6e32286471f353e9632384b30b1e165459b4f9b90862ce27ccc6450c8e192433789bb163e030c44d864509421a143238f83032222ea479c68311e317942fe487d8c8a191c43e85930b362ce243ec6450c8e23c42c788f28fa3191c3248a991322030c43e409d813a1f427cbc657066e0cb45db4f958b8a3dce2a1830083ab08d411b81d48db3191c36c40b181620082350c0170d41276e4ed80208dcf0f1c3734f7188863d8633380fd093534e632386791a71335632a8cd50d2d3d7621d8655208e14242518cd49ea313b427c813a806b00d403e4e51807e01f23bfc4430efd38665e484f5096e3716022822a9b6b1b0421d8f5099f30cdc155830e978711045e14c0b8ba616925b0c54316c10fae1f58c0a949713f411449338bc21bea483c62912651ef6525833713ed181e30383b50b4633e430487bc8c0f1f1418486070d2924060f4821c8e3b13ec11745978b2e052c0a28dc48b2f36d40a68e508b23367471081471c3115fe2bf85988b0b23fc46281bf117d06e60dc81bb13a915fe2c2859111fa15fc47d45918af2162448045858b0a16442cb8b988b33166447f858b120d16662cc8593174106360c683230e39249632389249ea729fc11c4f4f863604f27a5c35706ed38f60b98e3c817302e40804f3b802a3cea7a1c2ab06213cfe030805f1b611f4613e8f950fa13cee00e83769e67007c00e82bf0ce122ae455858f116909de13b82949ab70b7c6ad4f318b8a20d24cac2f51329147e04d851e83db06a40f645d1855a010c0fc4011801600442e849eb878e1c1243ac51110ea0a0a4c6c9eb05ee2632796c5050a453c9e02381d89e4717942b649439d6a251c4a08f750cba15ec4a14ef79eba3d12776c9c7004203340fc4ee58a8a0e1c2b84eb58b1e2502757d01d05ad2eae5d586969d2319e4279869a96db19245b64e8f81c207c270ac5430ad937be1e782828d773c1c10e40ab8ef21f0429085ed0d2501b603686bb015532162778c848d8f171c3634dbf8a861cd26d7c3af03f9361609290869adb10ec2414d5b85ba3aba69cc4ef0d1134d6396830e88c7030c2314d298e6a08d457a47358b8a1cd20f7c56703dd3456670899e8fa309f43e84b618b822d82204c077081109ee279827a8fff13f481642c5858a1ffa037c08f00dd1f0e27987c2919713bc4654bed8c8634d2202c66117d9100e20286870805334631f86aa999b072c7a24375808a0dd2664c4c3192d331e0e58188997b141c7b44aa98ea22aa46c040ff81fe2a124edc9ad13b532c607d82ee98eb0e242f28dbe98e719940f4904c98af04540b64b7b96f62a92624cd45132930b60f281b2984b10f42304afb8cca15c2069cec101a524b657d892c81a713f478480d30041268652b89a116e1307601081311e01305622683629823199c7ff4bd7884a2f362848f6c96f712945594b6d855a0a3a28dc4b30a350a6e14d8dba96c317841804b4d8cc6315a4c3cf1b144109161228eb51bde092c74a4245930e09141278de6930f37541238e908fbf1f7c4c34b4b8c5241323e1c1330f852cbe2258c1c964f1a2484181689643068c11f4293969e0a4c5b24b1b8ece1dd258cc35300412c5e20e849e8d730ca435c4b158c6e07e257dc4b51f812bae0b08688907f190c41f4abd86564102557c3c308012aa61c78d849537103c20e8602952b13cc2298133203a13cc16b81330041034e4c780d3026202fc0858166951f104c2ff4a8d91e612bc47c4a8b8cca26b431c4a7386a20082521c351138d235646a88c894830bec46f49f1817218e24edc66718ad272e11c82d29393034401049c785620acc01049ad856e26b24dec965095e25424d9c44b0fc526b615c802091ab0cdc46a49a394a20cdc4fe49a18a122d3a432cc7310c9266e54385d91505263e27e8f090042034c171497b828205aa4b1c69914de2dfc2838b9092bf01dc5eb495b81fa0ba24a6c0d903e124ce31b82ea925b3f3450a489f913e2a942578ac8913f12cc7e34865962e142c590420d94820cdc4f64201842208341008d6c906b13e434d40b1816202cc31c48298c9a258a3fac169022205aa204c4ff08111f8e27982828f1310943c447c388a60b5a39cc6b70e711e261b384af1dd51e062e287f48e733eec4cf46b79f323852336c4f3184519462e2867713450bce0c584a104a613e41798435131d0bce2c7818b05e61944333882910b919460c5866f05e61f8c7bc82b51f9e19b43288abe899b105c79942f38316128412984f905e6171c21a89d70a7214c43118fed02b2) (ReplayFast.packedGroup 6 0x368404b839320d632246d140f381e62fac6c54cad996a14e204bc097013632b212dc1a304b608ea65fca7f048132d63438604812b026404a8cad9b1e27c46ab4ca384fa17bc14a4ca1830603b408b4c9f8826369a64cc3951b41314e0038faa96fb106c6d249f193e2367408a8b7c93e3103c6d083a918a50b9e1738101016e27c216cc2d905ce02946c54a598ce22962644c171021a362a63fcda5090211dc6c5810d1b45314e08a8da298970e3c6cd4c47842e137626e805a984f05d42088da497ef018c2068d9e97d704345bec3991b4506362078da0815302a40b9818c92c71a5432689628d5f0cac15586ae83ab172414c81d4891b27d419b8a48890f12342438638962f2a9444480c3133d1ede4d687b6956313fc20043d587aa38cc1ec8da087ab0f6c1ea8d9e953319240d081d694d332245cd40a181423f8a520c6471f8d03ae02280ea841308242ad855d1a5d08266698559198907be14c820903de29045348d1b1a4e0e747c78be694d30a640f78a411ffa187c30d86230b9217e42b58a991a2e0e641ce8d1d17ba3edc0868a6905dd2a66323843106e529a65be8ad904e5290620785c9083a17f20f7c3a70c8a192414c873907460e3c104861f0c36188c14c85c903de349c5ef8d2b0bf23fdc7db810d0ad60bbc5be827283df08240f7840f17cd07be104829900b600ec0f7840f1a3507be14c820900b6172400b861b0c46191432483a3081e17f469f81ef021a0bbc39c4209873e0a641048fb7109228ac1d58bdc945701047d24849872a0eac5ef42098b92108c2fe86850c8e0a6410483730832101a104c6850c92301c1d583a917ba34747fb805b022a329c01b8c8b041205b461782c9029a21224f0c35306f126a62f08e1492fb02ec09c49738bc617f249dc39f1de524be26384c10a2d23de00b88f3803e0de2478c443135118ee0da863a919f190430e48c38c7e309a428c5cb1e49212e31586350ad51f460f482208f732fdc3e046e3873a1b8a3bec44109a9164653485908e0b18ac65646b58cea044c358c9731ee918ee14c826c8af307a42b8863505d5000e0a380028a5710e4309893b1495122e0e5894c877f172434d42db803a114409c8704858f0efc288828284cf08d4108c07b04e507560e5826e818b06243df804303a901b660f8530804f030432286470c92009c16d82c9042201b413380c50af23a32133c6471531024e2ba841503f901b6108828b05b6024c17d82f705920b1c013851301821a14322863b018601b44be8aab0fa205b4032858915620a6412c892e80db030434286b504ce01b4425852b119d099e2bc817e8423009c06082db01260b2417b8211042b163c55542118d0605fc10a8605193e32bc2f9821082ff163c4fa409385b60b2401380c10d0a191432386830c92024c5598ad1154a1ad40618ac9111205b41b58267007e122c68d888706f2007c0bf895f06e5122e32286830856181456e42678c8a191c5528ad106d61a140b68caf194e01047d283951951024e322864701262a92062c06d1185024e16d80270c8a030c42880931566030410c8117023e084c342861f0c36191c324848f0ae203140b68267007e05fc00f83791f320dac358877d1af903163228fad0af622c2049c2db0186009c06086850c8a024c032816d1111024e16d82c90a2632cc42881f501860314163802701821a1424581671e6a23c4049448b8c8a122c2bc8ab2891719140498a1d14a623ca049cc7f03ea1ee4479810d09162f2c65a8175012523ce08b8c47042e0b7c64c47b98c8a1ee4519485185b6030c16480270a260304342864511e623dc35a885105ea21bc2958a2a90a31ad4342864510a223e4295c16d13c231fc6598caf0a3a32d47db852a93c319247fc48f791ee0bd450e48f385b60b240138645156601b616c80c101fa045c7fb805b1f6e31fc6578c4700762fec65383db00d923c606086451e6a15e442842158c36188c7be80fd022e08547fb47b98c8a18ec145858b147e0a6448f82599e2e096216dc6450c920b6c4cf46b58d0a432a2bcc61b0c463df407e8217022d03d608680f48a57122c08b42db8c92394a02bc6b500ad009e16d86451566009c16d85130d06181429582c90c3619143108f9b0af204540848d3f19f6126c65985f300722e847d289e08af30b2434186050af20eac65786b1874e0eac1ce8d1b1f9a349a2bccf9b0c8a2f9c5ea8bcb0be62e841b5839517ba3f345ef452b8c8a192452042db8b2a009c34186050423163c56740f58c36188420f8b16804f144c29588f10592009c08582d9068a0b6c6508c4705ba328a013c6b10a2615e429588f10592186c311810b022a009c07a82ef11e503d630f861b0c4232845f58ad90f72107c2b54027979632bc6238211012e009c0508faf01e923ce3228a330af6162c51c88f3147d2fae1c48ad88d63144c29588f1022a14ac17d82f70a2615e447882c9139e2fac1098bcb195e025c01386b11fae3ffc0858c4697d7186c311858f1efa27d24e7c58f11c923c61648d3f1966066c1d58bea8a5714ac3418649139e163c2ca88f113a5273e324858f0b06273a295c6450c9214ac520c9dd0c8a19242c589d48a5715e429585790d0617f420f861b0c42042c58b49b79376163c4db45798c8a2acc5558589156223cc2bc8aac92fb290455948cd85ee)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x105420d874f081e1284152837d0526110417289a10caa120c3b08b8d0c7e219a172c415081e106c149841d094219541be850505ca18dc2d0863f17da2c2c380c5b9138d16862828441054a18dc1be82e50b42120c12087611d821e842dc853f16150a4e3a7863716ae0a4c4d085b916be3b044d689c70c7e299c50e882913760ca462545a18882141424187610ed21e84782859d0b423b0a25cc58f15dd0d3e2c78b5a800b18f432784410a0a120c3b0846d09d61da43d087c70ef63c14290834f0d2e364414485ed084a0012149c29315e2268473842e5888212e45e142798a0a109413c4033882a106c3a784c5098600cc5b8874f0b1e2da2019c4bb098a103c20e838b083636546c986350c56223c0198efd073e0eac7788d890ada180c10b8f8e806712ec20a841b098a103c20e8d951b260e2c4478d21115e1d3c4998d950c6a18ac31b84571b2e090457b8a631b322b144a28d9b00661c04172904c928b25146ce4ac58e9e24cc57b86471b2e298c6cc86350c5618c431b8457068e1c040198d9b1b3a2b140ea800d20991c060bc816f0e02042c7444d9da00a33bc03f4af79c72389c57b8e349b37382c7088af71bd136667338e7b1cfe2bde2cf842515ed365e15782b5158934863a78abe911f105420d874f07161074207888f1a422e0c5c2842b0ba63bf2690c41508361d3c690488f8e9e18d431586310c6e191c22b81fd0b8a003c0ff8687111e3d4c1148e39062e0c748028edf1cfe38440bc80329b2712ec20a841b0e9e13146c94d95819e037c0104d9389862d3e6c98509169e163c5a34d9396d2163c4d0414f8662053a651cb6f194531a62528c689b23195470e48f18c8e23c216dc3c305b521d62768874952b006c54a4b4b8c662d2a527c677149d0c3e331830e99db13ec67642c789da0b1a6c7c6771e61069e0d38f269b1b12ec7b84d8b8cc63b923a7c4ef0e9d24ce2e089329afb017479f4d6188863862683cd07082a00a2183c641060d355e2e089ca9a5f172483d482786b2209a54ac01515291f6632187d89263190c498473d86621cf2557c4f1155d2cbe33c8b2e9a5b0adc6e14d0f8b1e3582669c35106b608a2662c415081e101a094c41d03f903265628abe806704a401980c8998313dc29c4cab808607621f7c04106a60fbc1bb4ab18c5232aa269c52109a6108c1d78ab0996b10dc6a146a78a121a9a36cc5c90db1328e1298c9f8b96244264cc1251761323e1b58db499130dfc63fc5091b69314e2848c4b866e405a613c5c71a712fde320876e97d7130c4bf4bd3824a1e5a4fdc5cb1845053e061814e933b26744fd82f715b92e965e98ba50bb22e9a5e9c5d30baa2e8a26bc4d71dd90966199806904b12e662a1854704812df627d822a96eb08dc0d9498185520ca416645a393023d1222fc3b308be168a5b7c5c312212dae29d860d17a60c02573cb6509762d0a4a1c36b1119214e1b5836915cd17de2fb86888e5b12a42828f6c8def1f04396876919820c421ecc853065621c2123c3d91286093c1238e8a87b30f6c1ec8eda8d1f010435e451f8a3e1bdc3474b4982d200f40b34af9808600fc0b540b38166343a542c4f501c20b8c31b8447089228a416a4a4f8b8a1a6a522c8e9175d27c6057813a92bf00f403d48fb8dae0e2a45ec66303d23df407e86371509223e215842515f11eb62c0858b11f51ea664784bd0b1e160c5cc44bd991e12f45d046f58b861bd225ecc8f09791cfe00f82388e630c6c03547198b8a08d413946fd8b8e3c5237ccd2d16e90b6607182d88d5317240e6888e8d3b19dc45e45d18bc236fa2dcc37118c9135e2e886cc87030ab406e82d4861f15141c3856a86170ab45dc42d983a21f4a14bcb490a122daa14ac9f916dd0a1e1d98a4509ad09e61d98731178509de2e08f4b03f9086625d87a883bf0ccc74941a986661eb20cbc22705560cdc195830e831f171411a82d2831b0f1c364417583a203a416a40f380423c241b78a4a812f19047fd40958b96257a027c6350c4e0baa008c3c1001f170c37d400b8016355c1ce818d1b39002e0078d9d00163e3c625400f8016103c6d08f8f073e366a005c00f012e368420781f50022365c10c8d91042e003c04b8da10826002c6d3400f8022365c10b8d9301e6003c0ef8da6801f00446cb82171b26013c10c8d9103ea27c46c7855b061640bc04a8fbd02ea36942088c89083636840078da2812b364c2ad85cf00c620445108d9e802300446d0840f1b3a00446d081f500a202544f88d8f17ee104c6d385ef04fa0a1c38c8c270d3900460fa89f11b1e09e46c982951b1605c40cb85f3012a27c46c782d9031e1be437e8fdf0d5209dc2dc8297194636546cc82431b4e06a47878a4f00210b664f88d8f0a3a2df213cc2791b160a5608683a91b450a1e04a829484f3065c4f88d8f02e209e402785f3012a07d48568063050d004616c8d8c8013002400883808e1702ec05e83928e0f0bf412043938ac615a431c4287882a367a0c6c3ab0319077e209841d1b42065e1ca8d9c81e70a1c6d3841d1b3a32641438c9e8017364c0cb8d9d03be1c1c3858fa71e7a1cfc0058c7f1b2636740cb81df0e0e3cf48178287009e27c46c784111b42025c0078da3021a32246c58fbd05be314a007c3931b39002e143855f009e27c46c783810016003c0798da50822) (ReplayFast.packedGroup 6 0x164c5cd408f91fe15ec481400d8c6a18ac3188637001a15c2045cf5305a502261988462809b13f41174005822a14d2001c003081e001201bc0370296051c7114037801605146e540058ace180c10b82a10bf9000e2b18567017224ec2498059042e079c001802107121054207841b000a188432486830c8e191434281fd050610043758035019622a413784c91fa204c404540058712106c2498217082a06b4207805903ce000c01081f50ac615a405c893b006e1c2c044804d129a1f0c04580051eea1322045c19501163e0c0478eeb1d8a38c475082c90be602763ae89d2811f0e7c71b8ef91dea3a9c1648553137e133c73e404d8042159c20a81ad0e16158c2b4841b081e24ec05c86eb10c6023c2e582bd05fa10044c682e709f63dd47c184c9009a027473b8eef1dd2133c5a7409d8aa602dc1cf8ef8809b39047528e951d4e3aac72c804d02ee018c04e40b782e20e7c453408992ca1bac43184f70111023e49d86eb10c6172c0078fd2805b162c544402b876e2472001c49303ce07a410b805903ea158c2b380b91276103c20a841b071200840d684030006043c08a8195011600ac38586490d0613740fe82751f0630d461d8cb305920912015c115021e0424207802d0055022e7848a1c805b04540ca810f081e105420183891f060644063834503e23c040168e8d08b60f54327402d811e00b40458df10fbe0322047ce6d0cde268a045c14b01163a5c16487e8805b0ea4717402b805639dc3888ec51c6237fc75082c9005900ae015839f1c1d00ae015839f1cf900ae1cf805d1c963b1c77d8ea7114e01340bb808f049e0a42001c493082a06b40f3805900420e2420d840f03d202e40018105021a30cc52980b7032a14dc11683931f0630ec69b8d4d1a3a304c69f802b18f1000e20780b9082a100c2b38493042e06b40f3805900420e2420d81e90ac615a449d82f1022600dc6ca80af032a14dc34182051f0607f41a28c3519f6324c68e8c1319ce31e40b78003048d0bc60f3840f082a06b41c4841b03d215a408c8599000a046425085691eea1324454853509da07c413a8bed058a1ed43ab84030192193c1788e8c800b191c0028f09072516663438f7513b614d426444dd8d0a14c2249c4dd1eee12462cc858f191a166c47e4245848a243c804890c840b1a0c49d827503de08120d6cf87005102e601d86bd035a02e40f4805a817300ec1a886bd035a0de47d28491020a043408080b701720b8c340839289231af41c481ad80763e943ac84930922041407e81f311e606b434082188d7b00ec35e8c470efe1d6420d8a9b03e623cc22184bb0932197c3d4477f8d7a00ec7d2835106f2105402d81e71e121dfc1c987b79f1200a23bfcf091b2a00144c78c970326046235ec03b00b607947d2835103d2008415c87590f6e3e1c20d8c910efe1af249dc0391f8516861c7893a88c7118c06185a08a37146c5bd4ae780ba018c6dc4003811a000a4aac12512a9181e2e9860691df23bc589858d16152b9631f864116712b16030805d00c6378a4edcf09045111ee60889da88f311ec24084791da911ee76b847b1dc1237e4f78ab305f2237a50ecd95045925164a284d6931b19e431c895988a625624b2c19109f2059a4acc4510041028e4fa8ad105f22392016c08f005a028a4a2c35f16d91cd61a281dc82fb063c20c873482f32c745ca8b6709462d120b8cb8b0a122d720b7c16f02ee05c40be8e4e82df25140b781791c7d251671e8e3a9273072c0f840bf88a602fa18cc31912f9246e572836b16091d3e2a4854b1b2902c60aa874e806f00dc05849098f7e3d8c1a048af8a920f3c0ff48a79df617bc76340c789da144416840a38146052c063489180c201746f0488f88ee11e472148718c5618d42b6486b880e31bc20048678eee1482119c2330a9630b2423c3c7001d067e32985070d2d01be0378fe1114d0246048819e908b08947ca472b824a10f43958f428fbf268c04581250fbd022e04588708ffb07140e6802081170cdc4354025811600920cfc3d7033d1fd622189228ebb163c49c46c7972222645c944978aca143c24b464f931a2a5a24bc44b12121b7c24b45a18eba0b322cec9d31a7a2e8222bc62b0c46115a25cc62b08af18c431b8cbe863b04e414241ab817604fa002c6350c5612ec1c5800503564132172c44108ad0a4e2848bf082930cdc8234033866e3da2002c4bb082a0e2c20e84c50986128431a862b0c6218dc323837d1b2a00cc00281fd1266171400781ff0d0e36747a9831d04521fd415782b506ca2fb40a48293172a259458188a51dfe300a149c293088220a428284830ec213ac355877b19361484212889285272d9c4ac8af1113610ac601414982921654172414997da052414944578a16120a149c5950b1e2e2a0a4c4410c9e14142ca84830ec213ac3b486ab0ef6421c7968bf102922242002c033098612ec2628d950526115c2508005054a0df4220864f0c7a142c241876108da1da43d087c70e1e167478144578942001422b858f16a1115e20d840f082a141c2ca8f4105ca12e4318834f8c8e1b1a172c58f16b900161a7838b0aae0a941be800512350a4e1c585570942115c1be8293108e2b9c4228b930882141432a84830ec211b427587690f8e1dec84390471b221ff4290828902f2026c2158bc68527)) (q (ReplayFast.packedGroup 6 0x2e2a1bac6390ce2119c1ba4a1380e601224a7c94f1425300e33c844b1abd2fe60708b15199128a61ff86f281ab035451481f08e030ac406a870094bf271c52f4bb583ce2ed25a0c5d31b21297e776801b0499253e5a0894f032e297a267c4cf0f7d2f4e0e78a70976b08c40d949d193a23c225c3c6291a463c224e8c23113a12d4e4418afe8d5301c43544297852e141c5a9470f8e1e22025bdc9f705ee2662524c22318e208824f5c8e903f11126026900508910f564dc81cf038e0f524e8c1e7064d26e67a281f101c6271a1eac9c707aa07e249ac345055e06247a381dc9237184c2aa46bb83aa072c14c86ba9213007477648a78b06163c59947b986ce246a006c58f001a2e1a3b7cb7b0ff51b6e2e586da801b163c0068aee8973191c453400d89720032371c6e318b51abe0578fec896b271c06a81f8801b12d40068bc7096a094c006858f00da12347af8bd3126a2b345608aab1492411c4dc81968b3734d43e044b5801a1e6c25a89eb0b3512d63cd858f001a18f407086af09420e8c1d484b513a2310c451896118062bf2357c06d001a163c07088810d5e12ec26e87b318863cec5fc859b14422424246813f17691c3e19989348d5f01b4006858f0c7a3d6c24687b88cdf0d14393421589da0c72006c70f0cde12e42c7879b001a1abc8008e870f7e030431e8215126a220421d83330edd1abe2c78bd300da123431e8935159a1abc5244bd380da27d24b2c649131203644a6863112c92c261fb8372801b163c2ca8acf001a12e63cd858f00da19ac05186490396331c0ea84b91e8905fe1b38b08801b00343cd8a210b1e05fc49a8e870b1e2b342c78be1149105fe036817e94f72f8453d479b8b1e115603684548d6f32042b6400d8cd61244036800d0f361ada006c00d03e2113a35bc5e5071215ca006c06d089e03747a28649001a0e1c4e3444f80da1ada07fc44f01fd2bb64ac8282822314d40888530905f365466444b189ea107c41744a78962129c57640ff8cce03fa5e3c4f50c8e036c0c884c30e8e013429c8bdb200e05b25e1c36d11192e4e2c78b878b062b2a5b4c32713b527fe4f18f5d13fe0304650406d8b06163c0368aca924313b434443d987b20cb4199892096b32d645c38a0516652bfe57f8b689717321420b8b7b888a13bc5b8c31d015e0a125b6cf090c710106020816c96d717042f085fc960b191c33c84450c712ade14186850c71273e118826e81d31a0c30240d581d203524e2c4fb12b60b8c115836f1b29256e27d84471e1236541b8822e9203151c31985451b2a0b8a138c26f007e09c2347c4010d1e101a036c06d0b3521c62e38d0885df358417747f59b8a0b8a2cdc59b139d01b6076806c8af3358425b82ef86ee1fd2076c1e901fa256c7d9834280db1c3c076857903d21994438857305de10cc20d85fd0d0e01b408585348af3179438740398fa2240401c81e90cca0ae458244838b1e2712076c58f0cd607ec3878579066a07a433282b901da18f45608aab153e120c28490470c8e1d6455b87c70cf211c46968bf115261d8c3dc8299043a1ff46db82da8ec7036c3b14af7888a2bda3dccac11556220449a87b9208d2d6e02c821e93a312d42c789d0960b320479140ed8b1e03b22bcc1e90cca0bac2bc841d10e103b60f48ac101da2aaa387c58f15dd120e2208665160a142c31a848285cf110428582e68c9b037c54d40ed887614242558665090618d402782ef066a03b47ae44838c9a199457d856d06fa173c24190630e1d091e21d824696a312fc45e40d581aa00825a7c5cf10e12c76220850b17a52c16285844105d60bbc19a80ed19a90ae615c8cb0817f04cc05f4af78c8e19e44ab868c8157142431e80aa95eb0cc44cb40ab8d5602aa577c595159d2a6e6408c72950b03ec0104381839e0e02510c7bf055e3d140e381cf0c9219ec059c0b3019a357a50ec44d1abd1bde09a82af1fd904961968337197a141c09286f684b306ec12c49eb89862a124e9c4b70fe927262e08b6a937f10d4660498f879e07f24b2c1910de6315437e8e50923b172414c826e922b07b4510475d8eba01dc224490f8a862992486c4f90322059c7ce811883af13dc615403f807e075a47eca7f047d0af636c82bc91e7011c78442bd8c8e13f415e48a78886357a3fcc0e11ec51fa62dc8020889313f43fd82e3089225ea3aec4fd0ff60b8c1178449088e1d723efc0db09fa0644261816d0a72401c026479d89fa039c178804d192e011c60c477f9e660dda3b1c76301e51d761bb804112f51d663198c728e8f13f45f580db09860644299806b02cd0b464fd8b6f05e5067620a819c827b04f416847118b961a6a385c41710d517b62f683dc8dcf191c34e46bd846a2bd40c7420384060c6c4f542038b860f1c20f82028b331e64373863309e20f1c0c68f4f05a115a64ac8def0041158e228828289bb12ec3fd44cf819a0932249c0cd08f3071c5148549131903de27880f688c700c41dd445b8b8e3cba201c36f16f90f5607189c8876f030c7cf42f181ce1d1c31b82e285cf0cb45e942bd8d3a094a150c4ef0ff10a4623c8e46848f245443f424584920d0a102c0e7162a292a0d6c6411b8d05de6ad8e4282e311e4722416f846e0c920a2c0451fe5032e33d85c50f3a1e7a063c65b18a502e6343808a811f343c0478587016f) (ReplayFast.packedGroup 6 0x2c54583872b0912250c18f8877125a12bc268819714ed2c561b9808107363a5c6f88ecd162a3ada1cdc36706d62c2a096c9a3137a037406683411aae18f42fd84151632215c5ce8ec91d9a0e6c7c1812d1ae92e761b4836b15d1258e1a0800d1aae105458c8a43113e3b541c78ecc910706747a282b10c6a18ac318863703e2037406680c101aa220c4d18341137a258c52a823f173a2f3e5838cb0973b10dc0408eff1d323b746fb8eb9162b092c43b4963937a268c1a0863d0bf60dcc21b88570f123a642a98eca91070f6400685fb113e12d2372cbe1173d17ee32480b9079e297a05cc0b9063906762508f45056218d431582a50c6218dc0f880dd019a030406a83d9162a26f465089a3033a2c1c31e872b0622250c244ca7d175225b2188cbcf12a1067606a81f11e8a18dc31586350562132458a8ca1134626f408982a507b20d041b9831f09a217ec1888121033a1b94208838c833b12240ce4311862229422fdcf4505620d040f886370c6a044c06a84c9162a18c465089a306e62e741ec89bd0f6a1d5c35587c10942037406086490a021cac2fd838d192e258c2ec8882973b03746ab84151739328606e80cd001a355c20a8b19173b2e7452f4b1581aa07c406680dd1e8a18dc318862b0c6a0ac40898b1513460d044de8ca1160e18f452a8cb18b16215a650c4c903e2044c7a282b101ba0dcc21b838d097a325e1c38eec962b003431e843709920d041b98a43071a0e0c52f4a438b1e123231ec649191a170c04544b58c7a1ed43ab858f0b2a29d206ac3d90682038474781f9038e073c31b862b056612d47c089a301aa252465083b1035632c425d8219162a1a1c52184950822107c2fe8c969963268428b8d111ce638b46fd814b1136353c4504c97896a03840fc82b30c5618dc74781cf038e0d044d180d51292328464b84bb162a290c24a841f109612f2650c4ef07920c7264bc9a10356145c7398e2d086e0ec476f8dfb1dfe16260a588b4896b03840fc82b30c6a18dc74781c7001a325c25a84bb0b12355c1e580d48b130f642c444b583f218d431586310c6e19241718b150d0e12d40454c97971203522c4c63d0d56163c2c487c1091a3dea649c63f0c2614f43558bf70f82067a50dc63f0d560a5c3e090171ed219543298a1a98b30ccc4444c53972214245b14c33872a0e3c7654bcf96862ea453049218cf224825e1c63f0b160c24429833d0aa917ee2fd8222974f1ef42bd848c930f2d8449985e1130d2e864fa858f13f92e762a483cb06c52e2600e84ef079e0c725bbc13b1fd92cb611c8c529657216c5fb4b1d82f22d145d08b13178625dc19988b4960f0b6c01048af8d0e22ba14bc2970529162614a858916a508561e7821495ff223458f889716522c7453048af915e107c2b44a7b8a9207fa53acb3717822dda0cfc19f165a32f4592488396fe2f0459f429794ea0a5c2bb888294eb0a5c2bb8afe94ab25dc5d38a89147e2f845a24a3b84da09d42e28cbe928329545018b0717c225024b0ca2514ea2e2451d896092d725ac53d8a3082ff05fc59b4afd96560d9c57e4a7b966e29ec5ce42ef896e274c1a882ee927f24fc4b64aa9805a29f2548c54914bd2a065408b9a90af22b45bc8a7d179e28ca395ca3d10ae2a443954a87950e28f2059c649059e02ca372c6e5093d23ce10f82b103e51d460e381cf1dd91b9608384948b2f0dcc371449d881e104424e43ad98660eb41d183a91afd0e46554875118b10e362cb838d07220e8476945979d9635d41cb8ec88b2319dc2a18c92828f164437283910b2e002c47981471c2d324e5a68a1d004123ce70f83911c4123c633b854311e10bc65c583730d42039c17888f305c530ce619839f074e361a5c5c4fd09fe0dca48ac5e1126624545b049f193e233ca1c6cd77071a35e225acb8b06a612d2231c4630d9d16ae2d5857498a710546294a87973e22cc5438b830c7e2f3a58acb150459324610b8704991b0f1452f4c7986e62c643644c71882615ca3c4ceff16262d143c48b9498df17042fe8c61881a07f262dc3cf0a01314e20e81fe9897043c0f84c339dd60eac6c04c2d883a0d8a60ccb4306ce2c42256c4ad16ca12945a1472b91662d0c543872b170530460f982209717011402381f094f3103c2068362942316042c58b33145a259c5f08a7893f311a41b78a10852b27e414a4b7b8c6a0d8a4a5ca5d044e252a5aac22712a10a565aa850b052928de06d8a3693d70a3c6408a8a8e1701ec69743e386ca0f8a149c47105251b7636e89ea877310d438583b895c32f6c1a080288e0303844a4870113112b7e57084ab15bd2d1e27a80e1162a0b8a573c9f10649273e00f82990ffa17244e74a37832213e40b68071146e2fac2618c1900992b8e54f8aab1fce2a4a508c70103f12836222901d1909271e4e38f4494172b8c2148b2a8d471a8c58c8094833f2834508819f14150c9e7848231064d1c0631b8700899f0abc26742bd8cf60af2168c4ff05a103de33c80f685cb1954172445b886a116a3ddc4f30f750bc627e82f0952b007454a4ae580be2b9a4dec63d15c925262238cec8153026405442678b8a099a493cb7b15ad21de43b89bc904f197c41348778966252242bc85706660cac43b4857924e0cb442b492586ce3f9c6308b4691d31724492467186c618a42b8446791d2))) (q (q (ReplayFast.packedGroup 6 0x26f406a800d025903565e980b901662fe40c081c701aa26f41ec8aef14fa28cc4568bb316f106062a180b317f226f45e980b907b207c47a280c10c6e18ac0d5818114ba22545918bb3141d06064de83d9091a1ed43ab8181094a12cc5af83871465060625a8bc116f104fe5d289a30f5e3c34537818081ab297c4ac801d042902e606a86750f5203545e9808101662fe41ec80b9032a18fc00687b509d2268c1a08373173a37c409f81b5033f29ac015413f9a0a19247a28e970c6e18ac47e8eb7049624fa06ac0b3098e04fc06a8bd3152104fe006885c817302cc0cf8b47032a150c5e9864906e60aac0e3813f035607e40668c030172297a0d5c6770c6e18ac15985fa827f06d45e9808101660f641a0813f041a0ec40fc86370356113431583a0889b12cc1b58df11c5239b42c58588876306d45e186130c7e1ed43ab80c119ea0ec2155c19f032a02cc5a3863f0a8619dc1ec8bd303e23d1406080cd0c6e18ac2fd87b50eae0aac10683a109660dac230843d10b60e1c51143a1841a18fc1d089ec8763163c42143a18a360e1e32b90170a06335c1c38a5e841b268c259820c85570dcc1ec8341096a268c5ce8ecc833f150c06ac0b3098e130c25083d901aa06d409fc58f17862e74309887f1085035605984c7098612fc250863f0cee0f645e981f11e8a030406686370c5617ec25a8b9d15fd02ce1ec834101aa02cc09f82ab074219d47ba85c71eb21284312862b0cba1a6c0fc8f4509e203040da8b21033e123424387b50eae2a7c5fb8bc11b05067e1ec863f174e1ed43d784e91e1a067a1d0c0d5016604fc1d8896b091a2f4c15583a1032a17a41ec83410b46071c59082cf090e25842158a9f095e3b8c7b685070df10ec65e980b305560e840ca85a3038e0b3c43983b087430354059813f074225ac24682ab1eaa17a426084a107b20d0424481c7039e2c84167844c89130354059813f074225ac24682ab1eaa17a426084a107b20d0432481f11e8a033406e86370c6218ac1588b0711fa11364b0842b089a121e3208cd912962cd2226cb531ed90e8605982ab1eaa13041d081c7039e0b3c1d8c3d90af61ef450d43a181663d540f88f45071b044c47942ab816619d4059844d07623dd431581f90226189c31484c109420aac0e781c701aa0dcc09f838d14f23bb21c6c48d06e60f641a0838d090e340c68583a117b1113605983b11eea18ac0fc811309420aac06a83d91eea19745d3863f0f5e3c343da84e90c5607e406086270c52073c0e381b506e60d040cf8eed071a103c1e48362871b0e3420a841d183e2dc20cfc57b19261f740cf43b181661304250813f055606d406a83d9068210dc22683b112d612243da875715c50ec61ec83b0891319045058d0a890f1ed43ab8a9f124a2502226c48d07632f0c31f8613063e13442c5854f10fe253a155cef701650a5e0f9821e827f04fc0cec8a302ef19dc0f88f4501ba18dc31586350c7904fe09f8675016504fe059813f0ea23bda09fc0b30982067406a83730c92007c00e80190a920aac04082971eaa2cb409f83cf08a20d8a09fc437068204fc1d8838d02260454086893b170230cc0bb886c87630f6450d42978682067400c80b30c9203541558549003a1304250867707b207c47a280c10c6e18ac2fd8517052e3d541d8864110ca34421d8c7b50f5e1d5c7868b59107229d214bc51706820dcc7aa82971d36145c2a982971d9d0aae2a4801f1aae316c34e419d81663d545d34181801a2b5a096ca7d14662e7c15584888173152400e8677079e25640968669017104b600e8543079e256418e8687139502ce09681cf038e06d406a83d9090e268c0ce80b303020b3e16d8eec830326f439587b510ae13a43f78b31142a2ca45308125112d02ce09681c7033a08fc24389a301aa26f40da83d906820dcc3da84e903020b3c7c186d101662e744ae42cf9d9a0b3c75d418187b2035409681b5090e268c0ce89bd0f6a13a40c081cf038e132405985451dd902ce1ec80d5025a06d424389a3033a26f43da84e90302073c0e380b31dd906064de818115022e7a0c0cb9d028f15ec5358ba28167113424383d901aa04b44de87b509d20ec41b9819d1346073c0e381b5068219243318d8b070e24ec1b18181187a02cc0c982a50dba0c440a3839b115a29ac459419d825a073c0e3889d025a06740e781c71aae0f2c52f4487833a00344c38b92833b04b406a89bd039e071c1a0848f1346067452a823f090e12f40fc80cd179d12f64de82b3179d121e1b984371dfe3b2c75c82cf98322e741cd894a833b123c4d1812d01aa0d044518373086e06743c48edd1d962e74368419d81aa04b40e381cf091e228c44e843706e6132433b89a306821924243812d1346073c1a082cf033a297c49d8d8b0979123e09680d50682003452188a3091e10dc1b9889f1d9a3b742c7817f08562bf2451c1cf038e3234441889d8a923bb2441c2390d91123e06a84c9001a290c1b98437091e150c3d4448f801a19dc1a08649091e121e0fc848702260e32247c12d076203540068677137a073c1ec83410c6e18ac15982cf0bf606ac2c786ab0f82067408a8b81113a228c65e886c833b0e3424781978326045a096c19d1e8a0ac431a862b054a18c431b81f101ba033406080d507b20d0444189bd12c6268c096823f0622) (ReplayFast.packedGroup 6 0x752040c02f00f604a40bb812f001a268c00f8341047e08141a883550102039c0cc82ab1d7e15ec10a83111505039e5c580e705c627e40fc82a5035609cc13f899b0c7e15ec4b88ba9174509ce76c839d1af5081600f823f001a0d041028129134606641588273061e0aae4cd82f10af60c42139cf8309923b341558eba825f17042a4827303fa333409786ba862325c45d18be114710bc65a185d9167d0ac67688ebf05570dac10a427f973617645cf4273803e06061e5818080f700bc03d81290f5108565a18b5514c1075e59e8b3a80f705dc03d802f18ee00347aa808103860d44204820514aa162c0cc40819096262203dc08100f60d44017820503ae2e9c2458341042a25ac2c08a11172d085621b858b0af62c344298b8f084a3b2a0ebc07b06ba00bc0e1801f02ee07f42e28b2c81030e1403dc02f01020d0403d8029042a19240eb421580f600bc0e58988841b18a4313836283af2e2c1b980e71272254a0e5c63716f501ee0bb836100f502060bb8549010207f42e2873f14f502060bb854900f701ec63e8353086e0d045d38c331d920e7c769407b86a60d7c0178205086e165c03d84c9131218ac0404177883a05da0e1c35907a9066653e8a3312da1b9459c41958612223443f833d08b105de1a08419005200bc0bb84ff188a06641ff898901b218dc159819512f5066601781991311065620f87e282ef106401789890c6e18d40bb82f1032905de017841902ee0d044c4863509160ac431b80d9005219240ca8b8b0bee06ac11085e503e505de0178177086e0bc403d4177805e0364245898906821064014864903322e2c34485cd02ee06ae01a8c5682ef179c0bb41998c6a18dc0cac36307a906062a48d5682ff15143384177853e2922094c0d90d6102060868417093d00be0948081005e133c663801d055e2ddc27884510506107c63b8934825302040178cc717a6323449a40b98af62a82040c02f010202e40948675055e19ec32484cf0dae0d6400e8177070a19a20bbc56516ed04a604080b9005e0abc33d8649099e1b5c325835b06b20df43df8189036a3d6c66384bf098e044c0948561072608840bb8933126905de14584a1003a3fb45bb8f510506140c49085cd14f608940bb85b70b161c3a0bbc9bd02ee3c6449f41778b1e16540bf8b371b6a2d72094c4bf098e19a205cc081017200bc267801d055e2ddc22888748173020405c802f0f7e133c00f8f5b198e192408985970a5a1a7411d866e817300bc7ad837301021efc5e984cf003a007c66382af0c9202e403d8fed16ee10342088f510ac502e633d81130dc614b462f85270b9a15a45bb4081805e133c7ad8cc70c92020405c8f750c52189c1b989350d3a140463783cf185902e60178081099e0abc33d8649017204a436b83830cd104a60178f5b06e61efc094811300f600bc3df81050226020405c84cf003a062466382af17a6192424e8b770cd211e449a4129805e133c7ad8373198e24d41c8854906e613241e58c14817306242678f5b198e288426480b9070a15cc49d81930d7d02e62f08934810300bc6638bd3099e007400f87bf1eb60abc040835d082a106c49a8b7702521a1c2b44081886e165c089843706e601ee58085a11dd60e54773402f8102072c01785a30102072c49c8ccd005e3d541c6402f810202e4666863103ae02040e5802f053217246fc402f8102072c747834106e602cc0c0800d027e1ea466682b10c5618c431b81cb17a61924160855700f600bc74b407b82ee28ea017c24303ea01ec1208df11d6e00bc0cc81c30dfe0c8438186b304fe00947568c471ae906060408bd314be1ea42e285e707961bea0bbc6eb044504be1ac884a8173020466682b1017204bc0ea824117a6323449986ba825f02046668631017230ac5e985cb14be0ac416781cb1d1e0d04059812f001a06040bb83fd20f505de15886350c6e072c0bb830f0f5106062648f830a2e268477041778b9617a4120827307e20e141b1412f97a602e452f8c770bce1ea205cc08103963a3c66682b106822f4c05c800d0e16268c1b98437025e04fe5ce839b167104be765812d9dfe2b7205ccbd30102297c0e58e8f199a18d42e286310f4614041e781fd0c6e0dcc61640b39486268a040c0b3140202e4059834117a6192404086fd14be0ef4014408197a602cc5fc812f06e602044de834102ee003409689a3027d05de05980b90c921a74097817717f213b44de8b9310ad05de0598bf906e604bc5e9808106822e9c09fc58f0af62e746f88b0f12e201a4458412f81662fe44de80b9130e04b41b9812e825b00344d1812c825f00344d18bd3010202cc5fc83d9068207d45ce8df114be007c1a4823f1d6e04bc0da87b509d229ac4ba8b1100d222ca097c00d00ba268c1a082c11e8a3a5c1528551005e092c0cc83110fca247c0e186570dfe3c7421f812e817302cc05c819d17f205dc500800d07b226f409f41778166060405c80d5001a02cc5fc89bd134604b45fc89bd07b20c7c26887b50eae13a400689a309ee05dc0da8195150e2d0c0d5888516c906ae25f8496832b1fbc2c5894e82ef26f47a282a5005600b45d4893e81ab2f4c646854302ee071c44140b98166280406a80b9091a02cc5fc83d9137a1ebc7868acf10722b2a06ac0b301aa0606263819481ab02e424680b317f2)) (q (ReplayFast.packedGroup 6 0x22c31c854d03ca0d0c175448b81b60e6c15043d9894e2b7a1c8c95707b10ade15b8390891309ec17944878b8e13ec26183b888f70a7c10e40758c8e19e4222807508f636dc6968d9488f7191c33c844500ea16e423cc2b513d5116633281e90eb231cc15c85470ec5115e27e80db03d2087c08d812e85db0a7c11141eb8cca26b417582ed03d62a12226c4f70cca130c480904d03d6271221fc6310c462142024c059009110d60f483fd0c8e199415c8059086a0ad44e889ea886b036c3ae8409821a100e1a182e887fb18c47c38de4878b17141e243f18b960f162f3809286c3130c1b184fb03d2199415c864712021ff41e283430cf60ad41b0895b0c710f160f48de5120e0adc41740758cf2191c22282db1a5a36543f4404980ea037c1b88048833b0dbc63b83c51859022e13d86470b8613fc1e384450116067475743d98346076213dc5c309fe19dc3a5827a87ab18943a643cb81ae25a213dc3c704f50ec61d88c1c877b18fc0df8f18869f19dc1a743b1846e3e2a1d0c5e30de9080e1e3818f0d7a18cc101439b8d423c9a1c9c63502f90e460f28bb8871b163c335879b005e1b34051438786da1182177c2ef1b190e164668990851b06fc0348dce84b30a3412c4199838a06621c1c44517110e062778a0c86c3151c1b04363888e100a123c641048d02ae32a80aa811719dc045424d849a1a321b0c2bb17690d7e33c8ab68407080c2cc435d8caa1a9a1adc22900922da21acc22510490ce635e8321883234a2188cb1915d9010606b8040861f173c6d741ab83ca2dd209ec44509de04f4582411b822606aa07ec0fd02363d8401d8a72859f03f408c413d92fa3aba02bc3c70dea13c40c7841f0279009602b802485670f1c37a841310d50aae574806912a109ce48a8490849b00bc324869e842b2c840f8420589761eca01ec03d0fa5024e2a18092818b00bc06241c7952e2b6c1d98abe82ff2be47ec411182423f72056c84f065a236203ccb0309462bc2017c64900f2044433d82af005e19940f48fb11ec61b3405681c714b209344a286d702fd073e598836d1605044603c802f055a02be0f4834319d101ee444832d14a101e61af8079022219243d489d7005e01e43b287a90222171c36681cf038e3d8c157820513e23d242788959015e09341e1807a840b01e43d48111099e178c63b4181846a2b9a03cc181005e0acc19087a9005e1d941ec8205022209cc0608215038e073c4de80791f061ed43d787570ece0b3c155830f062101e62e38078861f2cac1874311912e226c50288a4861f2c7c5948d8516610aae5308a67140a29da13fc85b08c1044608881819ef200ba088c2050c92060433d82af03121efc66681b5038e073c060835d12b200bc088866708f609fc2a686d706b23d8425084c1027e072c4de888d06b509fe01782ab022300bc0c087bf01820abc666820504fe0d640888f77039626f456d86ab061a1ebc3e0846b06721504188830e822306040c482af199a09fc3df835d06c210cc0884361805e0c2e20287a884ff06041ae8189039e071c3df830b0b82033413f430b805e06040c481cf06ba1efc157864906161984249430b86c20d641ae81810f7e03040c481cf038e06d41578ccd040a072c26780cd06c608941854363879e152445782d286c30d640c08189039e071c1ae82af0f7e192427684cf019a0f3c23c856906e6106c106435d86ba0d7e7bb802e861726f4185830d163a29a42358577061d0d760c08189038e0abc66687bf13e20d7434383590a021ea42198972861726f41858b0b115a06a44b6435d83020abc3df8189038e33344f886490d3a1ea21adc30b16710d667ad8181805e3ddc1028181042a00bc3b281b507b20d6456883690af62c3a1accad10c7e099a0c0c02f1eee00bc3b282150f52071c0c084d686ab18fc345432181c209ca188cb63167e2c3c42f8b90861f2d7c59c8a0517190c2e186830908d60cf42aa86130a7a118459f42f18af62e42133cf39028d00f6133803d0e3104a633281e9135101ee03d828282233d240578f510a22044203cc4f700f204a2159c3430f490ac62e0827f8bc609fa155c7a505560074267834285570e0433b82ad0c920c2c0f280f908f509fe07c898f004109ce7b1802e847f0a7c10d42158d9a00ba102c06d005d07564d2876e8397316449e41c389ea248c3fa867c833b04cc07c41998a8e2ed20bbcf470e69059e2a18a651e3615b2097cb4b05c50346068893c825310d479789e110d5039e20e907e81ab10c44354081827e229c2c187b880f71044435402f805e01ec4b28081055e26240174081805e0f5406a807b005e192404080e708a22484094812f127207e42e6862b07863d5c3f181cb0a5228a2097c0d9005d04a60e1841b0fc5039e040807b005e0364263890c810302043d440d580f600bc1ea8019091603640c8819d00fa1bca040c02f200200bc040898881a30cac5284081868201ec7aa8081005e13e431b82b3091603644a6819107aa1bcc0b38a53022e046449d80350e0a035439f81c306a200344d181410fc6149c0158aa9127e089c75b839f1d7102060178649010219ec15781890f7e0f540e780d11439020601789890cc601ec01786370102159428783d506b2335a040c0d9097e243203dc02f200200bc1ea807b02ee04bc0408ccd08ae) (ReplayFast.packedGroup 6 0x18fc06a40b18532172c017819d01f602c41b78411155d067658381c503ca086c0828402827b1d3c09e84470339022e04980490082008c03680fd034e1e54017806d1eee345431f82990356336c058808a835700bc68a84670355069e0178f771a2a04f406780df0f2a007c0d382b5056206020d3c383035503f604980fc828f29fc108413d819e037c6ca87fd135a08ca049c0930091042e33286470cf60ad40cc8b6c81f7273c01040d595ae2b6c3d78f0d1131013e0da8df88093010407d8041009e252402487a9098a1c7435289c506e202fe0e281e5064e0e82024c4fb0c8e19940f482b90ffa27ec02480af19020ff4545404f81fa0104011802f00da18fc33281e902163a7415c8d15009e0c2419e813d028e069c06a806d1a2a191c31f82290d0227ac5a780be834f07a40e68b5a828f3a7401181e90082191c1b286a1033e06d410f80590dd60ddc784907d1b6e0d441478c91048209b209ec66503d20f1402040d5888e02bc3fe8326817f268430e86551565013e0368e9d004600bc68a866503d20ae402086470c7e19e422287fb05420d94027838106120cf40cf81b505d6087c18c8146809f13bc33286470b8a150c611813c80830104011802f00da013c3ca80bf1eee069c28b8245018208740ea81550b8e13ec06a41d5858a18fc3da8723134207544cf82cd130218444cd861c848b01b47bb80410046013c3ca81a7134200bc162863f043a1ebc78686c7058a18fc186847106120cf44d08adb03aa29ac1b289190e39087605f834f0081075649e81b3837e267a0d3c0bf184e010207fc799083e1bd205fc0bf008103f66aa87a8817f35543d4804f805e1d6404981b318ca069c63940419aaa008c036802f0082013c04980bf0f2a087205fc795058a18fc186847105e202fc22b88ca817f13bc33c80cf01be191c23486a106220ddc0ea850306ae0ac415a823b06ea192c7d181dc809f01040368023005e0b1402780bf043a0adc22184bb040a03fc07e421d858a06ae31f808b8af6022c5c840bf8c7e13743fd84a1061a11c422482f0809f00bc323866503d20ae43ac89a9017e06cc1cd81ab0d0234b411d8c73048a013a0d9c66503d20ae410f8059153502fe33281e90572191c017867909de2bdc10f821d00b217dc35b404180821ea4049c0cf0c990106011806d005e01041cd87a9005e0b1431f82a10f5e3c3410289a10cca07a405f82b510c23ecc19a80b503561a1c7a480930b9e1a620d5c759045102fe0f48c730686013a020c7a900da008c323802f0cca07a415c80410d0213bc08580bf056a1d6410f814780b227aa085c4bb1179010633281e9057200bc3238219008202fc33d86890b9a09242a185ad0ad902fe162863f0f5e1d9c4d08517086e24f44cf81bf1d523bfc45a8b9516ce2a246c28b84808319943238679088a34e42e685430c720ad418e84150b55008e020802301b613f4323807702d6172c34483d5087e3e1c82540238082008c0e281cd1e121ffc05f87a901f7172414c8f84817f036c27e81cd038a276c1bb8cd306ae3c2479d86470cca07a46db857507fa09ac4bd841f0621008e3f8804100da02fc01187a90b920a6413784fd0c8e1b9c5ed80db0eba3f44204821a80473d7c4d0851701b613f4323866503d210d4011821b078a1a2412f826906b60d945648ab3152e2b6c13c8abe817f010406d84fd0ff60a842228f3b0d42407c05f834305d61ea42e482990d5209bc1888b191fa2107c13b40bf888a407c06d87fb0cf213f432381e9086a086c1a1868905d2042c134816c81172dfc5878b63084a1cb2020c06d0082022c0d58d55005e3f3c06d8f5f01f626840a380be8357355422c82f0828f06d406d8d550c7e0c2466887af067a1de43b3852b1e420ebc0a38cef009a1d6425087a90b8e134a0a3c1b5005e0d940d38f2718e6068c364814681f706d40178fcf0c7e0a8457b839106ca069c332818d04cd022e06d804112923554036802f1f9e3d7c24781b3135a022c28b89a108b20bc40d5863301f63c220d5c0db12923d7c1c5897f094218fc7b6899f037e0e5475140bf9aaa15ec22c8b7e8117036c4a4848f135a35543238679088a122405f89eb01161ea2020cd5500da00bc7e780db0c7e24f402081b506121ebc19e852b005e1d9c0368d5509163d7c4d080db09fa05fc09084d5157d01066aa806d05262b2402086370c6618bc21c8f5f09fa191c017863f1f9e2684161825303563c2402c822305da0a2c2fb85c103fa0c041d782251e420ef44e142c3805e3f3c02083a11e12016410f81e919a21de47af80db0586013422bc4a1089315ec24942c381b61194224404181b63d7c27e802f12fe292c3ff8fcf13420b0c250863f1ede060c0b6804100f90a4e036829301b61fec26282c38af6115c5c8429381b61fec2628f5f088a407c1508365094200bc0368497133e185416182a90aaa299c52d82930f0d125e06d87fb098a3d7c222802f1f9e128427e899f19a226bc3bc853d08ae124e5878c5317e10bae175821e836701b40d9893c815f18dc057448f81b601641b88a12874307941a18906836713143ff89c50c6618dc07dc1e5120e0d0c0d582f28117036c1508371129226b405f80f303ca11640458627074208f40d940bf81f602fa175c10d05d1022e06d82a106e2111433c89490c8e)))) (q (q (q (ReplayFast.packedGroup 6 0x2dcc599842b09520baa1b8c811065a18fc173809b16490d3e1a7863f05ce355450f434f9aaa28b20dec329065a1da46688d8516e5015e07f835b028613c41e380570c661e642088a4f037903fe1ad85c30cee0ca419680ab08ea146405b8543069e13c41e3884701fe173c31086290c6e11143478f83084609da1a7c50906de1de41a7436f865a02ac3b48cd11b0a2de21b0c5d3119d0d6e1968509085612a41ae8521066e1de4668801714050d3e2158772865312a40cc432780362714105406780ce061c0a8403989ee00e218ec01711bd0c6600b8d4a8623005c7df40118bce0042064c01701910c3e1058c78815712ac055430b802e3122183ccb709063d544e6430191c6005c4ca89f285e3005c17a8a3e85df174c13b41d583aa247a176cf3306f50bae64c85070f050ba627b89fa85570aac0348fba838f00340e341ab83562612167c67b0f450a2600b864e83ab075451941e5802e28cc00b8985002e079205fc5e71b7d02864fb80bf13dd026e32a85090876128c3208db3035a2f34186861d202e05cc04d846d0512028424242c9802e2672163c63f1e410b162ef866e858723542c9848c819713cc06542b98636090211ec5b304790ade68985368567191465140cb826a032a05bc017124e02dc01789028563005c1a242a1888224c212cc63f04b10a4e2838c6b061e1872148c36b1849028e00b80a2851f19542e98d3a851700bc7f28c4a84ff005c74641ab90de030c50a4171835605c213bc5090c323642137c017070a2aca136c0170b3909a651f858f1461099e209841f0a6909265878cbb162506f62e1886a8373161412481b9037a245a124c8ff037225b207dc0fb193621a2123c4410a161b4a122c4c1059d08fe00b873880f301e457442338cf611e2117c2530479076600b89268347068c0ec802f190d015e27885c300ae0aca10fc43b094a3fba10ec64306620c22108c53f06a90796017859311a507560df81bb130a00bc46941cd83221bca0e1c3e707d106ae4478290834f00bc0f6873480930d9c0244037806e395401b8bad1c35051e0d28146833f2bd4440419d8a1212a449540b1816234c44c541998a1210ac09741958b361a5209ec4f1078e0c72095c4a917ad005e0368f77002e2b42020c4af0a1231a402085bd0f8e1d84275842d1b22411c3aa877b0bba281429180c3025504be29089e5197504a658c8406802f164c00b8f7700da23b2085ccd10f8103f63e4904681f7326c42c40ed8c8a2142058c329133d01c62a4813101f21ff40388718812713f40728145149500e62e183c1085e21aa015c6a506ee08b200bc01700721014017806d1f9e00ac0368039080a217200bc03901da00ac09780390126005c015c5c9053204f200bc0fd056a024c0cc8861066a19940f482b900722d442028017005e01b431f80b102520fc4217810b0f6a1d5c0158885137500ae31f87b50eae172c27b802b0fb6030c0ca836501f610041d78606832b118413f8439058d04a60368017007210144308335016200bc0ca8039080a01b400b813f06e60ad433281e90572218419a80b103323ecc31f83090f6a0cf43ab8129033e06d4164821f04fe01640828c81185e2632094c543031e105457d410b83220f2c35140b18c7e2d1458f8655176e173c2e98dbf1685024e01c8b51080a005c017806d016204a4085813f033a024c0cac9bb1356129480640938c7e0c243da8093067a1c8c3ab84ad14d60b240ca419d8c7e26c44a88b43061206fc4da419588c2395c21d89e681fb03b407e82990b9200e409ec4330c0903f607e812f861600e207ec0ed01fa172414c85e50bfd03f601c8b51080a005c017806d01fa00b4202858b13ba04f45b340fd880a210a076c06d002e00e407e812f080a03b209ec655094a0aa4123412f880a2d440858aa5156610ec2528913152d042e2f2887081fb00e420287a9016301b400b803916a2162c2028843005e18fc07d8b6708fa12940ca40af815e245c195898a815f0cbc1948928804710dc1b984c9004500e6036802f015e02c47bb8fcf053200e4076c57b15ad02be2bd80fd06d601b40858f7701da00bc5c880af13b1042e085836b01f9042e00b80fd1eee00bc0368f830c7e024c18689cd18d226ea07ec0171eee01b455240fb86d62d1206ac43b0cb20c1a05fc4af0ca63222058cf7700da2172057c4af012718fc44682c9032901262128f4c808312bc21d8a16804704fc7c1812d1dd5005e01184c300822f1c02489c5137e005c0f284870532071405f821b021e3322024c023008201242e4808b853210cc25886008093008c02084c30c8e0bbc02481e503d2024c314862f0c6e3c2447d80590115024e01180410092130c27a8cc90386022c10b810f117232b2045c43318990126261802f0092022c04989230736087a049c4c309ea2ac4081845c8117130c27a810f08b9012601784c309ea3324117844707362d6c1bb404180460104024840506c21ea2024c02300820c2c27a84c3120207a402480df021602bc0e18afa809313d426181e9025d0106011830b0082037c0f486650c8e0a7c3e881051e260ba47fa824d08f501062028041089a1ea2020c4050f52332422384c309ea08bc0f4802f06ee0e6c02c823e8047010407e8f770092024c045813d0f2a033c06f8023005e01b405889a11a2a) (ReplayFast.packedGroup 6 0x141c415400b810e001c03984171e6e1914031805d181a2b94531806b0c72017403180611bc6107c20d8b9901062042003c2b300e6017403180cb00c2378c11a8087019e140c00381570822200c7038429102d001e02e806315ca19ec0a183bf057a057c0ad800b1b92001c042806300ba24bc2088e091c0e0dcc28f8dfc819f032c031805d00e6382c0308de3046208d457282b91bea19ec0a383bf019e1a447068ccf0bd1051e065806300ba01cc70580611bc608c411a8ae5057237d40ad81471b91033e0438295019e2032065cf67010e005c1a28321082e0f440aa88270195058602e80611bd637a43488ddc828f018c02e86911c1a104c703851d101903b670686911c15032e40681471005021e039805f00ba018404381350f762b946d88231152a035c1e48020810f19e4076867909e60efc40b80cb1019020e37880871bad01ce039856f00ee020c2e486d91d22200c407805f00c601740b08833153a064e384836d10010586405805f00c601743ba876d069a05761f0836d1009020e03b8083102e2034031805d02ba1d243898802819f018c067881d0e76208a041c80d102e01dc04180cb80be018440187f70e360c4c3a487e720423de418a87f28107032c041880282bb202c3b3805f00c61dd2067c05f00c6017438980cf0e922c6c41b415780be207c41d883d050e20ca0a3c81700c6017438980cf0e921d9c41040fd89a203f2054cf9d082a197c63d849e810f005c7834083819e2052039c15d02c219143c081930d1209ac0f880008013191402f806300c213e40398d8f032620d4004826b04ca0814730815d1b1e064c0f540098c8a363c0c98851001235f456281cd158a1054448805d00c21eac206871f1bbd0026263820515ca018c02e8d8f032620d41318dd104be37b427c8e090152382c299853102ae104c2078e0108ee00246eb8fd10fa6051a004c06300ba38040418085010e07dc378800881530174031820515ca363c0c9883504c6374412f8ded048614640a182151bea081c05481911b9108563228731067e0c6c3308a3a840b105c38a41eb83e2051a0e6c4df0e29069e6ec8e130abe380a0c9c05d00c219ec2b781931fe230020c9c56f024e19ec7e482410ade3e840318061189e338c2dd841719d501ce031805d00c201cc2b781db1802338c7e4840d082e305a039c645028e00bc41a8193039a170c40782d1098e08540f583f307f63edc1ff8073034e310466041eb89f205b41458ac507da07aa0e6c4c7028e20d402f80610f3a0dcc0e68035040a069c2708e651cbe0e946b441cd83260732102c4f902b222ea0f5c05d00c235746f383a51bbd071e00c89b8834f017c0318e790daa35aa0c9c0d9028d063e7da856e828f000441a40df80ba156c2ae8e050b662242067c06300ba0184389878b0b4d031615781a6806f30dc61485f1187d00ae01485cb1792274c25b802b07de0f942668415056d00ae00b80290f6e1b6a014cf5f005603840cf8bed051200dc185824d061a1084212836907ba0ebc01484ef0dc100a601580e1006e09347af80cf01be12ec062857b028e00a40ec4147831e18d40c040c586160a242128bed033e00340e3830d15a210841b483dc8053198c7af80170886191c1a0802905da08ac3438147057e12e201bc02b01c20a245f680171ebe067c06f864713a613d42bc836512de0d5c2b2803705920c342108581084e07640e386630cee063c3bf4037802e191c57088e880572f240f58f5f088612ec26e82050432031435086870326047c08c803b016a00ac58c835706a20b6c208841f1f1e07f400680370532180216dc49519fa18ac0fc827783b215ec126c455063227520c9cbc91ebe064a0f5cf5f03d63d7c4af41eba22208120cfcd150b1e067a0ebc299047d00de21b812d006e22d444988a51166293445041bd83de03a201fc1a1007d03fe32c865b11a103161938f3a815712940d640a5805e0c7204dc4fd0f623db40c184a102da013403283e280eb29b4062825a80cf011c12640578202006c00a8908806717246e64031865a142402b803109522fd2018c32d00ae10a404d85d70a3211d432a850900ea02ac28b8411099600c40c38185082e106c6998d2500c601441a58462806311d428c80ab0a2e132c02b84110c160cb4214809b0bae195428480750a4a1de43bd877709ca139c2758f0d082e106c38d8697006634cc692833b00a20d2c1dd874300623f7c36780670952029424240ab80ae0f4c21485190a1217ac65a409b895209da03ac5d30c3a01d4208841f1a8d01d66a984131a85015e19685090caa026c07f80570ba6075c31f861c80af01d402b81bc813701d402b832d01560dbc3e08b41173e026c5c140ff9d3a03fa0decacd1576026e31f82e680eb03fc02b835b065a02ac0a182ff0a12195416d81bd0c7e405c30e80c7066a174c04d8e9d147a01d400a81ea81370cb402b81bd0c7e031c28486550c3a174c40a809b1545075e28486550ba618743208a9e837b015c21584a905de0d7419b8017145d03fe07f8329065a02ac05b80570a1219540de863f0c3a031c2e98d55146906f65cb842b09520bba07fc3291022015c19685090caa03fc5998361172d03fe2f5832d0a12195431f861d018e026c0eb405781fe015c0de801106b506f61948509037a1f04019834f06e2)) (q (ReplayFast.packedGroup 6 0x4fa07bcca90496337a076cca70496337206fc1b91965037632288ee819f187c341841318c1033616e9002816b19140248649089e23fc462887d002e02d41b5849104e607bc48288bf037214fc1978354817702d430f8c750175032e322893c817b162c16440bb8c92191416486450c92162c12640b9889e06e205ac6450c9209da054c3ab1a3502863c78087887a1f62042c2bb02dd01e61ec8078810705a482b816c80eb2a7c05c8075005e012446e40759eaa09fa033c647034a019c655822c800300047f140138002004a039cb61011d01ae7b980b680c301844e381c91dd901860e88a708093012417c80610b262b42030c59300c1018e162834080c33d542c38aca80bb062403a872680930174500804880bb005c02e859314490176024805d00be005c4f689f51eaa0dac7ac80a080bb0124335805d002e3d542c38982809307d403082fb00910186051858f03c9017e4bc8f8080bb01247aa82f5002e164c2c38a2c809703f435c4049802e0bd42c98a3280830004020403d9382217a018c2630345002e04e82f111d50026126836b04fd001e320831e8003000400b80070fe61f9c17c802f0f9d001e000801705ee1fca000c001000e002c50c881a800f000403587e6800300043f98049000e1f54199805f00ba018400486ef0dd203c48108abd0fee00f40c440098092001c3ea833300be0174018880d134e002440d4031903600043f98049000e1f54199805f00ba01840a980c11eca1fdc84d8cf909a21f2482380308003206c0258001001600bc3e78f55102215f440740019036012400387d50666017c02e8405101a012c0a980c102a2060c1228001098a1fec08c811f0a2e38ac05a88631b79012e37487670dde0ed4376875708e6012440d8405101a001c3ea833300be018c3ba80831016205403587e700961bbc0788049000e1f54199805d00c200f43d3406b8dde03c400387d500ba0184039404b8182206c202880d0c8a1fe415680dd019a201407c8a05165e201a01ec1b504ad002e000805f00ba1f343f3873d100900260d881f8800f001c40680090016012c035805f00c601744078193007901ae40d864500be018c02e84db0eda0d343c084f502ba203a025c5c5103600040c78cff1005002e02f806300161e4c23780090e12136c01ec81b100a0c0c40340098012202a005c81b00c6018440a804b0015001e00087cd0012000402f8063007a0cb419887f710161f9c15787750eda0ed403588150e52060419a8f63000e1fca01ec03d0012017c03187e71016190c78f8774807b002440d805f00c6017440587750ee211cc0a980c11ec63d943f981250fed00c67ac88068013206c3228001001202143e6803d102e021c2788203078e1fdc1968031100e112c5228baf0f3204f446380bb0a06006c00a88050b22190440885d50ca61872043c03d102e021400087cd10061c6c1a6821d0fce00bc3e7858d101d00f600087cd0012171440d86451a7203dc4028803007a1fdc196880f00c6017461c403d9036191400480f71006171469c880500021f3402f806300ba1744407881106da14f43eb8c050fce06d401e40858012171440d8001031e3c2c406406b8e2e203a004c0090092018c03087f7102a0cb43f6880e809300043e640098012206c3228001031e017c031805d00c21f3440a88030e6e205c1df85c91a7213b4402880d0fae1f9c1578049100e197c22586390a7610943c8400989e2206c000818f0e21000640d80090001001e02f80630eea41b465e400180d6191400b800710161bdc000866c800f001c3ea806b1ece017c031805d00c21f9c000887b100a1c243b680f100e72094407406b802e01ac003805f00c61f543fb880d0fe60cac19b90410e5e134423787c90eea3da40a4880b0a0626cc403406b882e1fdc039806b002e01841a087f3066e3af2041c06300c216a4304831e80e73d644068509100d01ae003822f00d6001c0428007047a16bc039840d0bfa203402e8e110856205a039c40d0b5e001c11e85fd00e616d4003806b03b619144068239035e31ec31c865f0cba020c2ea881080e701ac02e8007101a01cc0438f551022105406f4087800e02162d781db0c8a2baa041c509106101ce11e8f1b1bb605642068e850a3a3aca035c00700d608f4003806b045e01ac003805f0b5e01cc740840d1cfe17f414f80831cd501ce206807300be005c1a087f30fee0cdc737407380d616d42d7880d00e617f440b40738852200c28386f5101501ae02f80611cce10642068e6300d6191440680731afa15bc02f80610a3a393400086ca80e7018402f8e691afa001c017807311160a8c7318e5b010717c440b4073805e170414d406b80c2017c734806b10761a442ec8e5d10223e4c1a0406b80be01846be8007081a398c2b786450a3a39340b281630d9600041f9807d02fe071a005cf551021001e043800700e601ac005805d00c601846f18ae50282006c12080bd14c63e746d58e0b181a19141a18df5010610742d88e010c72120432f88068107018c02e80ec80d7002c003808700e6191402e8419082a0d0c06580851f3a048c5318c7b0cee16d431c80a90cc2197403588111e0e020c0d340cb800e0d0c039800b02c10216005807300be01746b34083900e01743488e05090236b2035c05d1bf637cc6d48481105a) (ReplayFast.packedGroup 6 0x92002c0190026000c30f861b0c8a1a0c002893b0ada17fc3d44005801a00141cc8ca8804b00141cc8d16801b004c00c80030c8e1a0c01d837306f2290463b8275001a01b406540058026000c34185ff000a006408680130032000c30f861b0c8a19246a88cfb0f5217bc2b5856d007e24ec68e8cb30aa609b2002c00500260f7c00186830bfe0092002c41b0026000c34185ff000a186c30f86450f52103c2b540058026006400186450d0619243008051000a11d40898027006e0b22028c0510026000c34186010c361a1430f86230c42354467d84990a62353469f8d2b0be20a5420a835e80a3004c1be8c6307be01446a88c5d1a9a12042ac8aac80a30df4631800580321a143228647000a1322009c6450c9209342c7805500260644342826680271914324864704fe006411f80590c36188402d867300260454084849b04de12946958c5d0902107c6a640138c8e19243228b170c8e006432486450006015411f805900b60de41a4820b01d619cc00b827f049a002428c8c29184230c404c805113fa267c44482a700de128425f810d011209bc60d81c1036e03bc6288323002501be1cc8c3a80b7015432286490c8e09fc00c80090d0a016c58b8c2f0226107c299405b80320454087805a80ab191c3228055099203d400c40558c8a191c44f86450c9201542c7824c80ab0154004806f1a3a401c5158d3f072a34aa037c6450c8e1924004824d1a3a162c1b982c907f206f202ac003003201bc02c861f0c36191432386830c92304c02a8275127600241268d1d0af619cc2b880b680ab000c67d80551966093c06540558c8e192402a83791a3a0e7c2098d3e80df012400c80030c8a191c34186491f6e3fdc2278275151a037a01fc0190c8e3ea200cc03f0032000c3418a8e80b7347461784a50a2500fe00c800301d1006602d803f0006086c323806f00e62f7400c8be7178a0d441ca8bde80e7006408c806f80320eac054801907560494323803f00b6000c1a88bc50435016e3228490807f191401f857f0006016c111406d8c8a19240d98ad080b7005c0d0803f00063042029c58f08f900fe00c8003007e2f541d58cf6807f006401f80530bde17cc6a485670249014e01f8019041e191c08d839d0756349c68d86730ace0dcc51580471a920f4c6078053195d00fe00c864717ce17cc01f81f502360e545ee8bdf06e628ac339856707a62efc0238bef1796014e13e806e807f00645f385f300061a14341864911d6081c5e581a1153200fc0e9804708162efc1388bdd03da0f6c03680dc80330064001864504461242012c6450f51006600c86490c8a08fa00cc413002e00640d080ed03e5006600182208013191432386490011000e001841d019e02d40018025083a085c5ef839508262f9a001c6450006023c001864700322b6410b80530246005c47b82968033000c32286830032039c3d44019800601cc32287a9041207bc05b858f12cd000e012861f0c36191434186490ada0f7c20a81fd00a6000c248800d03de074c0dc8bca8007016c00c800280a71a0c30f841503fa009434286450c8e085c1098bef179600340298cc506e604fc5ee4053801a009420a8be30c8a28ac12e8bdd17a2154c2cf8b9e804b009434184150d0a014c6628a2b081e1002029c64706e60094029840f075602a608d8d1a81033ad44a3402580920204323837307a601cc1d5839d1a4e0fe40128c088103014c09140738176187c30d86470c92090c039805503a6066c5e28213209a0e2c09140738486020403980a9081e03dc07e90070247048c2718bde82470e3c1ce8bdc81fb30241ce8bbe81ef187c30d8645042e103c2b887a90c8a19242fc820903b102a6039808104861a1434180a901ee048c10b803501fa332c30f861b0c8a192469385710aba0762091c0f7010202a4121812317ce04961ce8d2681ef020403980a9048603dc42481238d0a1a0c20a8a2b080201fc20d80bb0c8a191c45484c9075903de3428683006a03dc07ec4151456100207bc217019f187c30d86450c9215c413b40a98d0a191c3418c0f073e301c1b98cc5080e30241a9839706f200ec5df40738102090c06786450c9212440548073001a06e45fd8caf1f6e1faa067c645019e12442fc80ed881e0f7a067c645011d020612186450102033c207829d0bf20f7c04740cf848603b404080a98c3e186c3228491011e2dac61a904c810303b403282430d0a191c34180f70102033c662837301fa046c0548bdc82370e9c08cc39f17cd03f632386850d06019412180ed01ee02040678cc506e6105432280fd04861a1432286470c92346c68c83a907ae347408d8113071a224c1558c2e819f1a1432386831a4e0e7c1d58d1702322f7a040c0bb0c3e186c3228647081e033c68b83a707462f7c6958217099215c43d4845b010103de1ce80650d0a191c341838f072a03dc68d8be702330dcc10588f7007604a207bc399071e0df403280bb0d0a187c30d86450c8e19240678bdd194e347410b84c9022614bc2b88cc3185e05b4645855d029a2152067c64711ee033c11d40ed80ca1a1430f861b0c8a191c34180ed06e6082c66280f7073a23dc08c8f8f042e00ec2b8830f16321ea40068407016e17e4104411997a2092c5e540ed80ca1a1434180ed023233141c780f68233191432380fd871a))) (q (q (ReplayFast.packedGroup 6 0x62c0908087001603e4024810d00e6047c023811900e205f2023c53f050e174c1d98157201e0402005c0870242062c31f8017008e1f8400581190a7e01cc08c8507004e195c153806d149a174c7f5875b0f82049c3b48f5f1fb604f2036c12307661b4c0d3843d029a3d7c076400b810e011c0c580bf02fa02dc03885770015011e00b80870262048416c80bd00da141c08c8027032e1f043b48fdb210e04e402341978a0e3fac0a04087824201b409282b1031619ec0a18197023214fc09c876b0eda0ed45de82250e4e07743f08077056a05940438ba0832f141c15885d10d7a34a405b83af0b9e194c680877482730ecc3ba8d0d1faa0524080cf5f153900260e584170011036e2e98140816b0c9436281e0808f049c7af813c808b0dac0c54019844a00647cb403b8ba6048a00ac18b0b1605040238017016a005401d804501b610cc080819681b70754208840f01b502d60ea8133081e2e1c2188017008e3f04017842306ca104405a80b1068e062c5f68f3b0d422c6415f8139126602bc38381190a7e00bc0ec863b06a902d6218841103aa04cc2078b87008e3f04211818b005e0d9479d86a1163224cc057819f023218fc18480b503b102be0d880ae816b0cf405a404782660754206804703d2076a023c13303ca1aa40ea8933008e10cc129404783ca00ec0ea8133081e24cc08c86a9008e00bc0f686290c6615ac2fc822283cb04cc01781d503b607a40f38f0903d6189431581e506a624cc08c807704761cd40f6c18b09fa14fc3f080f7135e03f20f5c1d5081e079420983570ad50796218837683b7103c63881d483b314fc07d8355061202041a68f2a83af084408c41d59432073a0e9c0e703620b8a0e7c0b70af6062a0e6c3af126602da004c2d70011072e142800883930f1c00441c7879a00220e2c3cf0011070e1e18008826f04dc0044135826a00220dec451001106e62298008836713cc00441b189de00220d7c4ed001106ae2258008834f19541234063805e018a0d2c02f11d501de04c8076834333440c5415385620ce2041cd910d2626dc2818507010501966058a4711ad013e2e482b10c860cc418f847f08e60b0400b823f0532019409082fd054a013c16640658662054c5d08065054e356413a419b8f6a1c8c0c9c2cd037e062a0c7c58b031505be09185091b222d040b785cf1b7e04620c6c02f0267012407a40f785520a9c07b4081825206fc04040f38092043206dc443097633f205ac119031601bc09285c906d229ac0da81d704e901de15e818d00ee3d7c27e8bed0162005c41480b3047e0c2c06d80b50d5207146b9816b01e604cc004418d9ebe2fb400b818d01622e840a18147018e02920c6cf5f031604940a180a502320da413c8c6d001101f63e08696804f009c03e4035804e00d20c5c02715a1006601380188303009c0d5400b804e002a0bfc02703a902de01380b682df009c12440b1804e02c20b6c0271a61008e013802282cb009c55240fb804e03ea0b1c0271081058601381ce80f7009c03d415f804e072a096c027025904fe013813e81a3009c068415d804e3702016c0270059056e0138b1682b3009c7e74157804e295a0aac02719c105460138818829b009c5b34149804e2d5a0a3c02714a1050e0138ac88283009c56e413d804e2ba209dc027141104a601389aa824f009c5784125804e2a5a091c0271625047e0138b028237009c4c24119804e2b6a087c0271429043601388f88213009c4bb40fd804e24f207cc027172903de01389e881eb009c47640ef804e234a076c027168903ae43b836b037e395a074c7c30011039e2228008817b03e40be406f89f601ba05ac4ff00ee05ac2e5803f024e41f2057c283001102266428008810718b4004407d947e28f45268a08806b0b041888035002e2b4405e80990b920a646dd87b680b318341aa403580b20b0456880350942130c25f818b1c4a09fc137836b043e21e4144827b001100d61608e2500fa0644379811f006a0224179407d81b609fc03e8009102609bc252821f031609ec144407d81b609fc060863f0f6a1d5c14840598582005c3a3827f015e064427c8ad113460d0403e836b00b219fc05a84bf010502d6160806b0179020e137843b0942244c1444059807e01643db88871a0901f600b83410e8e064427c85390a6601f405a803f00b224341f587b680fb064427c80e70a1e020c48683fb01ae01f2073c27f04de12941b58b091d99037e79091010c3902960528f55155615ec55640a5814a09ba001c0030465037600181c2819f000c3c040cb80061942064c00317fd02ee00188fa816b000c49040a980062bca051c003169902660018c548113000c5b740738006328a037c00313f501b60018c9e80d7000c37e405b8006357a02cc003164d01560018bda80a3000c48840418006308a01fc0030d1100de2788008804f163c3358455005e028a012c00313ad00662e785d500d5002600c80091402032200dc0030cf61bf200cc019143201d400c8f5515722ad4404800913263d640208aa680330024064401380060ba2006c36d12360e1a004c02f00922382002c54b003608dc042818d0275000e0098019000619143238683000a1804004800d007619cc1ef87a8801b004c0018683000a180432286491a36347c67885f10591001620780050012) (ReplayFast.packedGroup 6 0x5042e9801b002a062c29f863f001220a464a802f0fc2067c513821d0f5e1ed4461861d076a3c341d7850300ca009431b8047015d006e0a0801b031600240cf802f0b1a03d200dc0170282062c08c853f0c7e002412182ff06121ebc3da831f076a1ab478687230eae11cc2e98c0b1186089400d87e1144e163403a802501860b340e081b7003a0cd40f081210502053c3eb8173011a054404f80910be9007631f8bb70c1e33d200dc02f055e019432b8098801b000c00e802300360032015c2a7058203ec32187b501fa056c3918be8801b062c00b801f058203ec00a812500560604087817f06da0034016c61506a900ae15382c101f603f40ad8075037e00361b682cd1cea1c94235800c8047005400f82c101f6005c0118181021e190c0c5817f061a1ed4235872301d63392011c01f058200540ad80fd003e0a9c011401d831e007c00b801502c60b0407d86430f6a1c8c00e40298c860b0407d87b50e460054153815b0325009630a82a50c220192011c643058203ec0cd401f831a1f8200ac4bb0606062c2218023005e00541b2836916fa0a2200ac303003e008c01781590316162c00b801504d205fc01481d6802b008c017801f0606073c331818b0b16005c2218025023223c400a84fb18860d8c3fa80c11d82059c4c385cf003a00b432b8721066e2f9200ac023005e110c00f8303039e198c33b80670316162c7af807f005202740918053021222ac1468069002a374c1d48dd480530c0c0e7854318e9009600f830301fa0c0c0c5853f003e008c017815906aa06fc3f04023860604ca00fc303003e00a41b18061047d007e18181cf0cc6007c4e283891a45007e1818028803b05640c58053013a3ca4134400b816200240ac4003810600240c5800b012a000c00e803b2002056400f80230616039431f87b509d214ac28380e509fa0c34238879702422d240a2818317760132011c0e50316056431f81bf01020c1c28384250135007e004900102b2007401d800b04a6020c0c58075016a008c00f8355037e009405c401f8c7e007a011c075012a062c1b68124803f0c342378076803b000c00e80e30f7d00760048159003a002c12985c10d0e000c04a818b0c7e008c0ab808504de0cd4220879702422d2417e81830c6e0ad404987e1003e3512011c009003a002c12985c10d0e000c04a818b0c7e04d40158b4903060c2c00fc15904de14246d987b102f210a403c401d8012002c1298687003a04d40d581c703950076800800b012a002412985c11ebe062c096863f02b20c34238830b113e3e42001c00b012a0024129818b0cf6073c2a1900102b201642e080410006028c02d88f10872059409f887f095e0572001c0090016094c00183b1066a400402c85c1012a062c31f80850056008a001c0410012002c129900102b2073c0c5863f0cf6007c00e80a9014200ac784815700060c34237826f0efa04847f640a18cf601040e780a90012002c12980590b820254011404180b21a1c004800b04a63b0405081350081028631b90010012002c02c868702b20254041818b0c7e1ed4186875708de02f405086131ebe056431f81570f2e33bc0908f6a817b0a24185827f176210f4088838680b3002480081590016094c0e78543012a020c0c5863f00760c342378289047e21ec03a8025016a0db40df8059052502d6005814281430a944d787e081330124077409580e6002e800800a810f175405b408582b2353c1374083801203f203bc53b0c1a0a4a012c03b00a200bc741843d060e141c012809d025210a40048253002e046c32b8077025e32e45fe80b70eee0ebc2a18f0d03fa173c0414077805e3f12012c009031600bc741803b087a0094094802f060e3a0c0ac84af122500ee33d803a808306f40e281ca807706cc01f402b89fa04d407381cb010a024c0e280d2804f04941d984411742050c153865b0a0a1b4a009c53f0c7e1ed43f683b302760a84093400985620024020801308722faa009c009008200ac01381350242062c01d81dd054a0ad4414801300ee032c08c40778c7e14fc286876b1e22049201dc0090056009c09a81210cf602640c58225046a046429f801300761e4c1da846f0f8a3c44093828f02450106013813500821ccc08c8077031614fc01381350242002433d809902ca036c22f900f024a0ebc217809480ef10f40b2404180820022038c7d9027501b63ec8ba0808f20a428684410149009e0048191004d00ee2d28bbd0075009e00484f902d200240138041855e002a013c009064a09847a2800b806a1f82004c00b036604d4020802705fa18dc0044027804e002c0d981350cf60cd4023823104ca0c5c0b58fed00e2072c0de81b900d901c608c83af04aa02dc33280c9082e03a4036c0d70041011e09a80b4804f002c0d980ce8017002c02380730016062c33d8119004e0ac4652807700da0ecc092406d994a1f840f0822502f614fc3868ba1014201d2013c14100e6002c0c5806d0232174c013811f0766350428a88c302921e3c7af84e90eae058454e8c9d184a06d406082cb0fa61f82013c1190ba6062c29f863f0a0e293403881271ebe04f421e8027044a2b1c26c8c830275009e28385eb03c20c9419a82a5056a2eac32b802680e329342f584410caa05bc3e0878d0f420944605406d8016011e1c9879e8017)) (q (ReplayFast.packedGroup 6 0xb0a005c6b50001001601782af1e8a3f9400280010f7e19d4083800a800b000400680110cf600547ba80dd041a0abc7a287bf0086003480080171dda16fc0028176802b00341fb83f5059d003e7ac8000801b00047ac8001001a005c3df800f0016044c33a400f8f7e041c007400b802e031400a8019072a35c40058d648033004400b80c51ade002c6b140158022005c062839d07563ac4724800b85be002a009ca01000100360008a01055e3d143df8043002e10dc39a800d00623e12008c0011eb200041578f450f7e010c00b80c5005e004432e841d081e3f9416282010c061eb40d240118cf602ec20e86af0d6d003e3df810502061afa006c2af1e8a005c031805c8017012400b802f1191001e33a8000800719540ce4001831600042c581408003000c2e4818b0c7e001c00a80a500160494006800100f604ac0a1818d011608fa006c007000628dc0018001001604940038015014a050c0fd842500460d72001c18b000e0054052863f001a000c0a380d1001e050c0638026801f0084006c0fd0316002c092863f144e057c006802f01ea09640a08369002500360c5800b024a003407e815f0fc2062c0df8007144e002c092863f0352089400e818b0c7e1ebc3b38007002a029431b80e71a9e142c01581e30ef900360af8007002a029431f812b0285002e008818b0c7e001c00a800f001600340c6819f014a07ec00d400d800e13ec073800d004a006400b81891216068c3374019801e001c006802502be062c31f86ab0ec2002c3f0830b000e003401280e7001613ec008818b002a03f405281fb0a122b4c3a289ae801b007c160800f00f6002c0c58007002a005c41480b30019002e00780070052000401680350016105400c4035801e00a4000802a805b003c01480010836006600c81468057062c31f8007002a029451382e7028d00a60c6818b01fa001c0078015002e20a43f08039037e001c0af863f003a0464003801504de130c0af84fb01ce142c7f482c90b8e0ee2010c7df000d003e00780070e021f8200dc7b509d60b92007c0350006051c0038015014a05b40a1801b01fa008c0c582a90caa012c00781ce8037000c00384fb0022172c00b80b30682341c01f4011803e001c0088003002e02cc00a818b058205b401a826f0616042c823400f8c7e089c6b9800f02310046003818d03160df400c8147004a03f43f0801b01ce06c40df801504de067c31f87b50e4600741858509004226bc166853d0a7e030405b811903a600442508bf3051100860c5863f031a067c00b87e10f6a185430b806c803b18fc3da87230986332449180c106ca00b4166401b800e00540c6826f0a1611041be8019028e009407e819f002e20a40c58a2717420a9c0df863f06121ed4163861d0f2e037c78e80f10e460ebc2e781190a760b340ff814b06b100660038015031a09bc00b82ff016600644aa8a268033005c17f83410166001c00a818d04de067c414818b001a130c00c850301121b7c0b84019800e005c0598015105201f40c6819f03410036003801504de18fc7dc830a8017039c05740078042050400b8007003e055403a82c102b6002c07e8ba1015600a4052400b803e005c5d08007144e0554321800b063e13442e28001028e006467c400b8232001c0b28a270ba600743f0819f0016008c0038021033e056c00d800d0156029200ec02f1929002e0618641061a11ac00e818a800f005c001801f058209fc010801f0582002c07b8147016600dc3218141174203f432b8ba90232001c09286570056021c5db40078c86001c45b8bb709a20d342e785d50d7202dc112854303fe062c1d7836d0bd900de0598021028e007c160800b0c8605045d08657000e2edc26885cf0ba6175435c8119108a02da015c6570f5e2edc81085cf0ba600ac67c400f8b8607242a1800f05a6173c112819480570464112890e8043062c0c687e10056051c0588021107e1aac3d787c12042005c059823f0d72089401b83551392075a01bc18b036a06fc48e80fc805706343f080010316000c0158027802e2e82011c017016500860228164802706ec2be81df039a075a004c0cd208d000600d81530026008c0128027005e03cc1588ca5026e1c9c11882af031604642e480090076000406082d5036a09840e88021006e01d4052803d024900060c5853f0c7e01d40528f7f0caa142421d8a0513c61d4c50387cb0ebe0c140c281870bb6121417080a7000100ee1588ca5026e0abc0d5803b005e0abc33d805b011d00ee0e88f44801300245134037806e10c40e18406804f006c0098023004a0c2c0048a270012062c3f080270c7e067c3da8757076e01d2013c4af04fd009600d80130046062c31f8009002a039c0d880250fc2067c03781430512289c052804f01820b8c2508bd6804b038400d82b10e4e08c40098ca5026e0abc0ba81b101ce054c11482d51632096c66d80ae804706bc02a4013802e063400981210316054c08c801b001219ec3f0819f004600940358d450a0e025c13f40258a7e18fc3da8025087a09fa012ce9f00e1008e3f0818b02a6046429f801b0c7e19ec00a88e900de009c052401382a60464158818b001232940bd81e10fc2067c1128023002a01bc00940238012062c1588ca5033e18fc3da875702b60a4413f401b802e0d1419c80170232) (q (ReplayFast.packedGroup 4 0x2c00c8acb06d61e12005c50903320dfc6478ace80132b0c2bd8ac08007003c002800700020034009800b00121284052800300222b0c56089f30a7a0dac15380d48023142400a836b00222b2c2e3837f0d8635b43aa846d13be1f1c440904700a2123200ac5090f0a3e346da8423065e0dfc01989368007001c2508003060e26644cb850906fe323a007c00b00e900260028009002a004c0038049003a0004052837f01fe006c00180070002029400780750602012403988d513fd006e00180070002029400780750602128400f836718fd002600a8013000e000c08981151f6e319c0048301084a007a00ac007001e001c2508003009201d400d801500021d04052401f8092236a00ec04911cd006e02488e480332b542158ac2802b2304198884c802301d41b58367152500062608000801f1314000400980023d5400780a50cea000400b84a1098a131c03a843b002227d456080090a12219a008c43b06d61b043a9857b002e2b0c4fb80098ebe3c342848008801b194c32a8aac801728640004003802e00047ac8002800b3d54000400380ae0014052800d000600bc024801311c500160c180050942002c08e40058002060c009802f0092017c00680050016045c06080d9002223d454e80ad0359004603a89e3014900360028017005e) (ReplayFast.packedGroup 0 0x17000e000405280130006003c00280070002003400384a10012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31289 : (runProg 6 (evenMask 217) (s31289,get4 s31289 0) p31289).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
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
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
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
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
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
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 30] [57] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6569 := (m.poolC false [30, 33] [57] 0 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h28 h32 h36 h46 h52 h54 h63 h64 h76 h94 h96 h100 h103 h114 h127 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u103 (R u71 Z322 71) 103)
  have u69 := (R u103 (R u71 Z326 71) 103)
  have u67 := (R u103 (R u71 Z329 71) 103)
  have u79 := (R u103 (R u71 Z331 71) 103)
  have u87 := (R u103 (R u71 Z332 71) 103)
  have u12 := (R u76 Z546 76)
  have u92 := (R u28 Z1394 28)
  have u39 := (R u103 Z1977 103)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s31289 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4405,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u52 (R u28 Z979 28) 52),Z5456,(R u52 (R u28 Z979 28) 52),(R u52 (R u28 Z979 28) 52)⟩,⟨Z1971,Z6056,Z1971,Z1971⟩,⟨(R Z2928 u128 128),Z7016,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R Z298 u69 69),(R (R (R Z4985 u32 32) u96 96) u114 114),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u7 Z1143 7),Z5578,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2207,Z6296,Z2207,Z2207⟩,⟨(R u126 Z3198 126),Z7396,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R (R Z545 u67 67) u79 79),Z5184,(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,⟨Z1449,Z5734,Z1449,Z1449⟩,⟨Z2396,Z6532,Z2396,Z2396⟩,Z3489⟩,⟨⟨(R u7 Z725 7),Z5320,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1791 u39 39),Z5832,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u52 (R u36 Z2672 36) 52),Z6859,(R u52 (R u36 Z2672 36) 52),(R u52 (R u36 Z2672 36) 52)⟩,Z3775⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z4531 u114 114),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R (R Z1021 u92 92) u116 116),Z5484,(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,⟨(R u103 Z2024 103),Z6110,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u121 Z2952 121),Z7075,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u1 Z389 1),Z5034,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R Z1233 u72 72) u87 87) u96 96),(R (R Z5612 u32 32) u96 96),(R (R (R Z1233 u72 72) u87 87) u96 96),(R (R (R Z1233 u72 72) u87 87) u96 96)⟩,⟨Z2242,Z6360,Z2242,Z2242⟩,⟨Z3321,Z7542,Z3321,Z3321⟩⟩,⟨⟨Z599,(R (R Z5222 u32 32) u96 96),Z599,Z599⟩,⟨(R Z1496 u94 94),Z5761,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6628,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3563⟩,⟨⟨(R u65 Z840 65),Z5363,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u36 Z1831 36),(R Z5860 u114 114),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2738,Z6896,Z2738,Z2738⟩,Z3835⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4683 u114 114),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1075 u69 69) u87 87),(R (R Z5511 u32 32) u96 96),(R (R Z1075 u69 69) u87 87),(R (R Z1075 u69 69) u87 87)⟩,⟨(R u57 Z2095 57),Z6168,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7211,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z440,(R (R Z5075 u32 32) u96 96),Z440,Z440⟩,⟨Z1288,(R (R (R Z5632 u32 32) u96 96) u114 114),Z1288,Z1288⟩,⟨(R u76 Z2278 76),Z6416,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3376,Z7675,Z3376,Z3376⟩⟩,⟨⟨(R (R Z651 u69 69) u79 79),(R Z5262 u114 114),(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨(R (R (R Z1602 u79 79) u96 96) u127 127),Z5783,(R (R (R Z1602 u79 79) u96 96) u127 127),(R (R (R Z1602 u79 79) u96 96) u127 127)⟩,⟨(R u57 Z2518 57),Z6676,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3663⟩,⟨⟨Z884,Z5393,Z884,Z884⟩,⟨(R u103 Z1900 103),Z5956,(R u103 Z1900 103),(R u103 Z1900 103)⟩,⟨(R u126 Z2800 126),Z6934,(R u126 Z2800 126),(R u126 Z2800 126)⟩,Z3882⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4946 u114 114),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1108,Z5549,Z1108,Z1108⟩,⟨(R Z2161 u46 46),Z6224,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u121 Z3048 121),Z7337,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u76 Z482 76),(R (R Z5119 u32 32) u96 96),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨Z1353,Z5710,Z1353,Z1353⟩,⟨Z2339,Z6468,Z2339,Z2339⟩,⟨Z3443,Z7791,Z3443,Z3443⟩⟩,⟨⟨Z687,(R Z5292 u114 114),Z687,Z687⟩,⟨(R u65 Z1704 65),Z5807,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2651,Z6733,Z2651,Z2651⟩,Z3718⟩,⟨⟨Z942,Z5422,Z942,Z942⟩,⟨(R (R Z1949 u46 46) u54 54),Z6004,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2852,Z6975,Z2852,Z2852⟩,Z4239⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4437 u32 32) u96 96),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u52 (R u28 Z985 28) 52),Z5462,(R u52 (R u28 Z985 28) 52),(R u52 (R u28 Z985 28) 52)⟩,⟨Z1975,Z6074,Z1975,Z1975⟩,⟨(R u57 Z2935 57),Z7023,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R (R u7 Z317 7) u39 39),(R (R Z4989 u32 32) u96 96),(R (R u7 Z317 7) u39 39),(R (R u7 Z317 7) u39 39)⟩,⟨(R u7 Z1149 7),Z5584,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2220,Z6316,Z2220,Z2220⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),Z7458,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨(R u76 Z577 76),Z5193,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1459,(R Z5740 u114 114),Z1459,Z1459⟩,⟨(R u63 Z2407 63),Z6580,(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3505⟩,⟨⟨(R (R Z779 u12 12) u32 32),Z5332,(R (R Z779 u12 12) u32 32),(R (R Z779 u12 12) u32 32)⟩,⟨(R u103 Z1808 103),(R Z5839 u114 114),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u52 Z2677 52),Z6882,(R u52 Z2677 52),(R u52 Z2677 52)⟩,Z3783⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4567 u114 114),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1038,Z5491,Z1038,Z1038⟩,⟨Z2044,Z6126,Z2044,Z2044⟩,⟨(R u121 Z2956 121),Z7137,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u1 Z404 1),(R Z5043 u114 114),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u57 Z1242 57),(R (R Z5618 u32 32) u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u36 Z2247 36),Z6374,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3326,Z7558,Z3326,Z3326⟩⟩,⟨⟨Z620,Z5233,Z620,Z620⟩,⟨(R u62 Z1507 62),Z5766,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2487,Z6636,Z2487,Z2487⟩,Z3581⟩,⟨⟨(R u65 Z849 65),Z5369,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u52 (R u36 Z1835 36) 52),Z5874,(R u52 (R u36 Z1835 36) 52),(R u52 (R u36 Z1835 36) 52)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6908,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3861⟩⟩,⟨⟨⟨Z87,Z4905,Z87,Z87⟩,⟨Z1081,(R (R (R Z5515 u32 32) u96 96) u114 114),Z1081,Z1081⟩,⟨(R u121 Z2119 121),Z6180,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7273,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z5089 u32 32) u96 96),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u28 Z1302 28),(R (R Z5636 u32 32) u96 96),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R Z2289 u100 100),Z6428,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3385,Z7769,Z3385,Z3385⟩⟩,⟨⟨Z655,Z5270,Z655,Z655⟩,⟨Z1659,Z5791,Z1659,Z1659⟩,⟨(R u121 Z2550 121),Z6686,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3671⟩,⟨⟨Z895,Z5399,Z895,Z895⟩,⟨(R u103 Z1908 103),Z5972,(R u103 Z1908 103),(R u103 Z1908 103)⟩,⟨(R u126 Z2813 126),Z6940,(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z3886⟩⟩,⟨⟨⟨Z267,Z4950,Z267,Z267⟩,⟨Z1118,Z5559,Z1118,Z1118⟩,⟨Z2177,Z6244,Z2177,Z2177⟩,⟨(R Z3069 u127 127),Z7342,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z486,(R (R Z5123 u32 32) u96 96),Z486,Z486⟩,⟨(R Z1388 u92 92),Z5715,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2346,Z6480,Z2346,Z2346⟩,⟨Z3451,Z7804,Z3451,Z3451⟩⟩,⟨⟨(R Z702 u94 94),(R Z5299 u114 114),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u36 Z1724 36),(R Z5817 u114 114),(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨Z2659,Z6767,Z2659,Z2659⟩,Z3735⟩,⟨⟨Z952,Z5429,Z952,Z952⟩,⟨Z1953,Z6012,Z1953,Z1953⟩,⟨(R (R Z2873 u87 87) u127 127),Z6979,(R (R Z2873 u87 87) u127 127),(R (R Z2873 u87 87) u127 127)⟩,Z4271⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4451 u32 32) u96 96),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u52 (R u28 Z990 28) 52),Z5468,(R u52 (R u28 Z990 28) 52),(R u52 (R u28 Z990 28) 52)⟩,⟨(R u103 (R u71 Z2012 71) 103),Z6084,(R u103 (R u71 Z2012 71) 103),(R u103 (R u71 Z2012 71) 103)⟩,⟨(R u57 Z2941 57),Z7028,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z338 7),Z5009,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1205,(R (R Z5601 u32 32) u96 96),Z1205,Z1205⟩,⟨Z2230,Z6332,Z2230,Z2230⟩,⟨(R u63 Z3231 63),Z7508,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u76 Z585 76),(R Z5202 u114 114),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R Z1470 u61 61),Z5748,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R u103 Z2429 103),Z6589,(R u103 Z2429 103),(R u103 Z2429 103)⟩,Z3527⟩,⟨⟨(R u76 Z797 76),(R (R Z5343 u32 32) u96 96),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u36 Z1822 36),Z5845,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u52 Z2681 52),Z6887,(R u52 Z2681 52),(R u52 Z2681 52)⟩,Z3806⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4611,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1054,(R Z5496 u114 114),Z1054,Z1054⟩,⟨(R u103 Z2059 103),Z6142,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u121 Z2960 121),Z7148,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u65 Z421 65),Z5049,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1270 121),(R (R Z5622 u32 32) u96 96),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2254,Z6384,Z2254,Z2254⟩,⟨Z3351,Z7613,Z3351,Z3351⟩⟩,⟨⟨Z631,(R (R Z5239 u32 32) u96 96),Z631,Z631⟩,⟨(R u62 Z1519 62),Z5772,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R Z2501 u128 128),Z6652,(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3596⟩,⟨⟨(R u65 Z856 65),Z5380,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1876,Z5898,Z1876,Z1876⟩,⟨Z2758,Z6920,Z2758,Z2758⟩,Z3874⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4919,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1093,(R (R Z5519 u32 32) u96 96),Z1093,Z1093⟩,⟨(R u121 Z2126 121),Z6192,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3022 57),Z7299,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z472,Z5097,Z472,Z472⟩,⟨(R (R Z1336 u92 92) u94 94),(R (R (R Z5641 u32 32) u96 96) u114 114),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2313,Z6440,Z2313,Z2313⟩,⟨Z3412,Z7775,Z3412,Z3412⟩⟩,⟨⟨(R Z676 u46 46),Z5275,(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R u65 Z1689 65),(R Z5796 u114 114),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u52 Z2564 52),Z6698,(R u52 Z2564 52),(R u52 Z2564 52)⟩,Z3679⟩,⟨⟨Z907,(R Z5404 u114 114),Z907,Z907⟩,⟨(R Z1922 u69 69),Z5982,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨Z2826,Z6953,Z2826,Z2826⟩,Z4199⟩⟩,⟨⟨⟨Z290,(R (R Z4966 u32 32) u96 96),Z290,Z290⟩,⟨(R Z1126 u94 94),Z5563,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2187,Z6264,Z2187,Z2187⟩,⟨(R (R (R Z3119 u92 92) u116 116) u128 128),Z7366,(R (R (R Z3119 u92 92) u116 116) u128 128),(R (R (R Z3119 u92 92) u116 116) u128 128)⟩⟩,⟨⟨(R Z514 u12 12),(R Z5151 u114 114),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R Z1392 u92 92),Z5723,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u126 Z2382 126),Z6502,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3456,Z7816,Z3456,Z3456⟩⟩,⟨⟨(R u7 Z710 7),Z5305,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1756,Z5821,Z1756,Z1756⟩,⟨(R Z2663 u116 116),Z6813,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3741⟩,⟨⟨(R (R Z968 u67 67) u87 87),(R (R Z5435 u32 32) u96 96),(R (R Z968 u67 67) u87 87),(R (R Z968 u67 67) u87 87)⟩,⟨Z1959,Z6028,Z1959,Z1959⟩,⟨Z2888,Z7001,Z2888,Z2888⟩,Z4307⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4461 u32 32) u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1008,Z5474,Z1008,Z1008⟩,⟨(R u103 (R u71 Z2019 71) 103),Z6100,(R u103 (R u71 Z2019 71) 103),(R u103 (R u71 Z2019 71) 103)⟩,⟨(R (R u57 Z2948 57) u61 61),Z7061,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u7 Z342 7),Z5025,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1221,(R (R Z5608 u32 32) u96 96),Z1221,Z1221⟩,⟨Z2238,Z6350,Z2238,Z2238⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7534,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R u76 Z595 76) u92 92),(R (R Z5209 u32 32) u96 96),(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,⟨Z1485,(R Z5755 u114 114),Z1485,Z1485⟩,⟨Z2454,Z6606,Z2454,Z2454⟩,Z3545⟩,⟨⟨(R u1 Z817 1),(R (R Z5347 u32 32) u96 96),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u52 (R u36 Z1826 36) 52),(R Z5854 u114 114),(R u52 (R u36 Z1826 36) 52),(R u52 (R u36 Z1826 36) 52)⟩,⟨(R u52 (R u36 Z2685 36) 52),Z6892,(R u52 (R u36 Z2685 36) 52),(R u52 (R u36 Z2685 36) 52)⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4651 u114 114),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1070 u69 69) u87 87),Z5501,(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨Z2083,Z6152,Z2083,Z2083⟩,⟨(R u121 Z2964 121),Z7164,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u65 Z428 65),Z5065,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1277 121),(R (R Z5627 u32 32) u96 96),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2271,Z6400,Z2271,Z2271⟩,⟨Z3357,Z7655,Z3357,Z3357⟩⟩,⟨⟨(R (R Z646 u69 69) u79 79),(R (R Z5243 u32 32) u96 96),(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨(R u63 Z1568 63),(R Z5777 u114 114),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R Z2506 u128 128),Z6661,(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3644⟩,⟨⟨Z875,Z5386,Z875,Z875⟩,⟨(R Z1894 u39 39),Z5930,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2767,Z6926,Z2767,Z2767⟩,Z3878⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4935,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R Z1102 u54 54),Z5538,(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨Z2145,Z6212,Z2145,Z2145⟩,⟨(R u57 Z3032 57),Z7316,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u76 Z478 76),Z5108,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1341,(R (R Z5647 u32 32) u96 96),Z1341,Z1341⟩,⟨(R (R Z2320 u46 46) u61 61),Z6457,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3425,Z7781,Z3425,Z3425⟩⟩,⟨⟨Z680,Z5283,Z680,Z680⟩,⟨(R u65 Z1698 65),(R Z5802 u114 114),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u52 Z2619 52),Z6715,(R u52 Z2619 52),(R u52 Z2619 52)⟩,Z3712⟩,⟨⟨(R Z915 u114 114),Z5410,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1931,Z5993,Z1931,Z1931⟩,⟨(R u63 Z2836 63),Z6968,(R u63 Z2836 63),(R u63 Z2836 63)⟩,Z4215⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R (R Z4980 u32 32) u96 96),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u7 Z1135 7),(R Z5572 u114 114),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2196,Z6278,Z2196,Z2196⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7384,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z519,Z5176,Z519,Z519⟩,⟨(R u28 Z1403 28),Z5729,(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R u126 Z2390 126),Z6516,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3471,Z7843,Z3471,Z3471⟩⟩,⟨⟨(R u7 Z719 7),Z5313,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1762 u100 100) u114 114),(R Z5826 u114 114),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R u52 Z2668 52),Z6851,(R u52 Z2668 52),(R u52 Z2668 52)⟩,Z3759⟩,⟨⟨Z973,(R (R Z5439 u32 32) u96 96),Z973,Z973⟩,⟨Z1963,Z6044,Z1963,Z1963⟩,⟨Z2914,Z7005,Z2914,Z2914⟩,Z4377⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4427 u32 32) u96 96),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u28 Z981 28),(R Z5458 u114 114),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1972,Z6060,Z1972,Z1972⟩,⟨(R (R Z2929 u116 116) u128 128),Z7019,(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4986 u32 32) u96 96),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u7 Z1145 7),Z5579,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2210,Z6300,Z2210,Z2210⟩,⟨(R u126 Z3204 126),Z7399,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u76 Z573 76),Z5185,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1450,Z5736,Z1450,Z1450⟩,⟨Z2401,Z6569,Z2401,Z2401⟩,Z3498⟩,⟨⟨Z758,Z5322,Z758,Z758⟩,⟨(R u103 Z1802 103),Z5833,(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨(R u52 (R u36 Z2674 36) 52),Z6864,(R u52 (R u36 Z2674 36) 52),(R u52 (R u36 Z2674 36) 52)⟩,Z3778⟩⟩,⟨⟨⟨Z35,Z4539,Z35,Z35⟩,⟨(R (R Z1022 u92 92) u116 116),Z5486,(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,⟨Z2030,Z6112,Z2030,Z2030⟩,⟨(R u121 Z2953 121),Z7077,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z5036 u114 114),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1234 u72 72) u96 96),(R (R Z5613 u32 32) u96 96),(R (R Z1234 u72 72) u96 96),(R (R Z1234 u72 72) u96 96)⟩,⟨Z2243,Z6366,Z2243,Z2243⟩,⟨Z3322,Z7549,Z3322,Z3322⟩⟩,⟨⟨Z606,Z5224,Z606,Z606⟩,⟨(R Z1497 u94 94),(R Z5762 u114 114),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6632,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3566⟩,⟨⟨(R u65 Z843 65),Z5366,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u52 (R u36 Z1832 36) 52),Z5864,(R u52 (R u36 Z1832 36) 52),(R u52 (R u36 Z1832 36) 52)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6897,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3837⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4711,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1076,(R (R Z5512 u32 32) u96 96),Z1076,Z1076⟩,⟨(R u121 Z2112 121),Z6172,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7258,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z459,Z5078,Z459,Z459⟩,⟨(R u28 Z1290 28),(R (R Z5633 u32 32) u96 96),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R u76 Z2281 76),Z6418,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3378,Z7686,Z3378,Z3378⟩⟩,⟨⟨Z652,Z5263,Z652,Z652⟩,⟨(R (R (R (R Z1603 u79 79) u87 87) u96 96) u127 127),Z5784,(R (R (R (R Z1603 u79 79) u87 87) u96 96) u127 127),(R (R (R (R Z1603 u79 79) u87 87) u96 96) u127 127)⟩,⟨(R u121 Z2544 121),Z6677,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3665⟩,⟨⟨Z885,Z5395,Z885,Z885⟩,⟨Z1902,Z5960,Z1902,Z1902⟩,⟨(R u126 Z2806 126),Z6937,(R u126 Z2806 126),(R u126 Z2806 126)⟩,Z3883⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4947,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1109,Z5551,Z1109,Z1109⟩,⟨(R Z2162 u46 46),Z6232,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u121 Z3058 121),Z7338,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z483,(R (R Z5120 u32 32) u96 96),Z483,Z483⟩,⟨Z1358,(R Z5711 u114 114),Z1358,Z1358⟩,⟨Z2342,Z6472,Z2342,Z2342⟩,⟨Z3445,Z7793,Z3445,Z3445⟩⟩,⟨⟨Z689,Z5294,Z689,Z689⟩,⟨Z1706,Z5809,Z1706,Z1706⟩,⟨Z2655,Z6757,Z2655,Z2655⟩,Z3719⟩,⟨⟨Z943,Z5423,Z943,Z943⟩,⟨(R (R Z1950 u46 46) u54 54),Z6006,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u103 Z2854 103),Z6976,(R u103 Z2854 103),(R u103 Z2854 103)⟩,Z4243⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4439 u32 32) u96 96),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u28 Z987 28),Z5465,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1976,Z6076,Z1976,Z1976⟩,⟨(R u57 Z2936 57),Z7024,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u7 Z335 7),Z5005,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1182,(R (R Z5598 u32 32) u96 96),Z1182,Z1182⟩,⟨Z2222,Z6318,Z2222,Z2222⟩,⟨(R u63 Z3228 63),Z7503,(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨(R u76 Z579 76),(R (R Z5195 u32 32) u96 96),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1461,(R Z5741 u114 114),Z1461,Z1461⟩,⟨(R u63 Z2413 63),Z6581,(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3506⟩,⟨⟨(R Z780 u12 12),Z5338,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R (R Z1815 u67 67) u100 100),(R Z5840 u114 114),(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,⟨(R u52 (R u36 Z2678 36) 52),Z6884,(R u52 (R u36 Z2678 36) 52),(R u52 (R u36 Z2678 36) 52)⟩,Z3801⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4591,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1044,Z5492,Z1044,Z1044⟩,⟨(R u36 Z2047 36),Z6128,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u121 Z2957 121),Z7141,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u1 Z405 1),(R Z5044 u114 114),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u57 Z1248 57),(R (R (R Z5619 u32 32) u96 96) u114 114),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2248,Z6376,Z2248,Z2248⟩,⟨Z3331,Z7563,Z3331,Z3331⟩⟩,⟨⟨Z621,(R (R Z5236 u32 32) u96 96),Z621,Z621⟩,⟨(R u62 Z1509 62),(R Z5768 u114 114),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2489,Z6638,Z2489,Z2489⟩,Z3589⟩,⟨⟨(R u65 Z851 65),Z5371,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u52 (R u36 Z1837 36) 52),Z5878,(R u52 (R u36 Z1837 36) 52),(R u52 (R u36 Z1837 36) 52)⟩,⟨Z2748,Z6911,Z2748,Z2748⟩,Z3866⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4906,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1082,(R (R Z5516 u32 32) u96 96),Z1082,Z1082⟩,⟨(R u121 Z2121 121),Z6182,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3018,Z7283,Z3018,Z3018⟩⟩,⟨⟨(R u76 Z467 76),Z5091,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1305,(R (R (R Z5638 u32 32) u96 96) u114 114),Z1305,Z1305⟩,⟨Z2295,Z6430,Z2295,Z2295⟩,⟨Z3386,Z7771,Z3386,Z3386⟩⟩,⟨⟨Z657,(R Z5271 u114 114),Z657,Z657⟩,⟨(R u1 Z1672 1),Z5792,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2551 121),Z6688,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3672⟩,⟨⟨Z901,Z5400,Z901,Z901⟩,⟨(R u103 Z1909 103),Z5974,(R u103 Z1909 103),(R u103 Z1909 103)⟩,⟨(R u126 Z2818 126),Z6941,(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z4055⟩⟩,⟨⟨⟨Z268,(R (R Z4953 u32 32) u96 96),Z268,Z268⟩,⟨Z1121,(R Z5560 u114 114),Z1121,Z1121⟩,⟨Z2183,Z6248,Z2183,Z2183⟩,⟨Z3071,Z7350,Z3071,Z3071⟩⟩,⟨⟨Z491,(R (R Z5124 u32 32) u96 96),Z491,Z491⟩,⟨(R Z1389 u92 92),Z5717,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2347,Z6484,Z2347,Z2347⟩,⟨Z3452,Z7808,Z3452,Z3452⟩⟩,⟨⟨(R Z703 u94 94),(R Z5300 u114 114),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u36 Z1726 36),Z5818,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R Z2660 u116 116),Z6773,(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3737⟩,⟨⟨Z958,(R (R Z5432 u32 32) u96 96),Z958,Z958⟩,⟨Z1954,Z6014,Z1954,Z1954⟩,⟨Z2878,Z6981,Z2878,Z2878⟩,(R Z4291 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4453 u32 32) u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z997,Z5470,Z997,Z997⟩,⟨(R u103 (R u71 Z2013 71) 103),Z6086,(R u103 (R u71 Z2013 71) 103),(R u103 (R u71 Z2013 71) 103)⟩,⟨(R u57 Z2945 57),Z7035,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z339 7),Z5010,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1206 u32 32),(R (R (R Z5602 u32 32) u96 96) u114 114),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2235,Z6334,Z2235,Z2235⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7509,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u76 Z587 76),Z5203,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R Z1472 u61 61),Z5750,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u103 Z2432 103),Z6592,(R u103 Z2432 103),(R u103 Z2432 103)⟩,Z3531⟩,⟨⟨(R (R (R Z808 u72 72) u79 79) u96 96),(R (R Z5344 u32 32) u96 96),(R (R (R Z808 u72 72) u79 79) u96 96),(R (R (R Z808 u72 72) u79 79) u96 96)⟩,⟨(R u36 Z1823 36),Z5848,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u52 (R u36 Z2682 36) 52),Z6888,(R u52 (R u36 Z2682 36) 52),(R u52 (R u36 Z2682 36) 52)⟩,Z3808⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4623,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1056,(R Z5497 u114 114),Z1056,Z1056⟩,⟨(R u103 Z2064 103),Z6144,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u121 Z2961 121),Z7158,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z422 65),Z5052,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1271 121),(R (R Z5623 u32 32) u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u36 Z2256 36),Z6386,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3352,Z7626,Z3352,Z3352⟩⟩,⟨⟨Z632,(R (R Z5240 u32 32) u96 96),Z632,Z632⟩,⟨(R u62 Z1520 62),(R Z5774 u114 114),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R Z2503 u128 128),Z6653,(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3610⟩,⟨⟨Z859,Z5382,Z859,Z859⟩,⟨Z1879,Z5906,Z1879,Z1879⟩,⟨Z2761,Z6923,Z2761,Z2761⟩,Z3875⟩⟩,⟨⟨⟨Z141,(R (R Z4924 u32 32) u96 96),Z141,Z141⟩,⟨(R Z1098 u54 54),Z5534,(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨(R u121 Z2128 121),Z6198,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7300,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z473,Z5100,Z473,Z473⟩,⟨(R (R Z1337 u92 92) u94 94),(R (R Z5643 u32 32) u96 96),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6446,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3413,Z7777,Z3413,Z3413⟩⟩,⟨⟨(R Z677 u46 46),Z5277,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u65 Z1692 65),Z5797,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u52 Z2576 52),Z6705,(R u52 Z2576 52),(R u52 Z2576 52)⟩,Z3707⟩,⟨⟨(R Z912 u114 114),(R Z5405 u114 114),(R Z912 u114 114),(R Z912 u114 114)⟩,⟨Z1924,Z5984,Z1924,Z1924⟩,⟨(R u63 Z2827 63),Z6954,(R u63 Z2827 63),(R u63 Z2827 63)⟩,(R (R Z4201 u32 32) u96 96)⟩⟩,⟨⟨⟨Z291,Z4968,Z291,Z291⟩,⟨(R Z1127 u94 94),Z5564,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2188,Z6268,Z2188,Z2188⟩,⟨(R (R Z3120 u92 92) u128 128),Z7367,(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩⟩,⟨⟨(R Z515 u12 12),Z5155,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1393,Z5725,Z1393,Z1393⟩,⟨(R u126 Z2384 126),Z6508,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3458,Z7823,Z3458,Z3458⟩⟩,⟨⟨(R u7 Z713 7),Z5307,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1759 u100 100) u114 114),(R Z5823 u114 114),(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨(R Z2664 u116 116),Z6823,(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3754⟩,⟨⟨(R (R Z969 u67 67) u87 87),(R (R Z5436 u32 32) u96 96),(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨Z1960,Z6032,Z1960,Z1960⟩,⟨(R u52 Z2897 52),Z7002,(R u52 Z2897 52),(R u52 Z2897 52)⟩,(R (R Z4319 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4463 u32 32) u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1017 u92 92),Z5476,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R u103 (R u71 Z2021 71) 103),Z6102,(R u103 (R u71 Z2021 71) 103),(R u103 (R u71 Z2021 71) 103)⟩,⟨(R u121 Z2949 121),Z7063,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z343 7),Z5027,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R (R Z1229 u72 72) u87 87) u96 96),(R (R Z5609 u32 32) u96 96),(R (R (R Z1229 u72 72) u87 87) u96 96),(R (R (R Z1229 u72 72) u87 87) u96 96)⟩,⟨Z2239,Z6352,Z2239,Z2239⟩,⟨Z3317,Z7536,Z3317,Z3317⟩⟩,⟨⟨(R (R u76 Z596 76) u92 92),Z5215,(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨Z1487,Z5757,Z1487,Z1487⟩,⟨Z2461,Z6610,Z2461,Z2461⟩,Z3546⟩,⟨⟨(R u1 Z823 1),(R (R Z5348 u32 32) u96 96),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u36 Z1827 36),(R Z5855 u114 114),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u52 (R u36 Z2686 36) 52),Z6893,(R u52 (R u36 Z2686 36) 52),(R u52 (R u36 Z2686 36) 52)⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4659,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1072 u69 69) u87 87),Z5503,(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,⟨(R u57 Z2086 57),Z6154,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2965,Z7173,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z430 65),Z5066,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1279 121),(R (R Z5628 u32 32) u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u76 Z2272 76),Z6404,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3372,Z7656,Z3372,Z3372⟩⟩,⟨⟨(R (R Z647 u69 69) u79 79),(R (R Z5244 u32 32) u96 96),(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨(R u63 Z1569 63),Z5779,(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨Z2507,Z6664,Z2507,Z2507⟩,Z3645⟩,⟨⟨Z877,Z5388,Z877,Z877⟩,⟨(R Z1897 u39 39),Z5942,(R Z1897 u39 39),(R Z1897 u39 39)⟩,⟨Z2769,Z6927,Z2769,Z2769⟩,Z3879⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u100 100),(R (R Z4939 u32 32) u96 96),(R (R (R Z190 u67 67) u72 72) u100 100),(R (R (R Z190 u67 67) u72 72) u100 100)⟩,⟨Z1103,Z5540,Z1103,Z1103⟩,⟨Z2151,Z6216,Z2151,Z2151⟩,⟨(R u57 Z3034 57),Z7332,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u76 Z479 76),(R (R Z5116 u32 32) u96 96),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u28 Z1346 28),(R (R Z5648 u32 32) u96 96),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R Z2321 u61 61),Z6460,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3427,Z7782,Z3427,Z3427⟩⟩,⟨⟨Z682,Z5285,Z682,Z682⟩,⟨(R u65 Z1700 65),(R Z5803 u114 114),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u52 Z2620 52),Z6716,(R u52 Z2620 52),(R u52 Z2620 52)⟩,Z3713⟩,⟨⟨(R Z916 u114 114),Z5413,(R Z916 u114 114),(R Z916 u114 114)⟩,⟨Z1937,Z5996,Z1937,Z1937⟩,⟨(R u63 Z2840 63),Z6970,(R u63 Z2840 63),(R u63 Z2840 63)⟩,Z4223⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),(R (R Z4981 u32 32) u96 96),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R u7 Z1137 7),(R Z5574 u114 114),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2198,Z6284,Z2198,Z2198⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7385,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u76 Z522 76),(R Z5178 u114 114),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u28 Z1409 28),Z5730,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R u126 Z2391 126),Z6518,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3472,Z7845,Z3472,Z3472⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5314 u32 32) u96 96),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1764 u100 100) u114 114),Z5828,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨(R u52 (R u36 Z2669 36) 52),Z6855,(R u52 (R u36 Z2669 36) 52),(R u52 (R u36 Z2669 36) 52)⟩,Z3760⟩,⟨⟨(R u52 Z974 52),(R (R Z5440 u32 32) u96 96),(R u52 Z974 52),(R u52 Z974 52)⟩,⟨Z1966,Z6046,Z1966,Z1966⟩,⟨Z2920,Z7006,Z2920,Z2920⟩,Z4389⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4431 u32 32) u96 96),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z982,Z5459,Z982,Z982⟩,⟨Z1973,Z6068,Z1973,Z1973⟩,⟨(R (R Z2930 u116 116) u128 128),Z7021,(R (R Z2930 u116 116) u128 128),(R (R Z2930 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4987 u32 32) u96 96),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1146 7),Z5581,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2212,Z6304,Z2212,Z2212⟩,⟨(R u126 Z3205 126),Z7422,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u76 Z574 76),Z5188,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1455,(R Z5738 u114 114),Z1455,Z1455⟩,⟨Z2402,Z6572,Z2402,Z2402⟩,Z3501⟩,⟨⟨Z762,Z5325,Z762,Z762⟩,⟨(R u103 Z1803 103),Z5835,(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨(R u52 Z2675 52),Z6865,(R u52 Z2675 52),(R u52 Z2675 52)⟩,Z3780⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4543,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1023,(R Z5488 u114 114),Z1023,Z1023⟩,⟨(R u36 Z2041 36),Z6120,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u121 Z2954 121),Z7112,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u1 Z398 1),Z5040,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1235,(R (R Z5615 u32 32) u96 96),Z1235,Z1235⟩,⟨(R u36 Z2244 36),Z6368,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3323,Z7553,Z3323,Z3323⟩⟩,⟨⟨Z609,Z5227,Z609,Z609⟩,⟨(R Z1498 u94 94),Z5763,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6633,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3569⟩,⟨⟨(R u65 Z845 65),(R Z5367 u114 114),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u36 Z1833 36),Z5866,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6898,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3840⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4713,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1077,(R (R Z5513 u32 32) u96 96),Z1077,Z1077⟩,⟨(R u121 Z2115 121),Z6176,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7261,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z460,Z5086,Z460,Z460⟩,⟨(R u28 Z1291 28),(R (R Z5634 u32 32) u96 96),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R u76 Z2284 76),Z6422,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3382,Z7708,Z3382,Z3382⟩⟩,⟨⟨Z653,Z5264,Z653,Z653⟩,⟨(R (R (R (R Z1604 u79 79) u87 87) u96 96) u127 127),Z5786,(R (R (R (R Z1604 u79 79) u87 87) u96 96) u127 127),(R (R (R (R Z1604 u79 79) u87 87) u96 96) u127 127)⟩,⟨(R u121 Z2547 121),Z6680,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3668⟩,⟨⟨Z891,(R Z5397 u114 114),Z891,Z891⟩,⟨Z1903,Z5964,Z1903,Z1903⟩,⟨(R u126 Z2807 126),Z6938,(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z3884⟩⟩,⟨⟨⟨Z247,Z4948,Z247,Z247⟩,⟨Z1112,Z5552,Z1112,Z1112⟩,⟨Z2164,Z6236,Z2164,Z2164⟩,⟨(R u121 Z3059 121),Z7339,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z484,(R (R (R Z5121 u32 32) u96 96) u114 114),Z484,Z484⟩,⟨Z1378,Z5712,Z1378,Z1378⟩,⟨Z2344,Z6476,Z2344,Z2344⟩,⟨Z3446,Z7798,Z3446,Z3446⟩⟩,⟨⟨Z693,Z5296,Z693,Z693⟩,⟨Z1712,Z5812,Z1712,Z1712⟩,⟨Z2656,Z6759,Z2656,Z2656⟩,Z3722⟩,⟨⟨Z945,Z5426,Z945,Z945⟩,⟨Z1951,Z6008,Z1951,Z1951⟩,⟨(R u103 Z2857 103),Z6977,(R u103 Z2857 103),(R u103 Z2857 103)⟩,Z4245⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4443 u32 32) u96 96),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u52 (R u28 Z988 28) 52),Z5466,(R u52 (R u28 Z988 28) 52),(R u52 (R u28 Z988 28) 52)⟩,⟨(R u103 (R u71 Z2007 71) 103),Z6080,(R u103 (R u71 Z2007 71) 103),(R u103 (R u71 Z2007 71) 103)⟩,⟨(R u57 Z2939 57),Z7026,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z336 7),Z5007,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1195,(R (R Z5599 u32 32) u96 96),Z1195,Z1195⟩,⟨Z2223,Z6324,Z2223,Z2223⟩,⟨(R u63 Z3229 63),Z7506,(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨(R u76 Z581 76),Z5197,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1464,Z5744,Z1464,Z1464⟩,⟨(R Z2423 u39 39),Z6584,(R Z2423 u39 39),(R Z2423 u39 39)⟩,Z3519⟩,⟨⟨(R Z782 u32 32),(R (R Z5341 u32 32) u96 96),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨(R u36 Z1819 36),(R Z5841 u114 114),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u52 Z2679 52),Z6885,(R u52 Z2679 52),(R u52 Z2679 52)⟩,Z3803⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4595,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1047,(R Z5494 u114 114),Z1047,Z1047⟩,⟨(R u36 Z2048 36),Z6136,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u121 Z2958 121),Z7142,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z5045 u114 114),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1265 121),(R (R Z5620 u32 32) u96 96),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u36 Z2250 36),Z6380,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3335,Z7597,Z3335,Z3335⟩⟩,⟨⟨Z623,(R (R Z5237 u32 32) u96 96),Z623,Z623⟩,⟨(R u62 Z1510 62),Z5769,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2491,Z6644,Z2491,Z2491⟩,Z3591⟩,⟨⟨(R u65 Z853 65),Z5375,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u52 (R u36 Z1838 36) 52),Z5890,(R u52 (R u36 Z1838 36) 52),(R u52 (R u36 Z1838 36) 52)⟩,⟨Z2749,Z6916,Z2749,Z2749⟩,Z3868⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4908 u32 32) u96 96),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1084,(R (R Z5517 u32 32) u96 96),Z1084,Z1084⟩,⟨(R u121 Z2123 121),Z6184,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7295,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u76 Z469 76),Z5092,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1313,(R (R (R Z5639 u32 32) u96 96) u114 114),Z1313,Z1313⟩,⟨Z2306,Z6432,Z2306,Z2306⟩,⟨Z3388,Z7772,Z3388,Z3388⟩⟩,⟨⟨Z663,Z5272,Z663,Z663⟩,⟨(R u1 Z1677 1),Z5793,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R Z2556 u114 114),Z6690,(R Z2556 u114 114),(R Z2556 u114 114)⟩,Z3675⟩,⟨⟨Z902,Z5401,Z902,Z902⟩,⟨(R u103 Z1911 103),Z5976,(R u103 Z1911 103),(R u103 Z1911 103)⟩,⟨(R Z2821 u114 114),Z6947,(R Z2821 u114 114),(R Z2821 u114 114)⟩,(R (R Z4071 u32 32) u96 96)⟩⟩,⟨⟨⟨Z269,(R Z4960 u114 114),Z269,Z269⟩,⟨(R Z1123 u94 94),Z5561,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2185,Z6252,Z2185,Z2185⟩,⟨(R u52 (R u28 Z3080 28) 52),Z7362,(R u52 (R u28 Z3080 28) 52),(R u52 (R u28 Z3080 28) 52)⟩⟩,⟨⟨Z493,(R (R Z5125 u32 32) u96 96),Z493,Z493⟩,⟨(R Z1390 u92 92),Z5718,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u126 Z2377 126),Z6492,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3454,Z7811,Z3454,Z3454⟩⟩,⟨⟨(R Z704 u94 94),(R Z5301 u114 114),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1729,Z5819,Z1729,Z1729⟩,⟨(R Z2661 u116 116),Z6807,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3738⟩,⟨⟨(R (R Z964 u67 67) u87 87),(R (R Z5433 u32 32) u96 96),(R (R Z964 u67 67) u87 87),(R (R Z964 u67 67) u87 87)⟩,⟨Z1956,Z6020,Z1956,Z1956⟩,⟨(R u52 Z2884 52),Z6986,(R u52 Z2884 52),(R u52 Z2884 52)⟩,Z4299⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4455 u32 32) u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z999,Z5471,Z999,Z999⟩,⟨(R u103 (R u71 Z2016 71) 103),Z6088,(R u103 (R u71 Z2016 71) 103),(R u103 (R u71 Z2016 71) 103)⟩,⟨(R u57 Z2946 57),Z7059,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z340 7),(R Z5015 u114 114),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1207 u32 32),(R (R Z5604 u32 32) u96 96),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2236,Z6340,Z2236,Z2236⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7518,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u76 Z590 76),Z5204,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R Z1473 u61 61),Z5753,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u103 Z2438 103),Z6600,(R u103 Z2438 103),(R u103 Z2438 103)⟩,Z3533⟩,⟨⟨Z811,(R (R Z5345 u32 32) u96 96),Z811,Z811⟩,⟨(R u52 (R u36 Z1824 36) 52),Z5850,(R u52 (R u36 Z1824 36) 52),(R u52 (R u36 Z1824 36) 52)⟩,⟨(R u52 (R u36 Z2683 36) 52),Z6889,(R u52 (R u36 Z2683 36) 52),(R u52 (R u36 Z2683 36) 52)⟩,Z3809⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4633,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1058,Z5499,Z1058,Z1058⟩,⟨Z2070,Z6148,Z2070,Z2070⟩,⟨(R u121 Z2962 121),Z7160,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z424 65),Z5054,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1274 121),(R (R Z5625 u32 32) u96 96),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u36 Z2259 36),Z6390,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3353,Z7639,Z3353,Z3353⟩⟩,⟨⟨Z635,(R (R (R Z5241 u32 32) u96 96) u114 114),Z635,Z635⟩,⟨Z1553,(R Z5775 u114 114),Z1553,Z1553⟩,⟨(R Z2504 u128 128),Z6656,(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3613⟩,⟨⟨Z864,Z5383,Z864,Z864⟩,⟨Z1888,Z5918,Z1888,Z1888⟩,⟨Z2764,Z6924,Z2764,Z2764⟩,Z3876⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4932,(R u36 Z160 36),(R u36 Z160 36)⟩,⟨(R Z1100 u54 54),(R Z5536 u114 114),(R Z1100 u54 54),(R Z1100 u54 54)⟩,⟨Z2131,Z6200,Z2131,Z2131⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7302,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z476,(R (R Z5102 u32 32) u96 96),Z476,Z476⟩,⟨(R Z1339 u94 94),(R (R Z5644 u32 32) u96 96),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6448,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3415,Z7778,Z3415,Z3415⟩⟩,⟨⟨(R Z678 u46 46),Z5278,(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R u65 Z1694 65),Z5799,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2585 u54 54),Z6708,(R Z2585 u54 54),(R Z2585 u54 54)⟩,Z3708⟩,⟨⟨(R Z913 u114 114),(R Z5406 u114 114),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1925,Z5986,Z1925,Z1925⟩,⟨(R u63 Z2830 63),Z6955,(R u63 Z2830 63),(R u63 Z2830 63)⟩,(R (R Z4203 u32 32) u96 96)⟩⟩,⟨⟨⟨Z292,Z4971,Z292,Z292⟩,⟨(R Z1128 u94 94),(R Z5566 u114 114),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2189,Z6272,Z2189,Z2189⟩,⟨(R (R (R Z3123 u92 92) u116 116) u128 128),Z7371,(R (R (R Z3123 u92 92) u116 116) u128 128),(R (R (R Z3123 u92 92) u116 116) u128 128)⟩⟩,⟨⟨(R Z517 u12 12),Z5158,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u28 Z1396 28),(R Z5726 u114 114),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R u126 Z2386 126),Z6512,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3469,Z7833,Z3469,Z3469⟩⟩,⟨⟨(R u7 Z714 7),Z5308,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1760 u100 100),(R Z5824 u114 114),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2665,Z6848,Z2665,Z2665⟩,Z3756⟩,⟨⟨Z970,(R (R (R Z5437 u32 32) u96 96) u114 114),Z970,Z970⟩,⟨Z1961,Z6036,Z1961,Z1961⟩,⟨(R (R Z2902 u54 54) u64 64),Z7003,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩,(R (R Z4369 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4523,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1018 u92 92) u116 116),Z5479,(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,⟨(R u103 (R u71 Z2022 71) 103),Z6104,(R u103 (R u71 Z2022 71) 103),(R u103 (R u71 Z2022 71) 103)⟩,⟨(R u121 Z2950 121),Z7073,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u7 Z344 7),(R Z5030 u114 114),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1231 u72 72) u87 87),(R (R Z5610 u32 32) u96 96),(R (R Z1231 u72 72) u87 87),(R (R Z1231 u72 72) u87 87)⟩,⟨Z2240,Z6356,Z2240,Z2240⟩,⟨Z3318,Z7539,Z3318,Z3318⟩⟩,⟨⟨(R (R u76 Z597 76) u92 92),Z5218,(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,⟨Z1490,Z5758,Z1490,Z1490⟩,⟨Z2463,Z6614,Z2463,Z2463⟩,Z3548⟩,⟨⟨(R u1 Z828 1),(R (R Z5349 u32 32) u96 96),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u52 (R u36 Z1828 36) 52),(R Z5857 u114 114),(R u52 (R u36 Z1828 36) 52),(R u52 (R u36 Z1828 36) 52)⟩,⟨Z2731,Z6894,Z2731,Z2731⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4663,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1073 u69 69) u87 87),Z5504,(R (R Z1073 u69 69) u87 87),(R (R Z1073 u69 69) u87 87)⟩,⟨(R u57 Z2089 57),Z6160,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7179,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u65 Z431 65),Z5069,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1280 121),(R (R Z5629 u32 32) u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2274,Z6408,Z2274,Z2274⟩,⟨Z3373,Z7657,Z3373,Z3373⟩⟩,⟨⟨(R (R Z649 u69 69) u79 79),(R (R Z5245 u32 32) u96 96),(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨(R Z1574 u32 32),Z5780,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u57 Z2509 57),Z6672,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3649⟩,⟨⟨Z879,Z5390,Z879,Z879⟩,⟨(R u103 Z1898 103),Z5950,(R u103 Z1898 103),(R u103 Z1898 103)⟩,⟨Z2770,Z6929,Z2770,Z2770⟩,Z3880⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4941,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1105,(R Z5545 u114 114),Z1105,Z1105⟩,⟨(R Z2157 u46 46),Z6218,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 Z3046 121),Z7334,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u76 Z480 76),(R (R Z5117 u32 32) u96 96),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u28 Z1347 28),(R (R Z5650 u32 32) u96 96),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2334,Z6462,Z2334,Z2334⟩,⟨Z3428,Z7787,Z3428,Z3428⟩⟩,⟨⟨Z683,Z5288,Z683,Z683⟩,⟨(R u65 Z1701 65),(R Z5804 u114 114),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u52 Z2623 52),Z6719,(R u52 Z2623 52),(R u52 Z2623 52)⟩,Z3715⟩,⟨⟨Z938,Z5415,Z938,Z938⟩,⟨(R (R Z1945 u46 46) u54 54),Z5998,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u63 Z2843 63),Z6973,(R u63 Z2843 63),(R u63 Z2843 63)⟩,Z4227⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),(R (R Z4982 u32 32) u96 96),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R u7 Z1139 7),(R Z5575 u114 114),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2200,Z6292,Z2200,Z2200⟩,⟨(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64),Z7388,(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u76 Z529 76),(R Z5180 u114 114),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R (R u28 (R Z1415 u12 12) 28) u32 32),(R Z5732 u114 114),(R (R u28 (R Z1415 u12 12) 28) u32 32),(R (R u28 (R Z1415 u12 12) 28) u32 32)⟩,⟨(R u126 Z2393 126),Z6520,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3473,Z7847,Z3473,Z3473⟩⟩,⟨⟨(R u7 Z722 7),Z5317,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1765,Z5829,Z1765,Z1765⟩,⟨(R u52 Z2670 52),Z6856,(R u52 Z2670 52),(R u52 Z2670 52)⟩,Z3762⟩,⟨⟨(R u28 Z975 28),(R (R Z5441 u32 32) u96 96),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1968,Z6048,Z1968,Z1968⟩,⟨(R (R Z2925 u116 116) u128 128),Z7010,(R (R Z2925 u116 116) u128 128),(R (R Z2925 u116 116) u128 128)⟩,Z4393⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4435 u32 32) u96 96),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u52 Z983 52),Z5460,(R u52 Z983 52),(R u52 Z983 52)⟩,⟨Z1974,Z6070,Z1974,Z1974⟩,⟨(R u57 Z2933 57),Z7022,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4988 u32 32) u96 96),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1148 7),Z5582,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2217,Z6308,Z2217,Z2217⟩,⟨(R u126 Z3207 126),Z7428,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u76 Z576 76),Z5190,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1458,(R Z5739 u114 114),Z1458,Z1458⟩,⟨(R u63 Z2404 63),Z6576,(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3503⟩,⟨⟨Z773,(R (R Z5327 u32 32) u96 96),Z773,Z773⟩,⟨Z1805,(R Z5838 u114 114),Z1805,Z1805⟩,⟨(R u52 (R u36 Z2676 36) 52),Z6874,(R u52 (R u36 Z2676 36) 52),(R u52 (R u36 Z2676 36) 52)⟩,Z3782⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4563,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1032,Z5490,Z1032,Z1032⟩,⟨(R u36 Z2042 36),Z6124,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u121 Z2955 121),Z7115,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u1 Z401 1),(R Z5042 u114 114),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u57 Z1239 57),(R (R Z5617 u32 32) u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2245,Z6370,Z2245,Z2245⟩,⟨Z3325,Z7557,Z3325,Z3325⟩⟩,⟨⟨Z615,Z5231,Z615,Z615⟩,⟨Z1499,Z5764,Z1499,Z1499⟩,⟨Z2485,Z6634,Z2485,Z2485⟩,Z3570⟩,⟨⟨(R u65 Z847 65),Z5368,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u52 (R u36 Z1834 36) 52),Z5869,(R u52 (R u36 Z1834 36) 52),(R u52 (R u36 Z1834 36) 52)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6900,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4715,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1079,(R (R Z5514 u32 32) u96 96),Z1079,Z1079⟩,⟨(R u121 Z2117 121),Z6178,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7262,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R Z461 u12 12),Z5088,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u28 Z1300 28),(R (R Z5635 u32 32) u96 96),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨(R u76 Z2287 76),Z6424,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3384,Z7723,Z3384,Z3384⟩⟩,⟨⟨Z654,Z5266,Z654,Z654⟩,⟨(R (R (R Z1605 u79 79) u87 87) u127 127),(R Z5790 u114 114),(R (R (R Z1605 u79 79) u87 87) u127 127),(R (R (R Z1605 u79 79) u87 87) u127 127)⟩,⟨(R u121 Z2548 121),Z6685,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3670⟩,⟨⟨Z892,Z5398,Z892,Z892⟩,⟨Z1905,Z5968,Z1905,Z1905⟩,⟨(R u126 Z2812 126),Z6939,(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z3885⟩⟩,⟨⟨⟨Z262,Z4949,Z262,Z262⟩,⟨Z1114,Z5557,Z1114,Z1114⟩,⟨Z2171,Z6240,Z2171,Z2171⟩,⟨(R u121 Z3060 121),Z7340,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z485,(R (R Z5122 u32 32) u96 96),Z485,Z485⟩,⟨Z1384,Z5714,Z1384,Z1384⟩,⟨Z2345,Z6478,Z2345,Z2345⟩,⟨Z3447,Z7799,Z3447,Z3447⟩⟩,⟨⟨(R Z701 u94 94),(R Z5298 u114 114),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u36 Z1723 36),Z5814,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2658,Z6764,Z2658,Z2658⟩,Z3733⟩,⟨⟨Z947,Z5427,Z947,Z947⟩,⟨Z1952,Z6010,Z1952,Z1952⟩,⟨(R u103 Z2863 103),Z6978,(R u103 Z2863 103),(R u103 Z2863 103)⟩,(R (R Z4263 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4447 u32 32) u96 96) u114 114),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u52 Z989 52),(R Z5467 u114 114),(R u52 Z989 52),(R u52 Z989 52)⟩,⟨(R u103 (R u71 Z2010 71) 103),Z6082,(R u103 (R u71 Z2010 71) 103),(R u103 (R u71 Z2010 71) 103)⟩,⟨(R u57 Z2940 57),Z7027,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z337 7),Z5008,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1203 u32 32),(R (R Z5600 u32 32) u96 96),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2224,Z6328,Z2224,Z2224⟩,⟨(R u63 Z3230 63),Z7507,(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨(R u76 Z583 76),Z5198,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R Z1469 u61 61),Z5745,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2428,Z6588,Z2428,Z2428⟩,Z3524⟩,⟨⟨(R (R Z783 u12 12) u32 32),(R (R Z5342 u32 32) u96 96),(R (R Z783 u12 12) u32 32),(R (R Z783 u12 12) u32 32)⟩,⟨(R u52 (R u36 Z1821 36) 52),Z5844,(R u52 (R u36 Z1821 36) 52),(R u52 (R u36 Z1821 36) 52)⟩,⟨(R u52 (R u36 Z2680 36) 52),Z6886,(R u52 (R u36 Z2680 36) 52),(R u52 (R u36 Z2680 36) 52)⟩,Z3805⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4607,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1049,(R Z5495 u114 114),Z1049,Z1049⟩,⟨(R u103 Z2058 103),Z6138,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u121 Z2959 121),Z7147,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u65 Z418 65),Z5047,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1268 121),(R (R Z5621 u32 32) u96 96),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u36 Z2253 36),Z6382,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3341,Z7598,Z3341,Z3341⟩⟩,⟨⟨Z625,(R (R Z5238 u32 32) u96 96),Z625,Z625⟩,⟨(R u62 Z1518 62),Z5771,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2498,Z6650,Z2498,Z2498⟩,Z3595⟩,⟨⟨(R u65 Z854 65),(R Z5376 u114 114),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1871,Z5894,Z1871,Z1871⟩,⟨Z2755,Z6919,Z2755,Z2755⟩,Z3873⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4914,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1088,(R (R Z5518 u32 32) u96 96),Z1088,Z1088⟩,⟨(R u121 Z2125 121),Z6188,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3021 57),Z7298,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u76 Z470 76),Z5095,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1322,(R (R (R Z5640 u32 32) u96 96) u114 114),Z1322,Z1322⟩,⟨Z2310,Z6436,Z2310,Z2310⟩,⟨Z3390,Z7773,Z3390,Z3390⟩⟩,⟨⟨(R Z675 u46 46),Z5274,(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R u1 Z1678 1),Z5794,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u52 Z2563 52),Z6692,(R u52 Z2563 52),(R u52 Z2563 52)⟩,Z3677⟩,⟨⟨Z904,(R Z5403 u114 114),Z904,Z904⟩,⟨Z1914,Z5980,Z1914,Z1914⟩,⟨Z2825,Z6951,Z2825,Z2825⟩,(R (R Z4139 u32 32) u96 96)⟩⟩,⟨⟨⟨Z270,Z4964,Z270,Z270⟩,⟨(R Z1124 u94 94),Z5562,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2186,Z6260,Z2186,Z2186⟩,⟨(R u52 (R u28 Z3091 28) 52),Z7365,(R u52 (R u28 Z3091 28) 52),(R u52 (R u28 Z3091 28) 52)⟩⟩,⟨⟨Z509,Z5146,Z509,Z509⟩,⟨(R Z1391 u92 92),(R Z5719 u114 114),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u126 Z2380 126),Z6500,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3455,Z7812,Z3455,Z3455⟩⟩,⟨⟨(R u7 Z707 7),Z5303,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1743,Z5820,Z1743,Z1743⟩,⟨(R Z2662 u116 116),Z6811,(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3739⟩,⟨⟨(R (R Z966 u67 67) u87 87),(R (R Z5434 u32 32) u96 96),(R (R Z966 u67 67) u87 87),(R (R Z966 u67 67) u87 87)⟩,⟨Z1957,Z6026,Z1957,Z1957⟩,⟨(R u52 Z2885 52),Z6988,(R u52 Z2885 52),(R u52 Z2885 52)⟩,Z4303⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4459 u32 32) u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1002,Z5473,Z1002,Z1002⟩,⟨(R u103 (R u71 Z2018 71) 103),Z6092,(R u103 (R u71 Z2018 71) 103),(R u103 (R u71 Z2018 71) 103)⟩,⟨(R u57 Z2947 57),Z7060,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z341 7),Z5019,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1208 u32 32),(R (R Z5606 u32 32) u96 96),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2237,Z6348,Z2237,Z2237⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7531,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R u76 Z593 76) u92 92),Z5206,(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,⟨Z1484,Z5754,Z1484,Z1484⟩,⟨(R (R Z2450 u79 79) u127 127),Z6602,(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,Z3534⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5346 u32 32) u96 96) u114 114),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u36 Z1825 36),(R Z5853 u114 114),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u52 Z2684 52),Z6890,(R u52 Z2684 52),(R u52 Z2684 52)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4635,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1067,Z5500,Z1067,Z1067⟩,⟨(R (R Z2082 u72 72) u100 100),Z6150,(R (R Z2082 u72 72) u100 100),(R (R Z2082 u72 72) u100 100)⟩,⟨(R u121 Z2963 121),Z7163,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z427 65),Z5064,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1276 121),(R (R (R Z5626 u32 32) u96 96) u114 114),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2269,Z6392,Z2269,Z2269⟩,⟨Z3355,Z7652,Z3355,Z3355⟩⟩,⟨⟨Z644,(R (R Z5242 u32 32) u96 96),Z644,Z644⟩,⟨(R u63 Z1566 63),(R Z5776 u114 114),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R Z2505 u128 128),Z6658,(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3620⟩,⟨⟨Z873,(R Z5384 u114 114),Z873,Z873⟩,⟨(R Z1893 u39 39),Z5926,(R Z1893 u39 39),(R Z1893 u39 39)⟩,⟨Z2766,Z6925,Z2766,Z2766⟩,Z3877⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4933,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R Z1101 u54 54),Z5537,(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨Z2136,Z6208,Z2136,Z2136⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7308,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u76 Z477 76),Z5107,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R (R Z1340 u92 92) u94 94),(R (R Z5645 u32 32) u96 96),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6452,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3422,Z7779,Z3422,Z3422⟩⟩,⟨⟨Z679,Z5281,Z679,Z679⟩,⟨(R u65 Z1695 65),Z5800,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2613,Z6713,Z2613,Z2613⟩,Z3710⟩,⟨⟨(R Z914 u114 114),Z5408,(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z1928,Z5988,Z1928,Z1928⟩,⟨(R u63 Z2834 63),Z6965,(R u63 Z2834 63),(R u63 Z2834 63)⟩,Z4211⟩⟩,⟨⟨⟨Z293,Z4975,Z293,Z293⟩,⟨(R u7 Z1132 7),Z5570,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2194,Z6276,Z2194,Z2194⟩,⟨(R u126 (R u121 Z3155 121) 126),Z7373,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R Z518 u12 12),Z5163,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u28 Z1398 28),Z5728,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R u126 Z2388 126),Z6514,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3470,Z7834,Z3470,Z3470⟩⟩,⟨⟨(R u7 Z716 7),Z5310,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1761 u100 100) u114 114),(R Z5825 u114 114),(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨(R u52 Z2667 52),Z6849,(R u52 Z2667 52),(R u52 Z2667 52)⟩,Z3758⟩,⟨⟨Z971,(R (R Z5438 u32 32) u96 96),Z971,Z971⟩,⟨Z1962,Z6040,Z1962,Z1962⟩,⟨Z2908,Z7004,Z2908,Z2908⟩,(R (R Z4371 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4527,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1020 u92 92) u116 116),Z5483,(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,⟨(R u103 (R u71 Z2023 71) 103),Z6108,(R u103 (R u71 Z2023 71) 103),(R u103 (R u71 Z2023 71) 103)⟩,⟨(R u121 Z2951 121),Z7074,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z387,Z5032,Z387,Z387⟩,⟨(R (R (R Z1232 u72 72) u87 87) u96 96),(R (R (R Z5611 u32 32) u96 96) u114 114),(R (R (R Z1232 u72 72) u87 87) u96 96),(R (R (R Z1232 u72 72) u87 87) u96 96)⟩,⟨Z2241,Z6358,Z2241,Z2241⟩,⟨Z3319,Z7541,Z3319,Z3319⟩⟩,⟨⟨(R (R u76 Z598 76) u92 92),Z5220,(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,⟨(R Z1495 u94 94),Z5759,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2472,Z6626,Z2472,Z2472⟩,Z3550⟩,⟨⟨(R u1 Z830 1),(R (R Z5350 u32 32) u96 96),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u52 (R u36 Z1830 36) 52),(R Z5858 u114 114),(R u52 (R u36 Z1830 36) 52),(R u52 (R u36 Z1830 36) 52)⟩,⟨Z2735,Z6895,Z2735,Z2735⟩,Z3833⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4679 u114 114),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1074 u69 69),Z5506,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R u57 Z2093 57),Z6166,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7193,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z436,Z5071,Z436,Z436⟩,⟨Z1282,(R (R Z5630 u32 32) u96 96),Z1282,Z1282⟩,⟨(R u76 Z2275 76),Z6414,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3375,Z7659,Z3375,Z3375⟩⟩,⟨⟨(R Z650 u69 69),Z5260,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R (R (R Z1600 u79 79) u87 87) u96 96),Z5781,(R (R (R Z1600 u79 79) u87 87) u96 96),(R (R (R Z1600 u79 79) u87 87) u96 96)⟩,⟨(R u57 Z2512 57),Z6674,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3651⟩,⟨⟨Z882,(R Z5391 u114 114),Z882,Z882⟩,⟨(R u103 Z1899 103),Z5954,(R u103 Z1899 103),(R u103 Z1899 103)⟩,⟨Z2771,Z6931,Z2771,Z2771⟩,Z3881⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4942,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1106,Z5548,Z1106,Z1106⟩,⟨(R Z2159 u46 46),Z6220,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u121 Z3047 121),Z7335,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u76 Z481 76),(R (R Z5118 u32 32) u96 96),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u28 Z1349 28),Z5708,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2336,Z6466,Z2336,Z2336⟩,⟨Z3441,Z7788,Z3441,Z3441⟩⟩,⟨⟨Z685,Z5290,Z685,Z685⟩,⟨(R u65 Z1703 65),(R Z5805 u114 114),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2632,Z6732,Z2632,Z2632⟩,Z3716⟩,⟨⟨Z940,(R (R Z5418 u32 32) u96 96),Z940,Z940⟩,⟨(R (R Z1948 u46 46) u54 54),Z6002,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R Z2848 u39 39),Z6974,(R Z2848 u39 39),(R Z2848 u39 39)⟩,(R Z4231 u114 114)⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),(R (R Z4983 u32 32) u96 96),(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R u7 Z1141 7),Z5577,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2206,Z6294,Z2206,Z2206⟩,⟨(R u126 Z3197 126),Z7389,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z535,(R Z5181 u114 114),Z535,Z535⟩,⟨Z1447,Z5733,Z1447,Z1447⟩,⟨(R u126 Z2394 126),Z6524,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3488⟩,⟨⟨(R u7 Z723 7),Z5319,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u36 Z1773 36),Z5830,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u52 Z2671 52),Z6858,(R u52 Z2671 52),(R u52 Z2671 52)⟩,Z3763⟩,⟨⟨Z976,Z5455,Z976,Z976⟩,⟨Z1969,Z6052,Z1969,Z1969⟩,⟨(R (R Z2926 u116 116) u128 128),Z7012,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩,(R Z4399 u114 114)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31289 ok31289)
