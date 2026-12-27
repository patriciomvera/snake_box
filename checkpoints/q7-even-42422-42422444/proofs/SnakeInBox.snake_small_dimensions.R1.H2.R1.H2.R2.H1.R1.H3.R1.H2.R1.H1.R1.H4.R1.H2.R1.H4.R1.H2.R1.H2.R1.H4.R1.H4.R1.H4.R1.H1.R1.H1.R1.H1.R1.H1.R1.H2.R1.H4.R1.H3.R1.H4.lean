import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1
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
private def s36498 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457381) (lf 8191327228716233981974) (lf 57349)) (node (lf 15235063971) (lf 125353386082394) (lf 15235063971) (lf 15235063971)) (node (lf 55530505150531) (lf 1116987273641639980) (lf 55530505150531) (lf 55530505150531)) (node (lf 7315742765) (lf 1144042956669141088) (lf 7315742765) (lf 7315742765))) (node (node (lf 106507) (lf 83571944112152) (lf 8191327236412815376420) (lf 106507)) (node (lf 26941055131685) (lf 8412490000317058220056) (lf 26941055131685) (lf 26941055131685)) (node (lf 59928820162635) (lf 125351037239348) (lf 59928820162635) (lf 59928820162635)) (node (lf 958565) (lf 7969669054559328321544) (lf 958565) (lf 958565))) (node (node (lf 1812111379) (lf 100064618266676) (lf 7969930285327948841008) (lf 1812111379)) (node (lf 12550856883) (lf 1143997876692271128) (lf 12550856883) (lf 12550856883)) (node (lf 66526963769431) (lf 864793388808405050) (lf 66526963769431) (lf 66526963769431)) (node (lf 3260681) (lf 6051225687487578062860) (lf 3260681) (lf 3260681))) (node (node (lf 972878684850667668) (lf 1026922976333217803) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 102816351084699) (lf 6040502300) (lf 102816351084699) (lf 102816351084699)) (node (lf 13134604257418382180388) (lf 9150639008433912496192) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3522871) (lf 8191246162823429537812) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1597573) (lf 3408241) (lf 7305703371390492999706) (lf 1597573)) (node (lf 125905692565637) (lf 126450683084811) (lf 125905692565637) (lf 125905692565637)) (node (lf 12027736546106338197510) (lf 837769590141796404) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 8523735087) (lf 792710508083281932) (lf 8523735087) (lf 8523735087))) (node (node (lf 95117487743109) (lf 9328558108) (lf 882806693175001126) (lf 95117487743109)) (node (lf 96768634470540) (lf 1143997876691959832) (lf 96768634470540) (lf 96768634470540)) (node (lf 7449731147) (lf 837769592020877366) (lf 7449731147) (lf 7449731147)) (node (lf 17114783975) (lf 8191102041038283653128) (lf 17114783975) (lf 17114783975))) (node (node (lf 29139004497941) (lf 6442876935) (lf 972891881070067792) (lf 29139004497941)) (node (lf 11437512784544503578662) (lf 94561490010140) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 12765696388194831515674) (lf 1035930175722405946) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3227925) (lf 828753600296828940) (lf 3227925) (lf 3227925))) (node (node (lf 837756402512576650) (lf 105562445135936) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 96111964126363120197550110) (lf 139646433230876) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 13208400242012120989734) (lf 1117018059967332428) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3547567) (lf 828752501456273430) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1409392645) (lf 3539321) (lf 7305658340891777351716) (lf 1409392645)) (node (lf 819750800901554310) (lf 1144039658738401380) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14564335813) (lf 1035930175722176564) (lf 14564335813) (lf 14564335813)) (node (lf 1144045712428351662) (lf 101166479269930) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 1433745) (lf 6442680331) (lf 7969885243834116915238) (lf 1433745)) (node (lf 12819243183) (lf 8412553050711841521688) (lf 12819243183) (lf 12819243183)) (node (lf 6510223437) (lf 100062001201206) (lf 6510223437) (lf 6510223437)) (node (lf 136904768684216) (lf 7305766411889671651336) (lf 136904768684216) (lf 136904768684216))) (node (node (lf 84023517546408279848181766) (lf 100064886882358) (lf 8781623061066245931070) (lf 84023517546408279848181766)) (node (lf 105015642742935) (lf 136347495333916) (lf 105015642742935) (lf 105015642742935)) (node (lf 105785658228184424395685918) (lf 9371981919621785370682) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3178785) (lf 6272568606372032331796) (lf 3178785) (lf 3178785))) (node (node (lf 6375858207) (lf 6443073547) (lf 6375858207) (lf 6375858207)) (node (lf 7084410014100092207262) (lf 94564442865708) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 9076870068535266394310) (lf 136347495694422) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3391821) (lf 7674611229068567592982) (lf 3391821) (lf 3391821)))) (node (node (node (lf 73735) (lf 3539327) (lf 8781442902787499622436) (lf 73735)) (node (lf 58827831877675) (lf 83566373601304) (lf 58827831877675) (lf 58827831877675)) (node (lf 1663051) (lf 126450682921012) (lf 1663051) (lf 1663051)) (node (lf 974899) (lf 7674476113383164837896) (lf 974899) (lf 974899))) (node (node (lf 5435957261) (lf 819749693805658123) (lf 7969930282029413957674) (lf 5435957261)) (node (lf 401425) (lf 1035911484024651800) (lf 401425) (lf 401425)) (node (lf 14564237461) (lf 1144014369366687798) (lf 14564237461) (lf 14564237461)) (node (lf 140203773386943) (lf 828743704692031500) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1677893641) (lf 1053942375476805643) (lf 1071984267951456326) (lf 1677893641)) (node (lf 1116998273120780440) (lf 1026922976333217820) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 6778806339) (lf 105559559454784) (lf 6778806339) (lf 6778806339)) (node (lf 3260715) (lf 6125057704176870785044) (lf 3260715) (lf 3260715))) (node (node (lf 6510092313) (lf 125351037157387) (lf 6510092313) (lf 6510092313)) (node (lf 4765294659) (lf 864785691555921964) (lf 4765294659) (lf 4765294659)) (node (lf 109412288176133265261609034) (lf 1053967664244621402) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3440987) (lf 127555698081814) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 155655) (lf 3424615) (lf 6125057707475405668378) (lf 155655)) (node (lf 12013887651) (lf 128651921014874) (lf 12013887651) (lf 12013887651)) (node (lf 1459221259480481796) (lf 1116987273641672748) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7315693645) (lf 9371981942711529554020) (lf 7315693645) (lf 7315693645))) (node (node (lf 1155211) (lf 83571944194072) (lf 828755801064947750) (lf 1155211)) (node (lf 26941055082509) (lf 9371720692151699734552) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535388872717) (lf 139646433230900) (lf 44535388872717) (lf 44535388872717)) (node (lf 8121147495) (lf 6125057697579801018376) (lf 8121147495) (lf 8121147495))) (node (node (lf 10134659219) (lf 102258474123275) (lf 1071984266475061296) (lf 10134659219)) (node (lf 12550824083) (lf 1116976278525444120) (lf 12550824083) (lf 12550824083)) (node (lf 1549291054346977304) (lf 8486367067296275890234) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 3244301) (lf 828747003226963980) (lf 3244301) (lf 3244301))) (node (node (lf 1269787) (lf 1035930178205564986) (lf 1269787) (lf 1269787)) (node (lf 102816283967642) (lf 136347495612444) (lf 102816283967642) (lf 102816283967642)) (node (lf 127558718603428) (lf 128649974693964) (lf 127558718603428) (lf 127558718603428)) (node (lf 3473723) (lf 8781587009179482718228) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1204363) (lf 3506545) (lf 8781505947684724785178) (lf 1204363)) (node (lf 125355399856260) (lf 136347495694343) (lf 125355399856260) (lf 125355399856260)) (node (lf 15503777987) (lf 100061598367796) (lf 15503777987) (lf 15503777987)) (node (lf 110621361574202983892762670) (lf 972854493581082636) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 94567463469188) (lf 102258473926667) (lf 972878685722574886) (lf 94567463469188)) (node (lf 3288719403) (lf 819738700836945944) (lf 3288719403) (lf 3288719403)) (node (lf 14027448523) (lf 8486340043499488362550) (lf 14027448523) (lf 14027448523)) (node (lf 2039929) (lf 7010528434717234380808) (lf 2039929) (lf 2039929))) (node (node (lf 10268876933) (lf 126452897726516) (lf 1071975470918910040) (lf 10268876933)) (node (lf 105015777091763) (lf 94564442800156) (lf 105015777091763) (lf 105015777091763)) (node (lf 69825498701915) (lf 1026922976333479994) (lf 69825498701915) (lf 69825498701915)) (node (lf 3227927) (lf 7969786150348663422988) (lf 3227927) (lf 3227927))) (node (node (lf 1946329101) (lf 1035933476472012864) (lf 1946329101) (lf 1946329101)) (node (lf 106115691405487) (lf 1144039658134208540) (lf 106115691405487) (lf 106115691405487)) (node (lf 135805726957799) (lf 1117021358502264908) (lf 135805726957799) (lf 135805726957799)) (node (lf 3260741) (lf 8191093041535610290198) (lf 3260741) (lf 3260741)))) (node (node (node (lf 4630683653) (lf 3391869) (lf 6494019616045590200356) (lf 4630683653)) (node (lf 8486322024707295297670) (lf 1117019159478976523) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14564237449) (lf 105558217064500) (lf 14564237449) (lf 14564237449)) (node (lf 202317522370640) (lf 122058139721822) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 1695883) (lf 126452897726492) (lf 8191327237512327004198) (lf 1695883)) (node (lf 16040452267) (lf 864774696439644184) (lf 16040452267) (lf 16040452267)) (node (lf 1728595) (lf 1116992771199696950) (lf 1728595) (lf 1728595)) (node (lf 1007675) (lf 7674737322161552801800) (lf 1007675) (lf 1007675))) (node (node (lf 100615985488019) (lf 100061598367751) (lf 8781587035567761784900) (lf 100615985488019)) (node (lf 7010591510958326464662) (lf 100061329932316) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 17047478430) (lf 105558888251456) (lf 17047478430) (lf 17047478430)) (node (lf 3293473) (lf 7674521155976508391444) (lf 3293473) (lf 3293473))) (node (node (lf 12819095703) (lf 128649974611979) (lf 12819095703) (lf 12819095703)) (node (lf 9371810785588483047582) (lf 1116987273641361452) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 9076870068535266164902) (lf 1144039658134208598) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3211601) (lf 7231916392896497319958) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1122439) (lf 136348770959367) (lf 972878685588357156) (lf 1122439)) (node (lf 90068884532267569981440010) (lf 83568655302680) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 58829040083011) (lf 6040502324) (lf 58829040083011) (lf 58829040083011)) (node (lf 811091) (lf 6124985639985762959368) (lf 811091) (lf 811091))) (node (node (lf 401425) (lf 864785690750451723) (lf 936849889374634032) (lf 401425)) (node (lf 105564995961004) (lf 83568924213272) (lf 105564995961004) (lf 105564995961004)) (node (lf 52232775721031) (lf 1116992771199860790) (lf 52232775721031) (lf 52232775721031)) (node (lf 140203706269886) (lf 7453151215494289850380) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 84122774184073) (lf 1144014369970962486) (lf 1071984268219891786) (lf 84122774184073)) (node (lf 1531963) (lf 105559156588572) (lf 1531963) (lf 1531963)) (node (lf 15369789635) (lf 1116998268757950528) (lf 15369789635) (lf 15369789635)) (node (lf 3440941) (lf 7674584206371291693076) (lf 3440941) (lf 3440941))) (node (node (lf 10625756967207314882576) (lf 126453166162006) (lf 10625756967207314882576) (lf 10625756967207314882576)) (node (lf 6644392003) (lf 8412580083304722071596) (lf 6644392003) (lf 6644392003)) (node (lf 131407411962059) (lf 1117019159478976602) (lf 131407411962059) (lf 131407411962059)) (node (lf 3277151) (lf 7674701301061115166742) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 286739) (lf 3391851) (lf 7231862351899992031258) (lf 286739)) (node (lf 3557072931) (lf 136348502523994) (lf 3557072931) (lf 3557072931)) (node (lf 1876165) (lf 1116987273641721900) (lf 1876165) (lf 1876165)) (node (lf 7449960551) (lf 9150639029324633423974) (lf 7449960551) (lf 7449960551))) (node (node (lf 42334217707533) (lf 1035911486507892760) (lf 7231916401692590342182) (lf 42334217707533)) (node (lf 11068532857727317475340) (lf 83567984410648) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 12249124497688531337228) (lf 1144039658134208564) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 8523800663) (lf 7969732104954111623176) (lf 8523800663) (lf 8523800663))) (node (node (lf 10403111059) (lf 5100699655) (lf 972885284000301124) (lf 10403111059)) (node (lf 11363716796102272647188) (lf 9150611964845915668504) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1777817) (lf 102261024456762) (lf 1777817) (lf 1777817)) (node (lf 3211535) (lf 7674539165976971395084) (lf 3211535) (lf 3211535))) (node (node (lf 50031738707987) (lf 1144016568389681163) (lf 50031738707987) (lf 50031738707987)) (node (lf 35738356244527) (lf 126450683035676) (lf 35738356244527) (lf 35738356244527)) (node (lf 1892455) (lf 136347495645260) (lf 1892455) (lf 1892455)) (node (lf 3244351) (lf 6125012669280108625942) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1597587) (lf 3473779) (lf 7674755346455666966554) (lf 1597587)) (node (lf 3691307043) (lf 139646433230859) (lf 3691307043) (lf 3691307043)) (node (lf 15637995717) (lf 1053942375476805684) (lf 15637995717) (lf 15637995717)) (node (lf 140203773485263) (lf 101165405528090) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 385031) (lf 5100503051) (lf 7305766428382346068006) (lf 385031)) (node (lf 3154468903) (lf 8486322012608304431128) (lf 3154468903) (lf 3154468903)) (node (lf 13893198023) (lf 864791190053584950) (lf 13893198023) (lf 13893198023)) (node (lf 206716307144792) (lf 8191147077034557440008) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 47830836387863) (lf 136348770959412) (lf 7969885257028256448574) (lf 47830836387863)) (node (lf 105015777091735) (lf 100059182432284) (lf 105015777091735) (lf 105015777091735)) (node (lf 52232909938767) (lf 1144016568389943354) (lf 52232909938767) (lf 52232909938767)) (node (lf 3162395) (lf 7674737324360576057356) (lf 3162395) (lf 3162395))) (node (node (lf 253975) (lf 1116998268757737483) (lf 253975) (lf 253975)) (node (lf 140200686117047) (lf 1144042956669141020) (lf 140200686117047) (lf 140200686117047)) (node (lf 135805324288167) (lf 125351037190230) (lf 135805324288167) (lf 135805324288167)) (node (lf 3227975) (lf 7010510428015306260502) (lf 3227975) (lf 3227975)))) (node (node (node (lf 13221568645) (lf 3506557) (lf 828759099465662500) (lf 13221568645)) (node (lf 3288637449) (lf 1144040758518464614) (lf 3288637449) (lf 3288637449)) (node (lf 15638077577) (lf 1026926274868150324) (lf 15638077577) (lf 15638077577)) (node (lf 202317387923504) (lf 999913474338046032) (lf 202317387923504) (lf 202317387923504))) (node (node (lf 1433759) (lf 136347495137287) (lf 1071984265803972646) (lf 1433759)) (node (lf 1450033) (lf 8412580072309605793816) (lf 1450033) (lf 1450033)) (node (lf 6107586627) (lf 1026920777310191670) (lf 6107586627) (lf 6107586627)) (node (lf 69826438225983) (lf 8191327221019652587528) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 819742003801809030) (lf 100062001020939) (lf 8781560015069509140550) (lf 819742003801809030)) (node (lf 9076653869361651826838) (lf 1035927976698888220) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332690018385) (lf 1116998268757835840) (lf 53332690018385) (lf 53332690018385)) (node (lf 3309863) (lf 6125012668180596998164) (lf 3309863) (lf 3309863))) (node (node (lf 6509813789) (lf 136348770959436) (lf 6509813789) (lf 6509813789)) (node (lf 175926223028272) (lf 8412535047308448284716) (lf 175926223028272) (lf 175926223028272)) (node (lf 16712016103) (lf 1117021358502264918) (lf 16712016103) (lf 16712016103)) (node (lf 3359063) (lf 8191147084731138834454) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1122313) (lf 83571943833624) (lf 8191237164420267802660) (lf 1122313)) (node (lf 129204227498147) (lf 1035911484024258584) (lf 129204227498147) (lf 129204227498147)) (node (lf 99740291233317385855918090) (lf 128649974693940) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2023651) (lf 8191020976244990836744) (lf 2023651) (lf 2023651))) (node (node (lf 11879456909) (lf 94564040146955) (lf 7305793455477668479024) (lf 11879456909)) (node (lf 1466419) (lf 1053925882802651160) (lf 1466419) (lf 1466419)) (node (lf 52232641470487) (lf 9150611981338590085174) (lf 52232641470487) (lf 52232641470487)) (node (lf 3318163) (lf 1044916486805815308) (lf 3318163) (lf 3318163))) (node (node (lf 119307280507017) (lf 102259682131979) (lf 1071984268622544976) (lf 119307280507017)) (node (lf 32439015923739) (lf 1144019866924613660) (lf 32439015923739) (lf 32439015923739)) (node (lf 15504007331) (lf 1116998268757999680) (lf 15504007331) (lf 15504007331)) (node (lf 3391797) (lf 828753600833699860) (lf 3391797) (lf 3391797))) (node (node (lf 2885984291) (lf 136347495612427) (lf 2885984291) (lf 2885984291)) (node (lf 15235326147) (lf 94564443062316) (lf 15235326147) (lf 15235326147)) (node (lf 130857656139978) (lf 1144050653250650202) (lf 130857656139978) (lf 130857656139978)) (node (lf 3408225) (lf 7453367393773962166294) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1106053) (lf 3285391) (lf 1044926383350136858) (lf 1106053)) (node (lf 6778363941) (lf 139646433181707) (lf 6778363941) (lf 6778363941)) (node (lf 1630279) (lf 9371981911925203976236) (lf 1630279) (lf 1630279)) (node (lf 8523735143) (lf 999873891919446024) (lf 8523735143) (lf 8523735143))) (node (node (lf 80999653353768227677749252) (lf 94560953008139) (lf 8191147093527231856678) (lf 80999653353768227677749252)) (node (lf 95119232770189) (lf 1026904284635496472) (lf 95119232770189) (lf 95119232770189)) (node (lf 6376005711) (lf 1117021358502264884) (lf 6376005711) (lf 6376005711)) (node (lf 7986667575) (lf 6494001586253917896712) (lf 7986667575) (lf 7986667575))) (node (node (lf 14161240211) (lf 5771788299) (lf 999907981276201030) (lf 14161240211)) (node (lf 30239992635415) (lf 9371981900930087698456) (lf 30239992635415) (lf 30239992635415)) (node (lf 50033349713947) (lf 1144016568389828666) (lf 50033349713947) (lf 50033349713947)) (node (lf 3326223) (lf 828752500785184780) (lf 3326223) (lf 3326223))) (node (node (lf 85232590957989897410068490) (lf 105558888153099) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 69823350956063) (lf 125351037239324) (lf 69823350956063) (lf 69823350956063)) (node (lf 65427854647335) (lf 136347495694412) (lf 65427854647335) (lf 65427854647335)) (node (lf 3375425) (lf 1044919786011836438) (lf 3375425) (lf 3375425)))) (node (node (node (lf 872488965) (lf 3424633) (lf 6494001601647080685604) (lf 872488965)) (node (lf 56628540203047) (lf 1053967666190827620) (lf 56628540203047) (lf 56628540203047)) (node (lf 14027382921) (lf 102260353220660) (lf 14027382921) (lf 14027382921)) (node (lf 1144045712696983758) (lf 101166076616740) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 81605370723245044590002182) (lf 9328836636) (lf 8781505954281794551846) (lf 81605370723245044590002182)) (node (lf 7449468967) (lf 837753098675372056) (lf 7449468967) (lf 7449468967)) (node (lf 16040714439) (lf 8633941017687197483062) (lf 16040714439) (lf 16040714439)) (node (lf 136905708339416) (lf 909828288926007304) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 47832447049751) (lf 837769590141796363) (lf 7969930293024530235454) (lf 47832447049751)) (node (lf 135802102669463) (lf 6040223772) (lf 135802102669463) (lf 135802102669463)) (node (lf 69825364418639) (lf 8634103149472806371386) (lf 69825364418639) (lf 69825364418639)) (node (lf 3293467) (lf 1071984264059142156) (lf 3293467) (lf 3293467))) (node (node (lf 4228112411) (lf 9060401228) (lf 4228112411) (lf 4228112411)) (node (lf 105015911309471) (lf 864785690750517292) (lf 105015911309471) (lf 105015911309471)) (node (lf 127008828350631) (lf 139646433181782) (lf 127008828350631) (lf 127008828350631)) (node (lf 3162443) (lf 8191102048734865047574) (lf 3162443) (lf 3162443)))) (node (node (node (lf 11074183301) (lf 3408255) (lf 7674638258362913259556) (lf 11074183301)) (node (lf 162730942431240) (lf 1144042956669141003) (lf 162730942431240) (lf 162730942431240)) (node (lf 1044949476048404616) (lf 5771984948) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 958515) (lf 6051162634893771505672) (lf 958515) (lf 958515))) (node (node (lf 1187857) (lf 139647037456412) (lf 999900283755282474) (lf 1187857)) (node (lf 4362477613) (lf 9371810764144247308312) (lf 4362477613) (lf 4362477613)) (node (lf 1728709) (lf 100062001315894) (lf 1728709) (lf 1728709)) (node (lf 14093884496544365527102) (lf 6051198665889813790732) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 13745439023113) (lf 1026920779927552054) (lf 8191327255104513048646) (lf 13745439023113)) (node (lf 136901614297241) (lf 864793387331960860) (lf 136901614297241) (lf 136901614297241)) (node (lf 1585320401457315920) (lf 1035933474257289280) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3522857) (lf 7231817312605183361044) (lf 3522857) (lf 3522857))) (node (node (lf 4362313745) (lf 9060483158) (lf 4362313745) (lf 4362313745)) (node (lf 12953567408) (lf 837764094731173932) (lf 12953567408) (lf 12953567408)) (node (lf 59930564976683) (lf 128649974775898) (lf 59930564976683) (lf 59930564976683)) (node (lf 3277145) (lf 909828289865531414) (lf 3277145) (lf 3277145)))) (node (node (node (lf 10268778629) (lf 837753102634795032) (lf 1044943976207532068) (lf 10268778629)) (node (lf 8633859947400709554314) (lf 774702702281457688) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 128656686538890) (lf 126450683035700) (lf 128656686538890) (lf 128656686538890)) (node (lf 1859763) (lf 6272568599774962565128) (lf 1859763) (lf 1859763))) (node (node (lf 14027202705) (lf 1026915282369413164) (lf 7969885249331675054128) (lf 14027202705)) (node (lf 3557187603) (lf 1026904284635807768) (lf 3557187603) (lf 3557187603)) (node (lf 103367511432038939215151174) (lf 9150639002936354357302) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3383707) (lf 828744804203675660) (lf 3383707) (lf 3383707))) (node (node (lf 119309428007061) (lf 102263641817146) (lf 119309428007061) (lf 119309428007061)) (node (lf 11585104749883086422042) (lf 126450682920988) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1876069) (lf 9150611986836148224064) (lf 1876069) (lf 1876069)) (node (lf 3359031) (lf 999900282278887444) (lf 3359031) (lf 3359031))) (node (node (lf 6644097059) (lf 139647305891926) (lf 6644097059) (lf 6644097059)) (node (lf 14161633475) (lf 1144008871808434220) (lf 14161633475) (lf 14161633475)) (node (lf 1071985919098699946) (lf 1144039658134208608) (lf 1071985919098699946) (lf 1071985919098699946)) (node (lf 3514795) (lf 7674755344256643710998) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 90117) (lf 3539301) (lf 8781623039076013375510) (lf 90117)) (node (lf 11476983971) (lf 125351037190155) (lf 11476983971) (lf 11476983971)) (node (lf 55530505150469) (lf 94564443177004) (lf 55530505150469) (lf 55530505150469)) (node (lf 893029) (lf 1144050653250650208) (lf 893029) (lf 893029))) (node (node (lf 221195) (lf 83572212547608) (lf 8781623046772594769956) (lf 221195)) (node (lf 26941055131661) (lf 8486276976612030644248) (lf 26941055131661) (lf 26941055131661)) (node (lf 44535388921869) (lf 126450683084852) (lf 44535388921869) (lf 44535388921869)) (node (lf 958517) (lf 8191029983444245594120) (lf 958517) (lf 958517))) (node (node (lf 1812127763) (lf 100059182432267) (lf 8191327243009885143088) (lf 1812127763)) (node (lf 12282388643) (lf 1026904284635856920) (lf 12282388643) (lf 12282388643)) (node (lf 53332287348761) (lf 864793389076840506) (lf 53332287348761) (lf 53332287348761)) (node (lf 3326217) (lf 6125012663782550487052) (lf 3326217) (lf 3326217))) (node (node (lf 7969822186296669536392) (lf 1026922978950807610) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 104466155454634) (lf 6443155484) (lf 104466155454634) (lf 104466155454634)) (node (lf 128108474425509) (lf 9372062987713613070400) (lf 128108474425509) (lf 128108474425509)) (node (lf 3359035) (lf 8781541973183208931348) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1204359) (lf 3441009) (lf 7969786158045244817434) (lf 1204359)) (node (lf 94569074278532) (lf 126453166162016) (lf 94569074278532) (lf 94569074278532)) (node (lf 12027736550504854511622) (lf 864791188308672564) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 69826438324327) (lf 792710508485935116) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 774698310208405636) (lf 100064618266652) (lf 891813892429758502) (lf 774698310208405636)) (node (lf 95119165653132) (lf 6863008534118911098904) (lf 95119165653132) (lf 95119165653132)) (node (lf 6375989319) (lf 837769592289312822) (lf 6375989319) (lf 6375989319)) (node (lf 17114783927) (lf 1044926382142177288) (lf 17114783927) (lf 17114783927))) (node (node (lf 29139004465157) (lf 9060483124) (lf 999913478834339920) (lf 29139004465157)) (node (lf 11437512784544503578646) (lf 864785690750451740) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 104576584825607806998102042) (lf 1116994970223034426) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3277077) (lf 7969741114352389636108) (lf 3277077) (lf 3277077))) (node (node (lf 1946378261) (lf 105562176749632) (lf 1946378261) (lf 1946378261)) (node (lf 96114251527134608588390430) (lf 1035953265466703900) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 131407277777123) (lf 1144039658134208588) (lf 131407277777123) (lf 131407277777123)) (node (lf 3178821) (lf 7305649325995941199894) (lf 3178821) (lf 3178821)))) (node (node (node (lf 2483134469) (lf 3187075) (lf 7674593222366639472676) (lf 2483134469)) (node (lf 1035923583015338118) (lf 1144039658134208523) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 15638077637) (lf 1053944574500094004) (lf 15638077637) (lf 15638077637)) (node (lf 9372022478413690945710) (lf 101166881873968) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1695889) (lf 9328918556) (lf 8191246172719034187814) (lf 1695889)) (node (lf 16040468655) (lf 8486340027006813945880) (lf 16040468655) (lf 16040468655)) (node (lf 5436448785) (lf 1026920777310109750) (lf 5436448785) (lf 5436448785)) (node (lf 1040507) (lf 8191210127429340741640) (lf 1040507) (lf 1040507))) (node (node (lf 84023517546408279781031942) (lf 100064618528822) (lf 1071984267414585406) (lf 84023517546408279781031942)) (node (lf 135802505322663) (lf 837769590141796380) (lf 135802505322663) (lf 135802505322663)) (node (lf 105785658223678075989245982) (lf 9150639005135377612858) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3211553) (lf 6493929535256949604372) (lf 3211553) (lf 3211553))) (node (node (lf 10671579287) (lf 125353386082380) (lf 10671579287) (lf 10671579287)) (node (lf 9371810785588751548590) (lf 1026915279751774252) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 9076870068535266394278) (lf 1035953265466703958) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3457357) (lf 8781415873493153955862) (lf 3457357) (lf 3457357)))) (node (node (node (lf 188423) (lf 83571943604235) (lf 891813892295540772) (lf 188423)) (node (lf 90067113590792198824411146) (lf 819738698689249304) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 50033081294923) (lf 128649974612020) (lf 50033081294923) (lf 50033081294923)) (node (lf 1007715) (lf 5534689829625983565832) (lf 1007715) (lf 1007715))) (node (node (lf 139273) (lf 819749699509993516) (lf 8781623050071129653290) (lf 139273)) (node (lf 106114751783085) (lf 1053925882802569240) (lf 106114751783085) (lf 106114751783085)) (node (lf 1613973) (lf 1026920777310273590) (lf 1613973) (lf 1613973)) (node (lf 140204243271902) (lf 7010429357724455305228) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 5972893717) (lf 1053942377691824182) (lf 7969930299621600002122) (lf 5972893717)) (node (lf 136351858475160) (lf 1116994970222805020) (lf 136351858475160) (lf 136351858475160)) (node (lf 7181492323) (lf 1026926274868363328) (lf 7181492323) (lf 7181492323)) (node (lf 3309867) (lf 6493992585651732906004) (lf 3309867) (lf 3309867))) (node (node (lf 6510092305) (lf 125353654517846) (lf 6510092305) (lf 6510092305)) (node (lf 5033730115) (lf 864785692227010604) (lf 5033730115) (lf 5033730115)) (node (lf 109412288176133265261609002) (lf 1117018059967332442) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3473755) (lf 1071957876451164182) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 155659) (lf 3457383) (lf 6272631660065350516762) (lf 155659)) (node (lf 15235113123) (lf 128649974726667) (lf 15235113123) (lf 15235113123)) (node (lf 1614019) (lf 1144008871808548908) (lf 1614019) (lf 1614019)) (node (lf 7315693613) (lf 9150639028225121796196) (lf 7315693613) (lf 7315693613))) (node (node (lf 1269899) (lf 83569326358539) (lf 1044928583178731558) (lf 1269899)) (node (lf 11068262641749675245580) (lf 819738698689445912) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 12249124497688531386436) (lf 1035953265466703924) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 8121147479) (lf 6493992579054663139336) (lf 8121147479) (lf 8121147479))) (node (node (lf 10403094675) (lf 102263909990452) (lf 936853188446388286) (lf 10403094675)) (node (lf 837769598262853778) (lf 1143997876692320280) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1549304248486510616) (lf 9150449853951027707962) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 3293453) (lf 7010456379322219577356) (lf 3293453) (lf 3293453))) (node (node (lf 50029725442067) (lf 1053944576715079738) (lf 50029725442067) (lf 50029725442067)) (node (lf 855786745484361882) (lf 139646433148956) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1044961022799544484) (lf 136347495612492) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3506491) (lf 8191327227616722354196) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1335435) (lf 3359091) (lf 7674737332057157451802) (lf 1335435)) (node (lf 1026915284114751620) (lf 136348502524000) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1035941177349128326) (lf 100062001020980) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 140203773485287) (lf 999876090942701580) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 385041) (lf 102263909990428) (lf 999900283486847014) (lf 385041)) (node (lf 3288719399) (lf 819738701105381400) (lf 3288719399) (lf 3288719399)) (node (lf 14027448519) (lf 9150422830154240180278) (lf 14027448519) (lf 14027448519)) (node (lf 1693419988264583256) (lf 828759097586614280) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 83572884127876) (lf 126450682724363) (lf 1071978769453793374) (lf 83572884127876)) (node (lf 101717107957927) (lf 1026915279751708700) (lf 101717107957927) (lf 101717107957927)) (node (lf 69825498701911) (lf 1035930175722438714) (lf 69825498701911) (lf 69825498701911)) (node (lf 3277079) (lf 972878683977744396) (lf 3277079) (lf 3277079))) (node (node (lf 1279038238836817932) (lf 1035933474257109003) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 106115691405471) (lf 1117019159478976540) (lf 106115691405471) (lf 106115691405471)) (node (lf 131407277777095) (lf 1144042956669141068) (lf 131407277777095) (lf 131407277777095)) (node (lf 3342661) (lf 1044925283570057238) (lf 3342661) (lf 3342661)))) (node (node (node (lf 9463472261) (lf 3416479) (lf 828755800930730020) (lf 9463472261)) (node (lf 3288653861) (lf 1117019160754192486) (lf 3288653861) (lf 3288653861)) (node (lf 15637979273) (lf 105558888153140) (lf 15637979273) (lf 15637979273)) (node (lf 202317522370608) (lf 15570763899) (lf 202317522370608) (lf 202317522370608))) (node (node (lf 1302663) (lf 126450682527755) (lf 1044953871946547238) (lf 1302663)) (node (lf 12819226791) (lf 864774697110732824) (lf 12819226791) (lf 12819226791)) (node (lf 6107619411) (lf 1144014369366573110) (lf 6107619411) (lf 6107619411)) (node (lf 1007725) (lf 8191246156226359771144) (lf 1007725) (lf 1007725))) (node (node (lf 6715326495144419672198) (lf 100064618561590) (lf 8781650085962545086532) (lf 6715326495144419672198)) (node (lf 9076653869361651925158) (lf 100061598367772) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 139652943691934) (lf 1026926274868248640) (lf 139652943691934) (lf 139652943691934)) (node (lf 3162407) (lf 7969669061156398088212) (lf 3162407) (lf 3162407))) (node (node (lf 14966579351) (lf 128652189450316) (lf 14966579351) (lf 14966579351)) (node (lf 9371806279240076607646) (lf 1144008871808237612) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 9076870067985174806694) (lf 1053968763756265558) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3244369) (lf 7305703369191469744150) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1237127) (lf 136348502523915) (lf 999900283352629284) (lf 1237127)) (node (lf 102816082665643) (lf 83568923738136) (lf 102816082665643) (lf 102816082665643)) (node (lf 58829979623499) (lf 6443155508) (lf 58829979623499) (lf 58829979623499)) (node (lf 811059) (lf 6493920521460625080328) (lf 811059) (lf 811059))) (node (node (lf 663569) (lf 94567328743468) (lf 972878686393663536) (lf 663569)) (node (lf 97318457409680) (lf 83569326866456) (lf 97318457409680) (lf 97318457409680)) (node (lf 52232775720983) (lf 1144014369366736950) (lf 52232775720983) (lf 52232775720983)) (node (lf 1148553160883421374) (lf 7674512144379207122956) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 101715094462613) (lf 1144014370239397942) (lf 8191327260602071187536) (lf 101715094462613)) (node (lf 34638576115755) (lf 1026926274868150300) (lf 34638576115755) (lf 34638576115755)) (node (lf 15369789603) (lf 1144019866924826688) (lf 15369789603) (lf 15369789603)) (node (lf 3457325) (lf 7969732111551181389844) (lf 3457325) (lf 3457325))) (node (node (lf 10625756967207314849808) (lf 128649974693899) (lf 10625756967207314849808) (lf 10625756967207314849808)) (node (lf 13356277955) (lf 9150449846254446313516) (lf 13356277955) (lf 13356277955)) (node (lf 131407411962027) (lf 1144040757645852762) (lf 131407411962027) (lf 131407411962027)) (node (lf 3318163) (lf 7969849206241004863510) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 548883) (lf 3441003) (lf 7969732114849716273178) (lf 548883)) (node (lf 6778298403) (lf 136347495645195) (lf 6778298403) (lf 6778298403)) (node (lf 1613957) (lf 9150611975841031946284) (lf 1613957) (lf 1613957)) (node (lf 8523735147) (lf 9371999958209550696550) (lf 8523735147) (lf 8523735147))) (node (node (lf 42333143932933) (lf 1116976279532273688) (lf 7305703377987562766374) (lf 42333143932933)) (node (lf 11068532859376786243596) (lf 83568655499288) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1695823) (lf 1053968763756265524) (lf 1695823) (lf 1695823)) (node (lf 8523800631) (lf 8191093033839028895752) (lf 8523800631) (lf 8523800631))) (node (node (lf 12013723795) (lf 5100699659) (lf 999906881764573252) (lf 12013723795)) (node (lf 1387172460461588500) (lf 9371972893730832941080) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 16711884953) (lf 1026922976333365306) (lf 16711884953) (lf 16711884953)) (node (lf 3244303) (lf 7969687071156861091852) (lf 3244303) (lf 3244303))) (node (node (lf 85231410240267290920763402) (lf 1144016569262653498) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 69823350956091) (lf 128649974726684) (lf 69823350956091) (lf 69823350956091)) (node (lf 61029808365639) (lf 139646433181772) (lf 61029808365639) (lf 61029808365639)) (node (lf 3277119) (lf 828747003898052630) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1597603) (lf 3252619) (lf 8191291202118238208026) (lf 1597603)) (node (lf 6912532515) (lf 139647305891936) (lf 6912532515) (lf 6912532515)) (node (lf 13356277897) (lf 1116992771199516724) (lf 13356277897) (lf 13356277897)) (node (lf 140203773485231) (lf 999883787524096026) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 385055) (lf 9328754716) (lf 7969849215037097885734) (lf 385055)) (node (lf 4228243499) (lf 8633895965198249279512) (lf 4228243499) (lf 4228243499)) (node (lf 14966972619) (lf 864791190456238134) (lf 14966972619) (lf 14966972619)) (node (lf 136905775456473) (lf 1044931879700398088) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 47832447000599) (lf 139647037456436) (lf 8191246185913173721150) (lf 47832447000599)) (node (lf 135802505339063) (lf 105557411659804) (lf 135802505339063) (lf 135802505339063)) (node (lf 69825364451415) (lf 1026922976333529146) (lf 69825364451415) (lf 69825364451415)) (node (lf 3195163) (lf 8191291194421656813580) (lf 3195163) (lf 3195163))) (node (node (lf 516127) (lf 1116998270033264704) (lf 516127) (lf 516127)) (node (lf 140200686117039) (lf 1144050653250650140) (lf 140200686117039) (lf 140200686117039)) (node (lf 128108608413863) (lf 126450683035734) (lf 128108608413863) (lf 128108608413863)) (node (lf 3260743) (lf 7305658333195195957270) (lf 3260743) (lf 3260743)))) (node (node (node (lf 10000375941) (lf 3539325) (lf 7231916400593078714404) (lf 10000375941)) (node (lf 162730942447652) (lf 1117021358502264839) (lf 162730942447652) (lf 162730942447652)) (node (lf 15638143113) (lf 1035933474257109044) (lf 15638143113) (lf 15638143113)) (node (lf 974965) (lf 1071978764957499486) (lf 974965) (lf 974965))) (node (node (lf 1695903) (lf 136348502523932) (lf 7969786166841337839658) (lf 1695903)) (node (lf 35737416622125) (lf 8486367048604578218008) (lf 35737416622125) (lf 35737416622125)) (node (lf 1728707) (lf 1035927976699150390) (lf 1728707) (lf 1728707)) (node (lf 14093884496544902529118) (lf 8781650052977196253192) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 819742003734659206) (lf 100064887046198) (lf 7969930297422576746566) (lf 819742003734659206)) (node (lf 9076653868811560468630) (lf 1053942375476805660) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510338137) (lf 1144019866924712000) (lf 6510338137) (lf 6510338137)) (node (lf 3375401) (lf 6272586620770541846548) (lf 3375401) (lf 3375401))) (node (node (lf 6509813785) (lf 139646433067019) (lf 6509813785) (lf 6509813785)) (node (lf 106115691389105) (lf 8633895976193365557292) (lf 106115691389105) (lf 106115691389105)) (node (lf 16712016101) (lf 1144050653250650198) (lf 16712016101) (lf 16712016101)) (node (lf 3408215) (lf 8781442895090918227990) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1677795333) (lf 83572212269080) (lf 7674737337554715590692) (lf 1677795333)) (node (lf 129205167038635) (lf 1053925882802176024) (lf 129205167038635) (lf 129205167038635)) (node (lf 99740291233317385788735498) (lf 136347495612468) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2023635) (lf 5682272789415183171592) (lf 2023635) (lf 2023635))) (node (node (lf 14026940557) (lf 94567328858156) (lf 7969876242132420296752) (lf 14026940557)) (node (lf 3691421747) (lf 1116976278525362200) (lf 3691421747) (lf 3691421747)) (node (lf 47834326425623) (lf 9371972910223507357750) (lf 47834326425623) (lf 47834326425623)) (node (lf 3350935) (lf 8781316788803793485836) (lf 3350935) (lf 3350935))) (node (node (lf 119309428007063) (lf 102263641784378) (lf 1044957173836922968) (lf 119309428007063)) (node (lf 11585104751532957909034) (lf 5771984924) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 15772442819) (lf 1144019866924875840) (lf 15772442819) (lf 15772442819)) (node (lf 3424565) (lf 7969741118750436147220) (lf 3424565) (lf 3424565))) (node (node (lf 6644080675) (lf 136348770959446) (lf 6644080675) (lf 6644080675)) (node (lf 13624729795) (lf 1026915279751970860) (lf 13624729795) (lf 13624729795)) (node (lf 130857656139946) (lf 1035953265466703968) (lf 130857656139946) (lf 130857656139946)) (node (lf 3440993) (lf 7674728322658879438870) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1138821) (lf 3309935) (lf 6494019610548032061466) (lf 1138821)) (node (lf 6778429477) (lf 139647305891930) (lf 6778429477) (lf 6778429477)) (node (lf 56630687883331) (lf 9150638997438796218412) (lf 56630687883331) (lf 56630687883331)) (node (lf 7449927759) (lf 666609718516678668) (lf 7449927759) (lf 7449927759))) (node (node (lf 81000833945388945089052676) (lf 94567328481308) (lf 1044931881713664038) (lf 81000833945388945089052676)) (node (lf 97318390243469) (lf 1035911484024455192) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449747535) (lf 1144042956669141044) (lf 7449747535) (lf 7449747535)) (node (lf 17114800375) (lf 828753600028393480) (lf 17114800375) (lf 17114800375))) (node (node (lf 7748434236364146507923) (lf 9328836660) (lf 1071965575314260038) (lf 7748434236364146507923)) (node (lf 34638307581975) (lf 9150638986443679940632) (lf 34638307581975) (lf 34638307581975)) (node (lf 12765696389844703002698) (lf 102260621885498) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3424531) (lf 7231862344203410636812) (lf 3424531) (lf 3424531))) (node (node (lf 86871821664394) (lf 105559156588551) (lf 86871821664394) (lf 86871821664394)) (node (lf 69823216705591) (lf 126450683084828) (lf 69823216705591) (lf 69823216705591)) (node (lf 13208400242012121219142) (lf 139646433230924) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3408193) (lf 6125057705276382412822) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1409359877) (lf 3449251) (lf 828753601907441700) (lf 1409359877)) (node (lf 88859811120685952352403462) (lf 1053967664244621323) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15638143175) (lf 102260621656116) (lf 15638143175) (lf 15638143175)) (node (lf 1144045712696983726) (lf 127554355683364) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1187979) (lf 6040027147) (lf 7969876236634862157862) (lf 1187979)) (node (lf 7449600047) (lf 837753099346460696) (lf 7449600047) (lf 7449600047)) (node (lf 16040845519) (lf 9150449851752004452406) (lf 16040845519) (lf 16040845519)) (node (lf 136905708339384) (lf 972878683709308936) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 84022336846697872777953286) (lf 837769595577647158) (lf 8191291221909447508030) (lf 84022336846697872777953286)) (node (lf 105015642841255) (lf 6442876956) (lf 105015642841255) (lf 105015642841255)) (node (lf 69825364418591) (lf 9150611983537613340730) (lf 69825364418591) (lf 69825364418591)) (node (lf 3326235) (lf 5682272796012252938260) (lf 3326235) (lf 3326235))) (node (node (lf 6375596059) (lf 6040420363) (lf 6375596059) (lf 6375596059)) (node (lf 140200551866551) (lf 94563100688428) (lf 140200551866551) (lf 140200551866551)) (node (lf 135805726941383) (lf 125351037239382) (lf 135805726941383) (lf 135805726941383)) (node (lf 3195211) (lf 1044926383081701398) (lf 3195211) (lf 3195211)))) (node (node (node (lf 13221798021) (lf 3441023) (lf 7969786163542802956324) (lf 13221798021)) (node (lf 1400875) (lf 1144042957541720170) (lf 1400875) (lf 1400875)) (node (lf 1044953874094915720) (lf 6040420404) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 1007735) (lf 6272523563778688778248) (lf 1007735) (lf 1007735))) (node (node (lf 1140957193) (lf 139646432673803) (lf 127555698245674) (lf 1140957193)) (node (lf 401453) (lf 83568655695896) (lf 401453) (lf 401453)) (node (lf 1728661) (lf 1026920777310224438) (lf 1728661) (lf 1728661)) (node (lf 140204310388959) (lf 6124985642184786214924) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 1677910025) (lf 1035927978913873974) (lf 8781623065464292442182) (lf 1677910025)) (node (lf 136902151184537) (lf 102259682131996) (lf 136902151184537) (lf 136902151184537)) (node (lf 1859683) (lf 1053947873035206720) (lf 1859683) (lf 1859683)) (node (lf 3162411) (lf 7305604288900155785236) (lf 3162411) (lf 3162411))) (node (node (lf 6509797393) (lf 6443155467) (lf 6509797393) (lf 6509797393)) (node (lf 106115624272048) (lf 8412553061706957799468) (lf 106115624272048) (lf 106115624272048)) (node (lf 61030076801099) (lf 136347495694426) (lf 61030076801099) (lf 61030076801099)) (node (lf 3342681) (lf 936849887629803542) (lf 3342681) (lf 3342681)))) (node (node (node (lf 10268844169) (lf 837753102903230488) (lf 7969903257133114802212) (lf 10268844169)) (node (lf 8633913991695816810634) (lf 7084324427007554584600) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 128656485138570) (lf 128649974726708) (lf 128656485138570) (lf 128656485138570)) (node (lf 1728691) (lf 6493929528659879837704) (lf 1728691) (lf 1728691))) (node (node (lf 936845489248239752) (lf 1053936880133685292) (lf 8191246178216592326704) (lf 936845489248239752)) (node (lf 3959873587) (lf 1035911484024766488) (lf 3959873587) (lf 3959873587)) (node (lf 103367511432038939215151126) (lf 9371999931821271629878) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3178761) (lf 7231799293808627335180) (lf 3178761) (lf 3178761))) (node (node (lf 119309428007049) (lf 102260621656075) (lf 119309428007049) (lf 119309428007049)) (node (lf 94905178124557991190806554) (lf 128649974611996) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 13134604257418382426180) (lf 9371972915721065496640) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3408183) (lf 8781505944386189901844) (lf 3408183) (lf 3408183))) (node (node (lf 11208532131) (lf 6443188231) (lf 11208532131) (lf 11208532131)) (node (lf 15235375299) (lf 94564040491052) (lf 15235375299) (lf 15235375299)) (node (lf 893035) (lf 1117019159478976608) (lf 893035) (lf 893035)) (node (lf 3375461) (lf 7969930271034297679894) (lf 3375461) (lf 3375461)))))) (node (node (node (node (node (lf 155653) (lf 3359079) (lf 8781650060673777647638) (lf 155653)) (node (lf 12013854883) (lf 126452897726554) (lf 12013854883) (lf 12013854883)) (node (lf 1459208065340948484) (lf 1026915279752085548) (lf 1459208065340948484) (lf 1459208065340948484)) (node (lf 893005) (lf 8634112179761805312100) (lf 893005) (lf 893005))) (node (node (lf 352267) (lf 83571944144920) (lf 1044957170347261988) (lf 352267)) (node (lf 24741897609229) (lf 8633850929201975492632) (lf 24741897609229) (lf 24741897609229)) (node (lf 42336231399437) (lf 128649974775860) (lf 42336231399437) (lf 42336231399437)) (node (lf 2023543) (lf 6051225685288554807304) (lf 2023543) (lf 2023543))) (node (node (lf 3422740499) (lf 100064886702132) (lf 8781623053369664536624) (lf 3422740499)) (node (lf 12282388627) (lf 1035911484024815640) (lf 12282388627) (lf 12282388627)) (node (lf 66526426882073) (lf 864793389479493690) (lf 66526426882073) (lf 66526426882073)) (node (lf 3178765) (lf 6272586616372495335436) (lf 3178765) (lf 3178765))) (node (node (lf 972878684850667656) (lf 1035930177937129530) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 104466155454618) (lf 125351037157404) (lf 104466155454618) (lf 104466155454618)) (node (lf 128108474179749) (lf 125351037157452) (lf 128108474179749) (lf 128108474179749)) (node (lf 3391803) (lf 7674755343157132083220) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1335431) (lf 3457393) (lf 999900282681540634) (lf 1335431)) (node (lf 125355869642914) (lf 128651921014880) (lf 125355869642914) (lf 125355869642914)) (node (lf 98531217821735768159698950) (lf 100060658843700) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 61030076833839) (lf 936825696159399948) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 79174300680324) (lf 100059182235659) (lf 909828290939273254) (lf 79174300680324)) (node (lf 96768634421388) (lf 7084369463003828371480) (lf 96768634421388) (lf 96768634421388)) (node (lf 7449731143) (lf 837769592691966006) (lf 7449731143) (lf 7449731143)) (node (lf 16577781943) (lf 8781397851398063046664) (lf 16577781943) (lf 16577781943))) (node (node (lf 10182728842672787832836) (lf 9328918580) (lf 1071971072872398928) (lf 10182728842672787832836)) (node (lf 11437512780695877238806) (lf 94563100622876) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1826911) (lf 1144016568389910586) (lf 1826911) (lf 1826911)) (node (lf 3162391) (lf 828755799320117260) (lf 3162391) (lf 3162391))) (node (node (lf 1946378253) (lf 105559559241739) (lf 1946378253) (lf 1946378253)) (node (lf 96114251522628260181950494) (lf 1053967664244621340) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 128108608643271) (lf 1117019159478976588) (lf 128108608643271) (lf 128108608643271)) (node (lf 3195205) (lf 7674584207470803320854) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4630618117) (lf 3219847) (lf 7969741127546529169444) (lf 4630618117)) (node (lf 1035927981061849222) (lf 1053968765970890854) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14027366537) (lf 1116994970222805044) (lf 14027366537) (lf 14027366537)) (node (lf 7449976913) (lf 101166881923120) (lf 7449976913) (lf 7449976913))) (node (node (lf 1302667) (lf 125351036682247) (lf 7969930279830390702118) (lf 1302667)) (node (lf 11745452199) (lf 9150422813661565763608) (lf 11745452199) (lf 11745452199)) (node (lf 12396644407632502292496) (lf 1035927976699068470) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1007723) (lf 7453367386077380771848) (lf 1007723) (lf 1007723))) (node (node (lf 100615582834835) (lf 100061329932299) (lf 7674737355146901635140) (lf 100615582834835)) (node (lf 135802505322647) (lf 864791188308672540) (lf 135802505322647) (lf 135802505322647)) (node (lf 17047478478) (lf 9371999934020294885434) (lf 17047478478) (lf 17047478478)) (node (lf 3244321) (lf 828744804740546580) (lf 3244321) (lf 3244321))) (node (node (lf 12819095707) (lf 125353654517836) (lf 12819095707) (lf 12819095707)) (node (lf 9371810785588751548574) (lf 1035922479140732972) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 8781695141208057757862) (lf 1053967664244621398) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3490125) (lf 828759098526138390) (lf 3490125) (lf 3490125)))) (node (node (node (lf 319495) (lf 9060401163) (lf 909828290805055524) (lf 319495)) (node (lf 90068884478223274941366282) (lf 837753097467166744) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 58829174317131) (lf 136347495530548) (lf 58829174317131) (lf 58829174317131)) (node (lf 1007699) (lf 5682263782215928414216) (lf 1007699) (lf 1007699))) (node (node (lf 3288473609) (lf 837764092583575563) (lf 1071984266072408106) (lf 3288473609)) (node (lf 106114751766673) (lf 1116976278525280280) (lf 106114751766673) (lf 106114751766673)) (node (lf 118761350267028) (lf 1035927976699232310) (lf 118761350267028) (lf 118761350267028)) (node (lf 140204243271870) (lf 7231790286609372577804) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 48929945329673) (lf 1116992772206690358) (lf 8191327257303536304202) (lf 48929945329673)) (node (lf 1116998273120780440) (lf 1144016568389681180) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 15504023779) (lf 1035933474257322048) (lf 15504023779) (lf 15504023779)) (node (lf 3375405) (lf 7231862348601457147924) (lf 3375405) (lf 3375405))) (node (node (lf 10625612833327407104016) (lf 126452897726550) (lf 10625612833327407104016) (lf 10625612833327407104016)) (node (lf 5033746499) (lf 864785692495446060) (lf 5033746499) (lf 5033746499)) (node (lf 109412288176133265261412394) (lf 1144039658134208602) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3490139) (lf 7231979443291280621590) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 286731) (lf 3539303) (lf 6493992588950267789338) (lf 286731)) (node (lf 8338730055520019054755) (lf 128652189450330) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15369543875) (lf 1026915279752134700) (lf 15369543875) (lf 15369543875)) (node (lf 7315497005) (lf 9371999957110039068772) (lf 7315497005) (lf 7315497005))) (node (node (lf 1400971) (lf 1026904286984699928) (lf 8781415882289246978086) (lf 1400971)) (node (lf 11068532859376786292772) (lf 837753097467363352) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 12249124497688531386380) (lf 1053967664244621364) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 8121147447) (lf 828752500516749320) (lf 8121147447) (lf 8121147447))) (node (node (lf 12013707411) (lf 105562176487476) (lf 972881985465417790) (lf 12013707411)) (node (lf 1387172460461703204) (lf 8486529178191163850776) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 12691900407449987498008) (lf 102260353368122) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 3326221) (lf 7231817308207136849932) (lf 3326221) (lf 3326221))) (node (node (lf 50031738724379) (lf 1116994971498381370) (lf 50031738724379) (lf 50031738724379)) (node (lf 1564735) (lf 6443188252) (lf 1564735) (lf 1564735)) (node (lf 125909249589412) (lf 6443188300) (lf 125909249589412) (lf 125909249589412)) (node (lf 3522875) (lf 8781623037976501747732) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1597579) (lf 3391859) (lf 8191246166121964421146) (lf 1597579)) (node (lf 125355869642884) (lf 136347495694347) (lf 125355869642884) (lf 125355869642884)) (node (lf 14027382981) (lf 1026920777309929524) (lf 14027382981) (lf 14027382981)) (node (lf 131407411994831) (lf 101165137092630) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 647185) (lf 105562176487452) (lf 127555698212902) (lf 647185)) (node (lf 4228259887) (lf 819738701508034584) (lf 4228259887) (lf 4228259887)) (node (lf 14966989007) (lf 864791189114060854) (lf 14966989007) (lf 14966989007)) (node (lf 206716307161204) (lf 7305703361494888349704) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1237015) (lf 126453166161972) (lf 130857454469230) (lf 1237015)) (node (lf 101717107957911) (lf 1053936877918584860) (lf 101717107957911) (lf 101717107957911)) (node (lf 69825498701903) (lf 1053944574500356154) (lf 69825498701903) (lf 69825498701903)) (node (lf 3293463) (lf 999900281742016524) (lf 3293463) (lf 3293463))) (node (node (lf 1302559) (lf 1053947873035026443) (lf 1302559) (lf 1302559)) (node (lf 140200686117051) (lf 1144040757645852700) (lf 140200686117051) (lf 140200686117051)) (node (lf 131407277777063) (lf 1144050653250650188) (lf 131407277777063) (lf 131407277777063)) (node (lf 3162439) (lf 6494001593950499291158) (lf 3162439) (lf 3162439)))) (node (node (node (lf 10000343173) (lf 3441021) (lf 7010528450110397169700) (lf 10000343173)) (node (lf 2617548809) (lf 1144040758250029158) (lf 2617548809) (lf 2617548809)) (node (lf 15638143185) (lf 105559156588596) (lf 15638143185) (lf 15638143185)) (node (lf 1657385143260282928) (lf 999907976779907142) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 1433735) (lf 128649974218763) (lf 1044957170481479718) (lf 1433735)) (node (lf 16040452263) (lf 864774697379168280) (lf 16040452263) (lf 16040452263)) (node (lf 5839151171) (lf 100061598629942) (lf 5839151171) (lf 5839151171)) (node (lf 208915397509228) (lf 7674755336560062316552) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 711652314142883974) (lf 100064886997046) (lf 1071984267817238596) (lf 711652314142883974)) (node (lf 9076653869361651925142) (lf 100062001020956) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 139652943691934) (lf 1035933474257207360) (lf 139652943691934) (lf 139652943691934)) (node (lf 3227943) (lf 8191029990041315360788) (lf 3227943) (lf 3227943))) (node (node (lf 14966841503) (lf 136348502523980) (lf 14966841503) (lf 14966841503)) (node (lf 1581121) (lf 819749695282135084) (lf 1581121) (lf 1581121)) (node (lf 136904835916005) (lf 1117019159478976598) (lf 136904835916005) (lf 136904835916005)) (node (lf 3260753) (lf 7674638250666331865110) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1368199) (lf 83564762955787) (lf 1071957877390688292) (lf 1368199)) (node (lf 129204361732267) (lf 83569326391320) (lf 129204361732267) (lf 129204361732267)) (node (lf 99739700883462732043010058) (lf 125351037157428) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 679987) (lf 828743704423596040) (lf 679987) (lf 679987))) (node (node (lf 5436219409) (lf 94563771711499) (lf 7305766433879904206896) (lf 5436219409)) (node (lf 105564995960976) (lf 1026904284635775000) (lf 105564995960976) (lf 105564995960976)) (node (lf 48934106488855) (lf 8486529194683838267446) (lf 48934106488855) (lf 48934106488855)) (node (lf 3195139) (lf 7969660049559096819724) (lf 3195139) (lf 3195139))) (node (node (lf 119307280507029) (lf 864793392096739386) (lf 8781623070961850581072) (lf 119307280507029)) (node (lf 34638576115739) (lf 1053947873035026460) (lf 34638576115739) (lf 34638576115739)) (node (lf 15772475619) (lf 1026926274868412480) (lf 15772475619) (lf 15772475619)) (node (lf 3522861) (lf 8191093040436098662420) (lf 3522861) (lf 3522861))) (node (node (lf 1335331) (lf 128652189450326) (lf 1335331) (lf 1335331)) (node (lf 13624713411) (lf 9371810775139363586092) (lf 13624713411) (lf 13624713411)) (node (lf 131407411765419) (lf 1117021358502264922) (lf 131407411765419) (lf 131407411765419)) (node (lf 3342687) (lf 8191210135125922136086) (lf 3342687) (lf 3342687))))) (node (node (node (node (lf 548899) (lf 3457387) (lf 828753601236353050) (lf 548899)) (node (lf 55528894275619) (lf 136348770959450) (lf 55528894275619) (lf 55528894275619)) (node (lf 15369543813) (lf 9371972904725949218860) (lf 15369543813) (lf 15369543813)) (node (lf 7449960527) (lf 9372063008604333998182) (lf 7449960527) (lf 7449960527))) (node (node (lf 42334217674757) (lf 1116976279800709144) (lf 7453277330577507614758) (lf 42334217674757)) (node (lf 97318390292645) (lf 83568923934744) (lf 97318390292645) (lf 97318390292645)) (node (lf 5436465227) (lf 1117019159478976564) (lf 5436465227) (lf 5436465227)) (node (lf 7986798679) (lf 1044925282630533128) (lf 7986798679) (lf 7986798679))) (node (node (lf 14161207443) (lf 5771788295) (lf 936857586492899398) (lf 14161207443)) (node (lf 1499191) (lf 8634112137980363456536) (lf 1499191) (lf 1499191)) (node (lf 16711884953) (lf 1053944574500241466) (lf 16711884953) (lf 16711884953)) (node (lf 3260687) (lf 6272631652368769122316) (lf 3260687) (lf 3260687))) (node (node (lf 85232590831888008332066826) (lf 105558217064459) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 69823350956087) (lf 136347495645212) (lf 69823350956087) (lf 69823350956087)) (node (lf 56631493189671) (lf 125351037239372) (lf 56631493189671) (lf 56631493189671)) (node (lf 3309887) (lf 7010456384819777716246) (lf 3309887) (lf 3309887)))) (node (node (node (lf 7158066364012550996100) (lf 3375481) (lf 8191327230915257237530) (lf 7158066364012550996100)) (node (lf 6912598055) (lf 1035953267681312868) (lf 6912598055) (lf 6912598055)) (node (lf 14564335815) (lf 1144014369366392884) (lf 14564335815) (lf 14564335815)) (node (lf 140203773452495) (lf 792723702222815268) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 647199) (lf 9060401180) (lf 8191210143922015158310) (lf 647199)) (node (lf 7449468971) (lf 9150404799263056248856) (lf 7449468971) (lf 7449468971)) (node (lf 16040714443) (lf 8412580088802280210486) (lf 16040714443) (lf 16040714443)) (node (lf 136905775456441) (lf 8781442887394336833544) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 47830836371475) (lf 139646432870411) (lf 1044943977952362558) (lf 47830836371475)) (node (lf 101717107859607) (lf 5100699676) (lf 101717107859607) (lf 101717107859607)) (node (lf 69825364451407) (lf 1116994970223116346) (lf 69825364451407) (lf 69825364451407)) (node (lf 3244315) (lf 8191327223218675843084) (lf 3244315) (lf 3244315))) (node (node (lf 778271) (lf 1144019867529101376) (lf 778271) (lf 778271)) (node (lf 140200686117023) (lf 819749693805723692) (lf 140200686117023) (lf 140200686117023)) (node (lf 131407143526599) (lf 128649974726742) (lf 131407143526599) (lf 131407143526599)) (node (lf 3293511) (lf 7674593214670058078230) (lf 3293511) (lf 3293511)))) (node (node (node (lf 11074117765) (lf 3359103) (lf 7305703376888051138596) (lf 11074117765)) (node (lf 162730271342600) (lf 1117021359509012586) (lf 162730271342600) (lf 162730271342600)) (node (lf 1044953874766020804) (lf 1053947873035026484) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 958563) (lf 5460866824533992112136) (lf 958563) (lf 958563))) (node (node (lf 1695919) (lf 136347495137291) (lf 909828291207708714) (lf 1695919)) (node (lf 401455) (lf 8633941001194523066392) (lf 401455) (lf 401455)) (node (lf 1728659) (lf 1116992771199778870) (lf 1728659) (lf 1728659)) (node (lf 14093884496544902529086) (lf 5534689831825006821388) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1253401) (lf 1026920779659116598) (lf 8191291226307494019142) (lf 1253401)) (node (lf 106115288719513) (lf 1116992771199516700) (lf 106115288719513) (lf 106115288719513)) (node (lf 6510338129) (lf 105559156768832) (lf 6510338129) (lf 6510338129)) (node (lf 3408169) (lf 828747003763834900) (lf 3408169) (lf 3408169))) (node (node (lf 4362313753) (lf 9060434006) (lf 4362313753) (lf 4362313753)) (node (lf 106115624272048) (lf 9150404810258172526636) (lf 106115624272048) (lf 106115624272048)) (node (lf 136355080093924) (lf 125351037239386) (lf 136355080093924) (lf 136355080093924)) (node (lf 3424599) (lf 855785094336987158) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1677860873) (lf 819738704125280280) (lf 7969885242734605287460) (lf 1677860873)) (node (lf 129205167022243) (lf 1116976278524887064) (lf 129205167022243) (lf 129205167022243)) (node (lf 129206509461699) (lf 139646433148980) (lf 129206509461699) (lf 129206509461699)) (node (lf 2023603) (lf 6051207670890045292552) (lf 2023603) (lf 2023603))) (node (node (lf 11879456905) (lf 94567060471852) (lf 8781532981377116962864) (lf 11879456905)) (node (lf 3959857203) (lf 1143997876692238360) (lf 3959857203) (lf 3959857203)) (node (lf 65427317907527) (lf 9150620988537844842550) (lf 65427317907527) (lf 65427317907527)) (node (lf 3482023) (lf 5682272791614206427148) (lf 3482023) (lf 3482023))) (node (node (lf 101715094446217) (lf 102260353220619) (lf 8781650096957661364312) (lf 101715094446217)) (node (lf 11585104751532957909018) (lf 6040420380) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15772442787) (lf 8486529200181396406336) (lf 15772442787) (lf 15772442787)) (node (lf 3473717) (lf 8191102047635353419796) (lf 3473717) (lf 3473717))) (node (node (lf 2886000675) (lf 139647037456470) (lf 2886000675) (lf 2886000675)) (node (lf 14161600707) (lf 1053936877918847020) (lf 14161600707) (lf 14161600707)) (node (lf 130857655943338) (lf 1053967664244621408) (lf 130857655943338) (lf 130857655943338)) (node (lf 3473761) (lf 7674737329858134196246) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1204357) (lf 3342703) (lf 828755800259641370) (lf 1204357)) (node (lf 55528894341157) (lf 125353386082400) (lf 55528894341157) (lf 55528894341157)) (node (lf 56630687948871) (lf 9371999926323713490988) (lf 56630687948871) (lf 56630687948871)) (node (lf 7449927727) (lf 666609718919331852) (lf 7449927727) (lf 7449927727))) (node (node (lf 81000834017446539126980612) (lf 9060122652) (lf 8781442903887011250214) (lf 81000834017446539126980612)) (node (lf 96768634470564) (lf 1053925882802372632) (lf 96768634470564) (lf 96768634470564)) (node (lf 5302214727) (lf 1144050653250650164) (lf 5302214727) (lf 5302214727)) (node (lf 16712130791) (lf 7305658325498614562824) (lf 16712130791) (lf 16712130791))) (node (node (lf 1220629) (lf 9060433972) (lf 999910180299456586) (lf 1220629)) (node (lf 65425170161703) (lf 9371999915328597213208) (lf 65425170161703) (lf 65425170161703)) (node (lf 12765696389844703002650) (lf 102261024538682) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3178773) (lf 7453223273088327909388) (lf 3178773) (lf 3178773))) (node (node (lf 102265185853578) (lf 105562176700480) (lf 102265185853578) (lf 102265185853578)) (node (lf 69823216705567) (lf 128649974775836) (lf 69823216705567) (lf 69823216705567)) (node (lf 13208400242012121219110) (lf 1035953265466703948) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3440961) (lf 6272631657866327261206) (lf 3440961) (lf 3440961)))) (node (node (node (lf 2483101701) (lf 3473785) (lf 7010510435711887654948) (lf 2483101701)) (node (lf 127005875298467) (lf 1117018060974129252) (lf 127005875298467) (lf 127005875298467)) (node (lf 14564253833) (lf 102261024309300) (lf 14564253833) (lf 14564253833)) (node (lf 1076488969238724782) (lf 101166210785318) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1187975) (lf 9328869404) (lf 8191237165519779430438) (lf 1187975)) (node (lf 11879702699) (lf 837753099614896152) (lf 11879702699) (lf 11879702699)) (node (lf 1712209) (lf 100061330112566) (lf 1712209) (lf 1712209)) (node (lf 136905708208312) (lf 999900281473581064) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 84023517438318590189256710) (lf 864791193073483830) (lf 8191327250706466537534) (lf 84023517438318590189256710)) (node (lf 105015642841239) (lf 125351036878876) (lf 105015642841239) (lf 105015642841239)) (node (lf 105784551419033653416149022) (lf 9371972912422530613306) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3490077) (lf 6051207677487115059220) (lf 3490077) (lf 3490077))) (node (node (lf 4228112407) (lf 9328869452) (lf 4228112407) (lf 4228112407)) (node (lf 140200551866543) (lf 94563771777068) (lf 140200551866543) (lf 140200551866543)) (node (lf 135805726941351) (lf 126450683084886) (lf 135805726941351) (lf 135805726941351)) (node (lf 3260747) (lf 6494019608349008805910) (lf 3260747) (lf 3260747)))) (node (node (node (lf 7231862348606289805445) (lf 3473791) (lf 8191147092427720228900) (lf 7231862348606289805445)) (node (lf 32438747504683) (lf 1144050653854679160) (lf 32438747504683) (lf 32438747504683)) (node (lf 1044953874766020744) (lf 6443073588) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 974947) (lf 7231754255613330292744) (lf 974947) (lf 974947))) (node (node (lf 139277) (lf 139647305891868) (lf 8781532978078582079530) (lf 139277)) (node (lf 4362477613) (lf 83569326784536) (lf 4362477613) (lf 4362477613)) (node (lf 14161584277) (lf 1053942375477100598) (lf 14161584277) (lf 14161584277)) (node (lf 140204310388927) (lf 6272559594774731063308) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 5972893719) (lf 1035927979182309430) (lf 1044957172628963398) (lf 5972893719)) (node (lf 105565532897432) (lf 102260353220636) (lf 105565532897432) (lf 105565532897432)) (node (lf 6913040483) (lf 1116998268757917760) (lf 6913040483) (lf 6913040483)) (node (lf 3195179) (lf 7674539170375017906196) (lf 3195179) (lf 3195179))) (node (node (lf 6510092317) (lf 9328918614) (lf 6510092317) (lf 6510092317)) (node (lf 12953518256) (lf 8633913990591875072044) (lf 12953518256) (lf 12953518256)) (node (lf 61030076604459) (lf 139646433230938) (lf 61030076604459) (lf 61030076604459)) (node (lf 3359067) (lf 972878684648833046) (lf 3359067) (lf 3359067)))) (node (node (node (lf 684626317392527492) (lf 864774700399067160) (lf 8191264186018032074788) (lf 684626317392527492)) (node (lf 8633913991695749628042) (lf 774702703892070424) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1053955576127045770) (lf 136347495645236) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 135255098540210) (lf 828744803935240200) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 1204243) (lf 1116987274916986924) (lf 1044943977012838448) (lf 1204243)) (node (lf 3959840803) (lf 1053925882802683928) (lf 3959840803) (lf 3959840803)) (node (lf 103367511432038389123694614) (lf 9372062982216054931510) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3211529) (lf 7453160222693544607756) (lf 3211529) (lf 3211529))) (node (node (lf 828746454143238280) (lf 102263641866298) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 105015911276715) (lf 136347495530524) (lf 105015911276715) (lf 105015911276715)) (node (lf 13134604257418382426148) (lf 9150620994035402981440) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3424567) (lf 7453367392674450538516) (lf 3424567) (lf 3424567))) (node (node (lf 11476967587) (lf 6443188235) (lf 11476967587) (lf 11476967587)) (node (lf 8338874188302428700867) (lf 1026915279752052780) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 7315742821) (lf 1144040757645852768) (lf 7315742821) (lf 7315742821)) (node (lf 3391845) (lf 8191291199919214952470) (lf 3391845) (lf 3391845)))))) (node (node (node (node (node (lf 548869) (lf 3408231) (lf 1071984264730230806) (lf 548869)) (node (lf 15235080355) (lf 126450683035659) (lf 15235080355) (lf 15235080355)) (node (lf 11953940561512599404548) (lf 1053936877918961708) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 892973) (lf 9150621013826612281444) (lf 892973) (lf 892973))) (node (node (lf 614411) (lf 83572212580376) (lf 6494019617145101828134) (lf 614411)) (node (lf 59926403964941) (lf 9150359763266782461976) (lf 59926403964941) (lf 59926403964941)) (node (lf 59928820162629) (lf 136347495694388) (lf 59928820162629) (lf 59928820162629)) (node (lf 8523817079) (lf 8191047997842755108872) (lf 8523817079) (lf 8523817079))) (node (node (lf 82814444134824463330082835) (lf 102263641554996) (lf 8781650074967428808752) (lf 82814444134824463330082835)) (node (lf 12550824099) (lf 1053925882802733080) (lf 12550824099) (lf 12550824099)) (node (lf 66526963769369) (lf 8412580091001303466042) (lf 66526963769369) (lf 66526963769369)) (node (lf 3195149) (lf 6493947545257412608012) (lf 3195149) (lf 3195149))) (node (node (lf 972878684850651272) (lf 1035930175722176523) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 104466155389082) (lf 126450683002908) (lf 104466155389082) (lf 104466155389082)) (node (lf 127558718603460) (lf 126450683002956) (lf 127558718603460) (lf 127558718603460)) (node (lf 3440955) (lf 7969930269934786052116) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1597575) (lf 3482023) (lf 127555698114586) (lf 1597575)) (node (lf 1026915284114751620) (lf 128649974775819) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13893165251) (lf 100061329932340) (lf 13893165251) (lf 13893165251)) (node (lf 69826438291535) (lf 936825696562053132) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 94567664820362) (lf 100064886702108) (lf 936849888703545382) (lf 94567664820362)) (node (lf 1433647) (lf 819738700165857304) (lf 1433647) (lf 1433647)) (node (lf 7449862223) (lf 8412553067204515938358) (lf 7449862223) (lf 7449862223)) (node (lf 1144050661371723958) (lf 6494019600652427411464) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 10268876947) (lf 125351036878859) (lf 999917876880851032) (lf 10268876947)) (node (lf 11437512784544503480342) (lf 94564040146972) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 53332690034775) (lf 102261024571450) (lf 53332690034775) (lf 53332690034775)) (node (lf 3211543) (lf 828759097855049740) (lf 3211543) (lf 3211543))) (node (node (lf 15944730714125) (lf 1026926274868150283) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115691405495) (lf 1117018059967332380) (lf 106115691405495) (lf 106115691405495)) (node (lf 128108608643239) (lf 1144040757645852748) (lf 128108608643239) (lf 128108608643239)) (node (lf 3227973) (lf 7969732112650693017622) (lf 3227973) (lf 3227973)))) (node (node (node (lf 2483200005) (lf 3375485) (lf 1044926384021225508) (lf 2483200005)) (node (lf 1035927981531652230) (lf 1117019160485757030) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 15638143173) (lf 1144016568389681204) (lf 15638143173) (lf 15638143173)) (node (lf 7449747505) (lf 999895882152001584) (lf 7449747505) (lf 7449747505))) (node (node (lf 1433739) (lf 125353654517788) (lf 8191291208715307974694) (lf 1433739)) (node (lf 12819226795) (lf 9371783742546483036184) (lf 12819226795) (lf 12819226795)) (node (lf 14027440272) (lf 1053942375476985910) (lf 14027440272) (lf 14027440272)) (node (lf 1007707) (lf 7674728314962298044424) (lf 1007707) (lf 1007707))) (node (node (lf 100615985504407) (lf 100064886964278) (lf 8781541999571487998020) (lf 100615985504407)) (node (lf 135801968320663) (lf 100060658843676) (lf 135801968320663) (lf 135801968320663)) (node (lf 14966964382) (lf 9372062984415078187066) (lf 14966964382) (lf 14966964382)) (node (lf 3277089) (lf 7010438369321756573716) (lf 3277089) (lf 3277089))) (node (node (lf 14966579355) (lf 126450682920971) (lf 14966579355) (lf 14966579355)) (node (lf 9371810785588751483038) (lf 1053936877918650412) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 9076843046387410583718) (lf 1117018059967332438) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3178833) (lf 7010555464011580047382) (lf 3178833) (lf 3178833)))) (node (node (node (lf 581639) (lf 9060483083) (lf 936849888569327652) (lf 581639)) (node (lf 90068884532267570048622602) (lf 83567984214040) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 50032947060803) (lf 139646433067060) (lf 50032947060803) (lf 50032947060803)) (node (lf 1007667) (lf 6051198663690790535176) (lf 1007667) (lf 1007667))) (node (node (lf 5435957257) (lf 837764098019508268) (lf 855785096081817648) (lf 5435957257)) (node (lf 864788446912544912) (lf 1143997876692156440) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 48934106587207) (lf 1053942375477149750) (lf 48934106587207) (lf 48934106587207)) (node (lf 140204243140798) (lf 7305577262904345001996) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 5972893705) (lf 1116992772475125814) (lf 8781650089261079969866) (lf 5972893705)) (node (lf 136352328261784) (lf 105558888153116) (lf 136352328261784) (lf 136352328261784)) (node (lf 15772459235) (lf 1053947873035239488) (lf 15772459235) (lf 15772459235)) (node (lf 3391789) (lf 7305649324896429572116) (lf 3391789) (lf 3391789))) (node (node (lf 10625756948515482959888) (lf 126450683002891) (lf 10625756948515482959888) (lf 10625756948515482959888)) (node (lf 6644359235) (lf 864785692898099244) (lf 6644359235) (lf 6644359235)) (node (lf 109412288167125515646877738) (lf 1053968763756265562) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3539291) (lf 7305766419586253045782) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 548875) (lf 3359083) (lf 828752501724708890) (lf 548875)) (node (lf 1351717) (lf 136347495645191) (lf 1351717) (lf 1351717)) (node (lf 15369543875) (lf 1053936877919010860) (lf 15369543875) (lf 15369543875)) (node (lf 1957999) (lf 9372063007504822370404) (lf 1957999) (lf 1957999))) (node (node (lf 1663115) (lf 1035911486239457304) (lf 828759099599880230) (lf 1663115)) (node (lf 11068532859376786292748) (lf 864774695634239512) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 12249124496039062568972) (lf 1117018059967332404) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 8523800679) (lf 7305649318299359805448) (lf 8523800679) (lf 8523800679))) (node (node (lf 14161191059) (lf 105557411659787) (lf 999903583229689918) (lf 14161191059)) (node (lf 1387172460461703188) (lf 8634103130781108699160) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 2040025) (lf 102260621803578) (lf 2040025) (lf 2040025)) (node (lf 3162383) (lf 7305604284502109274124) (lf 3162383) (lf 3162383))) (node (node (lf 50031738740763) (lf 1144016568994218042) (lf 50031738740763) (lf 50031738740763)) (node (lf 35738356244535) (lf 125351037190172) (lf 35738356244535) (lf 35738356244535)) (node (lf 127558718357668) (lf 125351037190220) (lf 127558718357668) (lf 127558718357668)) (node (lf 3211583) (lf 6051225692985136201750) (lf 3211583) (lf 3211583)))) (node (node (node (lf 1335443) (lf 3424627) (lf 8781541976481743814682) (lf 1335443)) (node (lf 1368103) (lf 139647037456480) (lf 1368103) (lf 1368103)) (node (lf 14564253893) (lf 1035927976698888244) (lf 14564253893) (lf 14564253893)) (node (lf 131407411994799) (lf 765696606900404250) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 385035) (lf 105557411463179) (lf 1071957877524906022) (lf 385035)) (node (lf 7449485359) (lf 8412535036313332006936) (lf 7449485359) (lf 7449485359)) (node (lf 16040730831) (lf 864791189785149494) (lf 16040730831) (lf 16040730831)) (node (lf 1693419988264583256) (lf 7969786148149640167432) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 47830433718291) (lf 136348502523956) (lf 8781532989073698357310) (lf 47830433718291)) (node (lf 105015777091751) (lf 1116987273641295900) (lf 105015777091751) (lf 105015777091751)) (node (lf 69825498701855) (lf 1116994970223067194) (lf 69825498701855) (lf 69825498701855)) (node (lf 3326231) (lf 127555697999884) (lf 3326231) (lf 3326231))) (node (node (lf 253979) (lf 1116998269764829248) (lf 253979) (lf 253979)) (node (lf 106115691372719) (lf 1117021358502264860) (lf 106115691372719) (lf 106115691372719)) (node (lf 135805324288199) (lf 6443188310) (lf 135805324288199) (lf 135805324288199)) (node (lf 3211591) (lf 828753600967917590) (lf 3211591) (lf 3211591)))) (node (node (node (lf 11074084997) (lf 3473789) (lf 7969759141945038684196) (lf 11074084997)) (node (lf 3288653833) (lf 1144040757645852683) (lf 3288653833) (lf 3288653833)) (node (lf 14564335753) (lf 105559559241780) (lf 14564335753) (lf 14564335753)) (node (lf 202317522141232) (lf 999910175803162698) (lf 202317522141232) (lf 202317522141232))) (node (node (lf 1695879) (lf 128652189450268) (lf 8781650069469870669862) (lf 1695879)) (node (lf 16040583343) (lf 864774697781821464) (lf 16040583343) (lf 16040583343)) (node (lf 5839151123) (lf 100062001283126) (lf 5839151123) (lf 5839151123)) (node (lf 2089087) (lf 8191291192222633558024) (lf 2089087) (lf 2089087))) (node (node (lf 819738705199775878) (lf 100064618610742) (lf 7674755370644922777670) (lf 819738705199775878)) (node (lf 9076626847213796245654) (lf 1026920777309929500) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 139652943691934) (lf 1053947873035124800) (lf 139652943691934) (lf 139652943691934)) (node (lf 3260711) (lf 6051225691885624573972) (lf 3260711) (lf 3260711))) (node (node (lf 4362330141) (lf 136347495530507) (lf 4362330141) (lf 4362330141)) (node (lf 4362592305) (lf 819749696221659180) (lf 4362592305) (lf 4362592305)) (node (lf 15638257893) (lf 1144040757645852758) (lf 15638257893) (lf 15638257893)) (node (lf 3342673) (lf 7969786155846221561878) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1630343) (lf 83572212072472) (lf 8191210142822503530532) (lf 1630343)) (node (lf 102815948431523) (lf 1026904284635299864) (lf 102815948431523) (lf 102815948431523)) (node (lf 99740291179273090748661770) (lf 126450683002932) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 111830139851395718072385586) (lf 7969660047360073564168) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 9731940489) (lf 94567060422700) (lf 7969849220534656024624) (lf 9731940489)) (node (lf 105564995944592) (lf 1035911484024733720) (lf 105564995944592) (lf 105564995944592)) (node (lf 52232641470535) (lf 8634103147273783115830) (lf 52232641470535) (lf 52232641470535)) (node (lf 3227907) (lf 8191020978444014092300) (lf 3227907) (lf 3227907))) (node (node (lf 101715094462601) (lf 864793387331960843) (lf 8781650092559614853200) (lf 101715094462601)) (node (lf 34638576050203) (lf 1116998268757737500) (lf 34638576050203) (lf 34638576050203)) (node (lf 15504007363) (lf 1053947873035288640) (lf 15504007363) (lf 15504007363)) (node (lf 3375413) (lf 6494001592850987663380) (lf 3375413) (lf 3375413))) (node (node (lf 2617548835) (lf 136348502523990) (lf 2617548835) (lf 2617548835)) (node (lf 14161584323) (lf 94564040409132) (lf 14161584323) (lf 14161584323)) (node (lf 129207851638955) (lf 1144042956669141082) (lf 129207851638955) (lf 129207851638955)) (node (lf 3375457) (lf 8781505945485701529622) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260783) (lf 7305658335394219212826) (lf 77978150488493595035746308)) (node (lf 3557138469) (lf 139647037456474) (lf 3557138469) (lf 3557138469)) (node (lf 15369543813) (lf 9150620983040286703660) (lf 15369543813) (lf 15369543813)) (node (lf 7449960495) (lf 9372063010803357253738) (lf 7449960495) (lf 7449960495))) (node (node (lf 42334217805837) (lf 1143997877296545816) (lf 7969786164642314584102) (lf 42334217805837)) (node (lf 97318390292621) (lf 83569326587928) (lf 97318390292621) (lf 97318390292621)) (node (lf 5436465223) (lf 1144040757645852724) (lf 5436465223) (lf 5436465223)) (node (lf 7986798647) (lf 6272640657369000624136) (lf 7986798647) (lf 7986798647))) (node (node (lf 12013756563) (lf 9060401204) (lf 972886383511928902) (lf 12013756563)) (node (lf 34638307680295) (lf 9150620972045170425880) (lf 34638307680295) (lf 34638307680295)) (node (lf 52232909840411) (lf 1116994970222952506) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293455) (lf 6493992581253686394892) (lf 3293455) (lf 3293455))) (node (node (lf 85232590957989897477251082) (lf 105562176667712) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 69823350956079) (lf 139646433181724) (lf 69823350956079) (lf 69823350956079)) (node (lf 61029808136231) (lf 128649974775884) (lf 61029808136231) (lf 61029808136231)) (node (lf 3350935) (lf 7674539171474529533974) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1089541) (lf 3408249) (lf 6272640672762163413028) (lf 1089541)) (node (lf 6912663591) (lf 1035953267949748324) (lf 6912663591) (lf 6912663591)) (node (lf 15638077639) (lf 102259682132020) (lf 15638077639) (lf 15638077639)) (node (lf 140203773452463) (lf 792723702625468452) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 647215) (lf 5771591691) (lf 1044939578295173158) (lf 647215)) (node (lf 4228243495) (lf 9371765728147973521432) (lf 4228243495) (lf 4228243495)) (node (lf 14966972615) (lf 8486367065097252634678) (lf 14966972615) (lf 14966972615)) (node (lf 136904835801273) (lf 891813890416492552) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 47832446984211) (lf 837769595309211702) (lf 8781541996272953114686) (lf 47832446984211)) (node (lf 135802102669479) (lf 5771788316) (lf 135802102669479) (lf 135802102669479)) (node (lf 69825364451359) (lf 1144016568389992506) (lf 69825364451359) (lf 69825364451359)) (node (lf 3277083) (lf 8781650055176219508748) (lf 3277083) (lf 3277083))) (node (node (lf 2080595991) (lf 1144019866924613643) (lf 2080595991) (lf 2080595991)) (node (lf 105015911309487) (lf 837764092583641132) (lf 105015911309487) (lf 105015911309487)) (node (lf 131407143526567) (lf 136347495645270) (lf 131407143526567) (lf 131407143526567)) (node (lf 3342663) (lf 7969741119849947774998) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13221601413) (lf 3383707) (lf 7453277329477995986980) (lf 13221601413)) (node (lf 162730942447624) (lf 1117021359777448042) (lf 162730942447624) (lf 162730942447624)) (node (lf 972891882010476680) (lf 1116998268757737524) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 958547) (lf 5682227753418909384712) (lf 958547) (lf 958547))) (node (node (lf 7600842271574581133446) (lf 136348770959388) (lf 972878685991010346) (lf 7600842271574581133446)) (node (lf 4362477615) (lf 9150449835259330035736) (lf 4362477615) (lf 4362477615)) (node (lf 14564352197) (lf 1144014369366655030) (lf 14564352197) (lf 14564352197)) (node (lf 14093884496544902398014) (lf 5682263784414951669772) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1677910037) (lf 1026920777309929483) (lf 8781587036667273412678) (lf 1677910037)) (node (lf 136902151184567) (lf 1144014369366392860) (lf 136902151184567) (lf 136902151184567)) (node (lf 6510288977) (lf 1026926274868330560) (lf 6510288977) (lf 6510288977)) (node (lf 3457321) (lf 7010456383720266088468) (lf 3457321) (lf 3457321))) (node (node (lf 6509797401) (lf 9328869462) (lf 6509797401) (lf 6509797401)) (node (lf 12953567416) (lf 837764093791649836) (lf 12953567416) (lf 12953567416)) (node (lf 1925227) (lf 126450683084890) (lf 1925227) (lf 1925227)) (node (lf 3178841) (lf 891813891356016662) (lf 3178841) (lf 3178841)))) (node (node (node (lf 9739988966106397196292) (lf 819738704393715736) (lf 8191246171619522560036) (lf 9739988966106397196292)) (node (lf 6862972516324592599178) (lf 1143997876691763224) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 113263322349706) (lf 6443188276) (lf 113263322349706) (lf 113263322349706)) (node (lf 1859795) (lf 6124994647185017716744) (lf 1859795) (lf 1859795))) (node (node (lf 14026940553) (lf 1026915279751708683) (lf 7674737344151785357360) (lf 14026940553)) (node (lf 3557187619) (lf 83569326899224) (lf 3557187619) (lf 3557187619)) (node (lf 52232641372183) (lf 9371981917422762115126) (lf 52232641372183) (lf 52232641372183)) (node (lf 3547567) (lf 6493929530858903093260) (lf 3547567) (lf 3547567))) (node (node (lf 119307280490633) (lf 102263910219834) (lf 1071984269562069086) (lf 119307280490633)) (node (lf 11585104751532957843482) (lf 125351037075484) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 8634112179769926238370) (lf 8634103152771341254720) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3522869) (lf 7969786154746709934100) (lf 3522869) (lf 3522869))) (node (node (lf 3422871587) (lf 139646433148939) (lf 3422871587) (lf 3422871587)) (node (lf 15235342531) (lf 1116987273641558060) (lf 15235342531) (lf 15235342531)) (node (lf 129207784521898) (lf 1117018059967332448) (lf 129207784521898) (lf 129207784521898)) (node (lf 3490145) (lf 8191246163922941165590) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1335429) (lf 3375473) (lf 8781415875692177211418) (lf 1335429)) (node (lf 125905692565667) (lf 126452897726560) (lf 125905692565667) (lf 125905692565667)) (node (lf 12027664488512300269574) (lf 9372062976718496792620) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 8523735119) (lf 747674511809495052) (lf 8523735119) (lf 8523735119))) (node (node (lf 81000834017453136398098442) (lf 3489890315) (lf 855785095410728998) (lf 81000834017453136398098442)) (node (lf 792728653582860428) (lf 1116976278525083672) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6375989323) (lf 837769591349788726) (lf 6375989323) (lf 6375989323)) (node (lf 16712130743) (lf 7969741112153366380552) (lf 16712130743) (lf 16712130743))) (node (node (lf 29139004465171) (lf 9328869428) (lf 127556906319946) (lf 29139004465171)) (node (lf 11437260579116744491030) (lf 9372062965723380514840) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 12765696389844702937114) (lf 1026922976333447226) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3195157) (lf 8191093036038052151308) (lf 3195157) (lf 3195157))) (node (node (lf 102264984453258) (lf 105559156588555) (lf 102264984453258) (lf 102264984453258)) (node (lf 69823216672815) (lf 136347495694364) (lf 69823216672815) (lf 69823216672815)) (node (lf 13208400238163494748198) (lf 1053967664244621388) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3522881) (lf 6493992586751244533782) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4630585349) (lf 3506553) (lf 7231871364596804927524) (lf 4630585349)) (node (lf 127005875364007) (lf 1117018061242564708) (lf 127005875364007) (lf 127005875364007)) (node (lf 15637995657) (lf 1026922976333217844) (lf 15637995657) (lf 15637995657)) (node (lf 1144045712696787118) (lf 101166210834470) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 1302673) (lf 9060483100) (lf 7674737338654227218470) (lf 1302673)) (node (lf 11879702695) (lf 837753100017549336) (lf 11879702695) (lf 11879702695)) (node (lf 6510223439) (lf 100061598548022) (lf 6510223439) (lf 6510223439)) (node (lf 1121531562716496056) (lf 1071957875511640072) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 84023517546404981246148614) (lf 864791188308672523) (lf 1044953873557159998) (lf 84023517546404981246148614)) (node (lf 100617327796375) (lf 126450682724380) (lf 100617327796375) (lf 100617327796375)) (node (lf 105785658228184424664121374) (lf 9150620990736868098106) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3522845) (lf 6124994653782087483412) (lf 3522845) (lf 3522845))) (node (node (lf 6375596055) (lf 9060483148) (lf 6375596055) (lf 6375596055)) (node (lf 140200551833759) (lf 94564040212524) (lf 140200551833759) (lf 140200551833759)) (node (lf 131407143297191) (lf 128649974775894) (lf 131407143297191) (lf 131407143297191)) (node (lf 3342667) (lf 828755799991205910) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1105927) (lf 3506559) (lf 1044931881579446308) (lf 1105927)) (node (lf 32438613270563) (lf 774702701744455704) (lf 32438613270563) (lf 32438613270563)) (node (lf 1044953874766004360) (lf 125351037075508) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 974931) (lf 7453115184498247565320) (lf 974931) (lf 974931))) (node (node (lf 3288473613) (lf 94561490010123) (lf 8781541985277836836906) (lf 3288473613)) (node (lf 532529) (lf 1026904284635693080) (lf 532529) (lf 532529)) (node (lf 1777813) (lf 1116992771199811638) (lf 1777813) (lf 1777813)) (node (lf 140204310257855) (lf 6493920523659648335884) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 48929945346057) (lf 1053942377423388726) (lf 8781650087062056714310) (lf 48929945346057)) (node (lf 136352328261814) (lf 102260621656092) (lf 136352328261814) (lf 136352328261814)) (node (lf 7181475939) (lf 1144019866924793920) (lf 7181475939) (lf 7181475939)) (node (lf 3244331) (lf 7969687075554907602964) (lf 3244331) (lf 3244331))) (node (node (lf 6509764625) (lf 125353386082390) (lf 6509764625) (lf 6509764625)) (node (lf 1597507) (lf 9150422824656682041388) (lf 1597507) (lf 1597507)) (node (lf 58830516477995) (lf 1035953265466703962) (lf 58830516477995) (lf 58830516477995)) (node (lf 3391835) (lf 999900282413105174) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1138699) (lf 83571944030232) (lf 8191291207615796346916) (lf 1138699)) (node (lf 1417261) (lf 774702705234247704) (lf 1417261) (lf 1417261)) (node (lf 44535388921925) (lf 139646433181748) (lf 44535388921925) (lf 44535388921925)) (node (lf 991349) (lf 7674521149379438624776) (lf 991349) (lf 991349))) (node (node (lf 1543675923) (lf 1144008871808172043) (lf 8781541988576371720240) (lf 1543675923)) (node (lf 3959840787) (lf 1116976278525394968) (lf 3959840787) (lf 3959840787)) (node (lf 1777753) (lf 864793388137316410) (lf 1777753) (lf 1777753)) (node (lf 3227913) (lf 7674521151578461880332) (lf 3227913) (lf 3227913))) (node (node (lf 972861642219094152) (lf 102263910301754) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 105015911211163) (lf 139646433067036) (lf 105015911211163) (lf 105015911211163)) (node (lf 13134604253569890156580) (lf 9371981922920320254016) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3473719) (lf 7674728321559367811092) (lf 3473719) (lf 3473719))) (node (node (lf 12013838499) (lf 9328918618) (lf 12013838499) (lf 12013838499)) (node (lf 1613893) (lf 1035922479141011500) (lf 1613893) (lf 1613893)) (node (lf 7315742797) (lf 1117021358502264928) (lf 7315742797) (lf 7315742797)) (node (lf 3424613) (lf 8781587010278994346006) (lf 3424613) (lf 3424613)))))))
set_option maxRecDepth 524288 in
private def p36498 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4bc602791d280fb013403e473190861cc2977c08101be0a240218098a5db03fc0ab813aa5d70a8c974c0f105d94b9e04581c725c14b9610d91988ebb02fc061854e8e2b1d7413445198a32467a05cc71501714b8e07c84ab01ad4b8607c8b59895a035a5a1cb43072a2d6203ec16900f94b7e16182ec8e47206439152dd879e079296dc4f509de467a96cd2250df54b5e03080870de64b0a96ac7330f5d4a3e94781eaa5a70f9495c523981f21ec23ddc8450f751ec604682bd01ad11e604784788e2702e491c813c8e1f02e43878713108620cc37d87b100ee001c20f447d811e11f2968c06d057e035a967d26103d54b260dc808325914b3606192cb81aa0baa964c1030636497a963c03901394b1606182eca587125403083e508414b060308420a57f0b2431f47198e3202e295ec06102b604f295dc0bf01a20baa95cc5dd08e54ade37f87caa56b1c3c05c47ad8f5a210c3d18404a5634ac405c482d909620b433752b3879a0bb2958c7150f2720643c95221817248840f552af84fe0b9a911c0170172488c37647638fd61d8a914c08d24514ab608492aa829f01ac0a752ab80d6072c0a647398372020c39c47a790661e9a954c1fd05411ede3cb87b6a54f0f4c17647398742064c3ca87eb0e71493e92780b8a54b015414c92a383fa088a388c711017148ce0fd9232a5431bfc384529f820604ea131c36f04c54a7626585270a394a6e2938df8a42f01b490b528b81a24a2a94cc08504c54a5e12992958eae20f293dc67f24f54a4e1c983d0a52310442c3478590961e12947c7290e894a3640c8760a51702fc176528781e24a1a944c7cf0f2e1c32385c7630fd61c2a929c2bf05d90a6e04480f10536494a943c29b05d54a1615f8240a5071ab4940c6cd106e212c424527f8eea1d5e4138756a43702e490d8076a47f02fc065923ea4fb01ac084814ea42f0afc90b527b8d0e1ab293cc8590fbf212c3ef52778b9a16223c1c78310ae1e6493ac2df07a120e641d88388e2f1c5c05c52738d060bd418746d78d2214ac36b527185ea0c32937c2fb07360dd242ac85710aa482a936c4af01ad4936077924ca4bb1a0c92e526b818618fa934c06b03920cc40a5525d85ea49723a7c0650e2a1d3c05c86270475499e132875d8172488c3ae475b90861d6a932c1f50b2e08ea931c8330e9949863a286ff90661bfa92fc063017248e40a1525d861a47e41ba525b90ae1e0a92cc683061a48243564707908a1c1a8cfc66f0d9a467c41552578df21b5a92ad18b0ff5494e02a80a2a4a321143ae524f8e1e210c382524d8112012c05146f38f6e02e43798718a4971c4c05c524987c2491e05c84210e26491641987b0a4870f9427b8424a483040c91b523f809a01f291ec08f0952035a91dd239017148de91b80b88e5320cc39452398e5220cc38952378e2a471409d472590861c9291ac0b92437486c37d5233859601b41978240a463206439b522f836e04ea916c5cf04511d2e421874aa45701a403e4733908a1cca914c1fd04f9489e259854ea44b210c3d65223908a1c42910d21b0e810676045819c8e571cac40c874ea43f1c9442186faa36f1d0c422871e8ea3023c8db46f18de21d4290ec8591023212c408422d8ea202e43788716844b089400f822c8343022c08881a0a437210c387521980da0b2c90bc1fb0481209632586f58dea20928c6d18d0d55485601080330445463e36a86f990aa1be4423c8470d991e0604581a0878b1a1c8c743c3878a03441e146f78dee1e028fcd1f90f05081e10282070cf9484e11b8fb6a423143c907c5d10d71483608e817ea4171a1c8fe51f1a3e21e0a904c8370ee3212c3b8520785a20f42902c69f06ae1af2901d1b90069480634986d6a3ff1e643bcc8570ef147f636186d6a3f721548fcc8570edd46ee18787738d9a46ec3b951f785e608dc190482f905e19ba8fac69b0dc947ce3f287f90f151f7642b87dca3e3215c41a47d190ae1f428f7c5770cf947b641d87728aef00bc0188576a3d7082c1648278a3d31a6428191e7826613ea8f2c2c704ed478e1628278a3c31b0c369864910aa215c40f51df8d5647762ac883910761fca8edc693072a0c828ecc1ff03fa0e228ebc385071202340fe82c704f147561d68384a3a701a407a807ca3a3043409551a787e6469a8e7c08f09620fcc23e51cd821204aa8e5c12b005e08a28e4c0bf0186151a8e3c7b3238b206439545af8b4a16bc33e51c38192033c01a51c18c0646fe3408581237b1b343ff91bb907621328dcc1ff040219f28dbc4b308f946d634d8544a36701bc35c869d085546c625d80d69f033e2c7a684ed1f011afe34e86bea35f1a6c35e51ad8d3a1af28d5c4c50f5a210c3e351a9858619028d3c08f096211da2a4c08f07da469a2a2c54901a615128d3c4a908ed469636683d11092212c3cd51a38d8e11ac2ff91a18a361b343ee919f90ae211a8cec20304ed466e36385ff08d617928ccc67f0d5a15f48cbc8370ffb212c3fe5195851a464e366876b104e213a8c8c6c708d614828c7c6ad0daa463641a918b90ae2152357c67f0d16141435751898232066a8c3c67f0d1a1aba8c2c4d309aa00d28c1c60705ba19428c0c6c905f60e3c1b9517f84060b14124517d8d8e149c265851a89171814245517b85ba181c1465179846e094a355c67f0d55) (ReplayFast.packedGroup 6 0x195c2908a06a77f0bd41bc53bd83fa09e2524c087010229229ddc087010a4ec29dcc83910254ede94086aa9493130424649e793ce1a6c52485010d0a020c50393b5a53a4ece3f088390d554ec62af85e686f70bec1cd837aa75f0074111466f8b3a202c337474383ca1d0c04c53ad80ae02929d5c36f07494ea602c8228a74f120c961882f274b1c1c3d753a380c613dc42591c702854e860d4809887430ab41e783a0a73f15b42f8539d855a0f3c38b879507414e6e06f8485008a02729ccc03f08424e5e96c8076a72b0b0c257863c8343070c0d053938ada18fa9c8c1bd063604ea9c7c0e1008a122404e538d839205329c5c0f905d54bde2ba92f68b7712b42a345b58b6a16ec33e43f787ee0fd433e4715810a0acc1b78714a7130b041e99384a5db014c976538790321f8428d5379a6f21cd29c2c0f905d94e0e0d281e4a70312643dc537f807212249bec07726f74a8404d53798dfe01da9bbc03900ed4dd60028076a6e7072c0a55371a3fe0f429b7c0f5265549a60b7926926db0074915536b8ace161a9b4c1c905820f4c19883c0a6570134995536785860b9a9b2c2c305d54d8e06a936181a2151a9afc2b524954d7602980a4a6b70f249acc30107114d5e1e982c105d90eae1d580d6a36307348d853558c8218fc9a9c56d0bed4d462ab84c4a69f0f8420f534d8212054a3a1c7070e854d1625d9344a69712dc21551b1859e46c29a4c5670bed4d1e95b84c4a68b1b8499651d180b247429a1c2f506e54d0693891f906e54cfe244809aa67b0c3499dc7710f360f4299cc55703cd4cde2d5842aa66b1cac11d5333a4b6211a998c05501514cbe27b8142a65b0b3c320532b82ea48aa994c1cd0a8d4c7698e83c087d70fac215532786d20f02992c59108554c8e02a80a4a64346e4115531f809e48aa98ec2cf0dc54c6e1f08420a63312ac215531781aa0f0298ac04b01494c4e084814aa623088c10085f6a61f180c3fc530d8f8e1312985c6e10a994c2637082cf07911c7e01d81010e3e01da983c331260b07240a8530380aa4bb607980a4a3a321148e8812b0b06043c33e83330d6a0d8a971c05301514b5e3b18264a5a71c243908124a59347141f8c70100ed0fbe1f883ef0cf94b1e0dd87b8a5830c843bc876ea57b1be436952b9809a48aa95ac84924df1fdc2ac52658f8a212292ec1090299495e0ad922ea48703cc051435180aa028a1a4c3490cea0d42900c6c324ad1d3e15c874ea397127496b4263810a098a42bc0e70989214e04392b890a3021c969484f856e4b22426c06724c9212e24f9242878b1b0c1e2484580b2472a421c1b125d920ee03792e2906706c495e4831892e4b02417c081258d209e364925c903b1b24937481b8d86480203bc06100ed179636285e48bcf1b142f345e38d8a178a2f0c6c50bc1148e36385228a3f1b1c28f451b8d8e146a2bfc6810afd0276040809c84cb02141324195810606520ccc0830331108603384208133020404c446f810e11ba20fc067083d109603384248847019c21141978106065a11dc0650475050e0318142827b018c09e413f80c604fa0a0c063028104ee031813a88db021c2364471810e11c204dc0810135027e040809e8917130424543118d060c42187c683061d0c4e3418312861b1a0c1864269810a09a2239c08708e51ab633f86ac8da71b0c36943738d920dca290c6c70a411476363851c86f71b241bd43798d920de21bbc6c906ed0dd636483748d6319fc35846d58d861b5236cc6c30db1099e04282668b031a042c0457b8d0215ea2bec6810af901f6035807c903320ec41741079076041a404c83b10111f5641d87d48efb20ec3be47ff90761ffa3fcc84b10611f0642587c08ecf212c3b340179066005a390c8330e411ee642192b48f43210c3dc479f8f421e7a3c6c7a10f191dde3d087768edb1e843b647598f421d6239fc7a10e7d1fde3fc87f68fcb1fe43f247c58ff21f1239ec7f90e79205641388149017209c40547c3904e1f0a400c82710011bbe42b86ee901f215c407480590ae20123cbc79710391fb63cb87ec8fb71e5c3ed47cf8f2e1f3a3d5c7970f551fae3f5881a8fd320643f447d990321f623a3c8190e8d1bb642286ec8f4b21143d246cd90a61b32424c8510d9920c642486cc9057213c366471b909a1b32337c8310cdd1bbe415866e820f1c6c08340178dde005a376c6ed002d48be0818063245d064e0d78192a60303bc025922aa50b01b494252718d0649c294ec6c725391b5e36186d6a4231a7490851eb811a47aa8f1c08d23c5479604691e4a3a301648e84477811e11da054c08901510906036824088f7023c23d424980da0922122c06d0489090e0368242848f01b4123427d811a09f213bc08d04ed09e6046827884f7023413d519d811a46720a5c06b0295054e03581528147022405140a78112029a0a6c06b0299462604591888337022c0cd419f8116067a8bfc06d22fd1c7e37e88450e3e049297fc16b24f94bf60b381e6a5f7055493e52f98ad20ff20c9c0830202068c0c952f78ae600d297ac7750ed7209c3b5415180d6054294fc1b900ca0c6c94f52b1809603bc052c08901491cde04187368a6314cc29892b107494bce367854a885701bc215528d8e521e4239bc19904d24a3439b47958fd61e523a6c74d10661e423dfc7970f7d)) (q (ReplayFast.packedGroup 6 0x26f418d81a31e7525fe1798121061d242e41388d7127625fc08e8e97106e1dc44858e7385e60c3a3c3c82711ae1e1c739893a9d2f461c28089769cf3023c04686010c16262c9a489829ce71a3448582171cb70bcc92c491f834a3b62439c46308ce488a3c3d46f0f0e00ac13f801b0446396c48f808b011a402c063802b04820f4c4394e5b818e00ac120827f0176023410b8f051ce6396c74b825105d6421a72dc089011a09347538e791cb60f4c754831b034a229a739c0bb265639cc4504f0584fe031c05d8089011a022c7c78f049e0f19fc1cd83c48f0f031c13f80bb05d61e1a77acef51e060c6c78549bd8112022ca3894488f0f098441388d7018e00ac13f80c5011e006c04683d9071a0f2c4de8f07201a089c9a489630d1a0bec3c38374937b0984047808d10f617d4315901b1f3a26f280dc68d0d122572753c24d04963a9a804c77324e1247e04682db209121ce439891f114d26f6459818d13793e76306891a9f3320dc3b892709f1f0a24175901a9e0f0224045828505023c1a7a9c68d110d1e1e3c38f4190721ab278ac55f0af939ce7a981a51ea6022404681a31db9247e044808d034a3c5248dc6c9110f19fc941487ba8c2233a43bc46b0bc121ce8268f9d063640da437c46b0a35209e063802b04820d6ca378f4110de209c43b81211209209e014835b003604ac05d922b123621cc43d8887031a39cc48f882728d139ce05d801b245600ac0458f911ce608dc12688911f1e3e642e68228904f0c6c1268826923f022404581a91cad246e090890b123e06348048133123540260458f91046e4844496486f914e21bc28788b9026622e445e80c9018a230c2a385030a4e40027a0c02906b6006c095946f011a022c80488a7115621bc45082fb061e1dbc3bc88b905f63d02804c02906b6006c09580c700560904a37946d28ea402443d5475a8da00a41ad801b025651bc044808b1e7604cc0eb89dca8db0d6c43b81d712a53d0634c81331e820c8a79dcf3b034a3b527a0cf4106de3cea804c2fb011621cc443830f031a1dbc79d8f5124b60c6c1ba48d7a8de263480488d7031a2852806c089011a022c780900b05064032804d00928da24c410b8826a01351b44b380c70056022ca3a82412012085c498547584fe006c0158222a8db259c17d86c9011e006c046802b11fa24c43419473041e08a418693490eee51b452b5473811202341515009a0120c6c7c75471a8d20c6c79d81a91de951be062802902a551b62fd86cca8d7168c33e54698112022c7a881a91e054cce41586f50c9138be364808d01160de47179332904b20944155467905620042bd4f53811202340458f0503523d4a52dc9630736296aa32ca1b07362532a31c2a1018e02ec17653c1a782178a4e5d4570d59193641586f50c992716047808d0bf6181430189cb26922712a30c18d1419517e36487f8a8bb05ac1eb54438d92510aa24c08901163d5ea248f56a8b31a34a2c545b8c0a2122a25c7772895516619186ab28af1bdc42054558f1a0dd2a29c08f011a1804305945312c54a8617a91ba905f00e403b92a1105d514e9a489589e2306a40d18f10a8a3031c05d82eaa89f1bd4415544d8ffa1fe4331857ca89721043564f579eae06a47855449834606947715447858a080c121521fa43e04eaa22c2bf2879510e3008261108e496c1b954418412082c33e543f810a0aa438b543d83f6090aa1dc54d287302fc263543781f2131aa1ac4a107ca165c21254338b2e108aa18c1030e2550be043849f0f7150b615b81c124950fd61fa842aa85715442a054298aae15548b2429781e20a5c0515427838a0dfc3c054258d1e1b52a11c2bd052a50860fe8276a83f180c527485590aa20d2a0ec5812837465c3565419890611fc7725417a772178aa0ac64b28271bd441e5397a72e107aa08ceed02be3b52193d2790a390c7e18f8661064d503e01c84830135503628b846ca81701240925409811a0b1c06b540785960902a02c0ff02063b5a389c0630e25500e02d94018b0a08a29ffc05b006915be2b793fd8d4a19f29fdc2a903e20a0413253f9838604440a9523b836248ec0a053f7838a0dfc16383c0a7eb0dfc8f253f38bc64fc61c693ef84b60e0a177c7e510be1f8c40a86130bc2197436942e985de030417453eda3da1e729f5c3a706020e0a867c4c123c1293e2ae857c944318648674a078b3a271e40287fa9257184c36a478b9256288404187e50f16281c527492b938e1e2c52786c312554fa63018846a7cf0b1c1e453e586b61af29f1c68310554f8641586f50ca14f7e179877706194eee2fe93ba8a4714cc29145e58bf617921bbc39306ed4f76302871a940f021c9e88a06a7b720ac40a85e6a7b309cc1c445e58c2617929ebc5670be14f561c68384a7a71fc42ac53d18a52147a9e7c6870d554f3616383c6a7971e943e453c98982181424653c78ad615a401a478b8f1628829e2c087010a17ec2f253c385ba0a3a9e0c81510551e2e3c589c78c0a271a4f3c2730be526ae366865b0d55261e42382f524b60de2495c8490d0624aa465c27307051e2e465878b03ba26aa3c5c9e70f16261c1d686e70a4a281c04180870a3e1f8c3e18a49138d1e2e36489e70106021c042878b06ee0de41c686590dce211c29287dd0a3e281a3c5c083010e1e2c3c687e50d9a) (q (ReplayFast.packedGroup 6 0x250641b87fd0af524ee35086e2925b1a24355490588b64c6422f48fd8cd60c42475c55f0af5239e35183b10dcd238e2fd852911c619a432f85e1243a1b4a471c5290bf60bbc45c48838aca220a46ec60d012e231e41587c3092122e6294851a8917499424548a78c22158c2f04415881a105401a487380ae02a2359c08f011a4d4a048c6b312ba02444ac8873283e086c48248738f0e21cc359809112b2180c4ae88a70ffa208445c869b118d22e63c380c7018a0f2c448c3d5012b0b4432540918122257445380950d92023c044808d2692258c15089050bf60b443418824904f1a0c80446b3811e51bc3c380bb00361acc45c922b1122031c4138873012a024413f80c9018a0224016808d011610ac4f481331f7e3be47c98e7d1fc23f5c1b780751faa4e9c1e58fdb0d36113435e48b990e6031c04a8787019203144f4825f0d360f2c528854d14460e6c295910e8d6708dc3c3809110e622e446380c9018e18f43c3809510e600ac120946f018a00b4046869b08560f2c46e86b311ce296c47186112119239e7d890b9216242cc30884ed13d9238e045839b06de42a44fc8f9109da405a46ec08d0116422c80c836f216d22864508802917308dc34b808f011202342fb82a1054617d42ad82d1041e183c2ce880d11431d641294873818e025404887870192023c044808d10e617549a4863d05420a8c168820f018e00ac12088a11496259c52b82370c2242ba450d01b0d5a20dc41e87710eae49c44829179125921ce450901b01221e1c06480c7011e023443990db223e1ab441b87fd117218f452285dd225922e60478089011a4d242fb8a370546156c301820f0af921ce063802b048202443c380c9011e023443988dd0c7a4d2445c860312b12376063802b048221cc453912c9173229c0478089011a4d244ac82a105460b44107864b283e22ae3ff8822914f023c046860f0c2217d44b148a1818e00ac12087871496259c439c237215921a634e86ba904f3f640ad8eb8812b0244044808d054624ec047808d104e260c9a4898b0d8a17ec04a8f53131902563c388271306174c04a86ba904f006c015857904510a1e8f6830c84bf144c35e40918122097c4c6878712761a34a378287071a1ab4346867f11ce39e4046808b106e20d43bc87f90d8e199c3628e411c5a38c419082b103ea06dc0818736850f02443c3893b11ce51bc06380bb00560b6c12082eb1f8a423c18d90e684bf024449d8787114e025435d85d11312239c06480c70176023c04682eb04be0b6c11b90952692421c4c5863d0bba427212fc98311ce031c05d801b00560bac11382db043208dc81c40958192031c34e869b012a46d44bb89891326238c4c586430c4644aa12ec7d109f5025606480c7011e0234338869d0d3623aa048c2870f0e023c046882711fa28544e880911142295a048c287104e1e1c4e88a1511fa21a4047808900fe006c046802b01164d2451f8931045608748078f1920ca412c0c78191012a024412e825f10e5220e2e78586904f220c413878711720324062808b13ae151c4554883904e1e1c46e86bd0a26277445c81d7110523e62ae8681233d237634d89d713ba14a44fc48cf919e3bfc23f8efa919f120c2428ff2904f209c3c380c9018e03140458547119e1a6c1e588e3204a443c1cd9465031a2372471c8e313fe14ac50d48e38a4e14cc51948cf8f0e231e28786bc91870f9491148b382663f7a455c18d2049229e063887b80560902413c94d114e06344a988e328a61b2406480c50116151c4a3929d0a4e1f947198848850f1e1c4138287114e25340c6808901163c2404b8940850f51bc3c3882710f6230c4ff867f018e0224046802b0116063417d86c9203a3c247c982870d9a1e341ba831b04824052450c26108d6435243dc82710f619fc36488ab0d9a1ddc45988c71142087493848b3917a19fc36488ab108e1f74047808d2692233c45988b908d645f2455c08f011a180430588cf2692231a43dc8270cfe1b2443d9453108e1f744a6818d253a251a43dc787104e19fc36488ab0c161fe441b86cd0f1a0bec43d8375031a461c28089d690f71e1c413867f0d9222ac30587f9106e1a3443d818d11f121ee3c388270cfe1b24455860b0ff220dc346887b11f3275c479c5010d5521ee1cd838d0f0e209c43d867f0d9222ac30588470fba0324062808f011a4a744fc85470dce19c42fb48eb8c8217e243dc67f0d9222ac30588470fba23ac506887b253a27b2475c6c90c16211c40782fb01920314130855f288638bc2f1838d031a183ca3288d78a8e1ba2455c68d0cfe1b240478089011a022c30387f9106e1aac28088ab13da4d244f148ab84c240740d28f2491373d540d28ee0904f238c3c3946f018e00ac12088f305f619fc364808b113623ac0c688f91f264054366831b28a91e1e41388d70f0e22ac4b588e30d1a1b24475888711f3023c04688f8938b0c3c47dc77710821aaa47cc6090bfe23e49a488fa92d71b24047808d1d2e0b441e989c51d524d244b185fb12d53aa636489590c0625ae33f88870ff21a14343882112d6192c753c60f0dc9271634686c9138a221a74bc089011a0a824dec57d121720043ba48ab8f0e239c485946f104e235c49d88ab0d1a031c044808d0056022c12086ad107a1d5ca39820f05420b441e982532892) (ReplayFast.packedGroup 6 0x5186244804501c2140c9e5c40527961312a2ac083020606dc91146f38106019c27481bb0de64d3a4a0c6890aba25043565453898e115a144c1a9051151263018648a31b46343695443836203a4389543fa5321d8ca1f4743835203743a14f138352068c78954318ce619ec1a953a7837e4e6627b813c85130a2404c5393849a415299ec1a926794d4e04281f50dd94cf606e809a9df7010406e8efa813b0a2404e53198aca161a969c83d0d6149be3cf83d0a4cb18641ca9424a3831ddc18951778d161aaa8b9c6ad24120c3a8aec4f713b144b64858580a23f215493d4ecd8d361ae2730cecd090a3982528c6a314a123ee47d9272a21f086c49150e78cc20c3a0fcc1f903ee1bba86dc6ab0dde20d286ac4ed13b142e63d99245238a492c005813ca167157c2fe857c9d4715942c44e419c823a8a858c8d303ba26ba84cc5650b1942562ae857a8b931dc418945c58b9219c42e24efb83523bea787c1a903463c3a832c6870da540661c9920aa01706dca184f9d906e3e4e3b8830c9f1f086c9384e659cae39540d28e649caf06a40d18e569e4b087430585809df74b4c04d4e898d361aea718c03f00ee101c3d286fc949701ac0348f8e8633143c18c4a3580e6488a4e1c69f06ae1aea4aac5d11c610c6677d831900da01a400c80251e4a3b4218cc06f00da01ac4aa920506320d6c7ce90ab0d7a44647ef869d21290c669028319097a01bc03489c30d3a117435a90191f2638c24e1d2050d72402c80c4955863212f40378069003200944aa9065149611744e185d3045228d474485571111419634f8fd986b21af2525c8711246140c48b49c3897a01bc034845d0ba6287426089c2946b086c05e80cd05da12f4037806908ae0ffc51a8e37238128d6037806b00d2093c73a8fd91d1d255618c84bd00de01a400c8025149611742e985d1045241944aa8a35043602f406682ed00de01ac82a8f9f212b13b47d8508d85e64cf27cdc4ed1f35422e1f0939894970c6425e86a9019a02f4037806d00d601a400c802508ba174c11482ed14960d740aa908b211a39dc74c8fd989da3f62846d08b092e01b403580e7211a3e6c276850b0fb2286a846c06d00d6094401e8fad00ee13b438087d90a15422e037806d00d23a74820d04104a2424a843c21b209128d651a823705be26a251ac2df127925564aa823714694196480904d846e24a2825c24b049a3aba824d41f206f242c186502587c2101280ecfa702b63a4280bc24f02ca3d8a744c019004a08a480e8e89202e140c491821b14394076036806b00d23a7c80dc15b1f6d3a26036806b00d23a2280cc06f00da01ac00c80250ba608a480b901910e2223410d8f9b09da410280cc019004a08a4036806b0a06253c4918a1d0266086c7cd501780320094114806d00d601a4440891713be086c744ce89201f057c7cd500b8ba2402c7d8431986323bee06780cb0a8d0c66287806d0032009418c8eb11df63c96864824d22e63fcc8404efb80d63c9477d8ffca01b1bf43d28404a01738c42818fbf929e08dc50f4e319c6221d2792c06f063213b48aa8efb819e02f42634eb180de01ac0348ed11d0613b476543198a1e3efc06680cb00d22764758900b06323b4477d899703c222041ac83c91e4a250a77dc06b00d23a0c1ad815d11010c662878fbf1d62402c03780cf019a01b418c8357128608dc4f2869d0ba23bea18cc06b1d6227d44ec8fbf019a032c4cb831903c222041ac83c912860e547f643198a1e265c7df8eb12016276418c81e111010c661ac8943122e093c126831b06324cf2805c06b13ea0334065806d00d243247508fb902be22041ad8359132e0f244a1839521693ac6035850f1f7e01b4034869b0dce3ac486490c71d423ee49c4815f213222041ad8fd985be265a758c50f1f7e1a6c3738eb11fb2033405e824f049a0bb434d850f0d720064012905d1fe7174c1144fd980d60d6c1e98881049e440c0af8fd09d631a6c28786b90dce3efc0348ecf2712174475889e505be08dc4cb835712853efe2878f9d00d601bc036912722323f7c85584ed0d7a1a7434f8fb193ca08dc4a14f9d819e032c7ce4f93819e032c0358f931f62057c7ce8fde9f63033c06591271f3b1af434d854c9f27033c06580690d7a1a6c2a68ebc9f233aec0ae8e7c9f1f3d14736806b00d23d560ab8e7c9e8b056c0b08f44828708ec39581429e7701ac0348e8302ae39c2792c06b00d23a0c18d8ec29e334334785d15d1e0b165c8bb4efb8b8e4e4c2e44ef980de446275cc6190da5217e937885e9d670e5440d8ea987a239e63cf88609c83092c7594e33814a0a92519ca3323d138c611b888e9c5f033405e82ec9c5b0eb41ec4a5b90e249c443c4a578a8e1b9a528c06d00d60eec1808352949701b40348e9b211e094481d4a45849e09348284a3f80de01b451bc5650b8d28ce3e887ee944701b403583b10691286e38087b3083e001c03b43a183660e8250ac27d06020e12506c021004e00b4019918509c927e62d9943c93db18b42b685c093c7030c06086e10c8527761f6847693af1a8c3724993855e037c92549898a2e06624c1c1b70206050a4bbc3fb0cf925ae158823a92cf04540a94963882e01642c6495d896a17a41fd847c92b320ac40a85e092a720543f1494d9ece3dac2768f3c928f01b4121802b01ad)))) (q (q (ReplayFast.packedGroup 6 0xe0c8f5867cab5b0eb437355ab908e1f748c855a989824ad2ad3c46b11c556961ad86c0983b17ec60e53d38a4e4f4c8be524180c64902ad1c52b0d22184c36953f38c264192311c5630c464fcca124bf58bf62fd2889c60717a53cb688e9113090a3cb2ad0c61923c1567e178830c89af19cc26b86b8ab3b17346eb559b9d521b52aadc3a70602556aaccc2170619565e2999064ab2b505493d55938c321922ac8c11d1389563e29585012319563629986d2ab17184c2f0865d0da9562636186c71bdd561e18083bb0709561618083bb07051afe28a86beab07085ca98448d8982025c2464c1d8c0e3072a9cd3eb074e54e2839cfa509ee41caabfc6872afd5606260907e97eb18143038bf4aa971f543f054c7a98e552aabfd27b1f27466441b866b1f2555f63309036aaf7242c52755798996146aa85c5292a1523f68f688fcaaef15c433e55758a6614a46e05573a2fa371aab8c2f3138955be343868b1b7155b6344868b1b9d55ae33f93b6aad319e41c15567823a39caab2c6870d12369aab1c301076e0e0a9eac5ff1b09482e905818927a94f7e34193deaac30e548d2555f86021a7c33e555da3da54c2aadd49b06a60d540a655598d061fe28eed1dd279d54be1ca908ca83717f4a0d88eaa43b54bc90e9554aaaf086c846554d8eee5532aaac6230d1e1b4a86dc2f321b5554e2998dbaaaa308648cc554fa3da5536330830ca6b7066c9ad8386aa970eb4a5055498a561b4aaa3c69f06ae0d2aaa2c8051069550e17986970ddd55063448c2ea40f0e34903553f92160c4aa9ecea92a0154ee352834e9f3b3e748c35539a3c6526aa9bc69b0dc554d634486acaa670874a98c2f3061925de1fc8976a3834704366552f8ac6188c2f0552d8c0217fc5dd53dfa7be1b32a95c301074e0e12a94d1930521549e1799522aa4b17fc2fe8d94aa47083c18655218436293aa8fc67523a954763048940aa370eec35186e6a6b7066c9ad54a1a9421b9aa8cc30107720e0aa8bc3892a2b0e0c0e2819aaa271b142af85fd237b46f42be4f9d85e63e724acc6c50abe17f44ac551183ba0754581550f8a0236d22e4c5c90d55482690486b0aa1b1a442999200a7734ee45b54a7383ba29caa85c52b1b61542633f8681191d541e33f8683125d54168f98378a96b1a2ca5a53d38fbe4f4aa81c60329790c461798310a76317f49d855018d260e5436a54ff8d4215942e552a18d921a0c95051f1872649ec8f89342a95b52b432a86570bce53f64a98520a95b211c9ed87dd295953ee35085ca87f70fec1f68586a90f1a24a4388a6a9f33ae4a6bd4d710b553de1a694f5838604440cd54f3841e1632a63c3ad298d53c641b86aca1cf1fe438d883723da439c35645c18b9a15942e053198b9a4c62a77c81129db20843244eb98d1e3ae2a75c55f293153a6a0f864b049616722e0c69d0b81539e3b7830c8b93172441b54e58a6636f2a71cdff0a5237b2a70c0210451537e9a68184a3f34efc8fc927090ab215435554dd872634eaa6dc68b18e95366110858ca9af20e493d54d58c32509291dc0632475534e30c918ca7b71b149ed54d18c061b32a67c6c3299b1a1c44354cb8a5631c29dcc1d715a117969dc85e4a9871a04a6154c984060b1413e54c78dd21b9c3509480a98b1a6c37354c38d8a17f4a6149878d92261aa61c55f27b553063618687276d52fe3018e0aa97b4a043584a398bf6180c51c54bb8d0e1a3461a54b98d921b1462154b78d861b1464d54b58a024eda38ac1b90e291bce25186f2851303a41444a1b81ce286a4c9c081132550b6032942ca5fb038c97e543b895a50eaa15c49928554e8e0df93a2a7570acc9d551cb81ce472aa4cc60329310276021809ca6a701949a948e38c26238a4c4c1bb13110bbe2fd82eea8671294a19533f81c24cfa9d0c0412741148e265852294931814524537f81c24dfa131c2b304c5214e250885290a31274428484d856a2132425c06710950f1633f83c4a9170814a45547580b651d2236c49508d9489e0e39226a967071c0cd533d80824cf212fc35b04bd229e2fd88a6a9630e5440d5309839a4c22934c0f524d1210e0318842a727071c9c954658b4e5192a57c1c7231147ae2f591eaa33b0b148ce54ad8cd21482a55c083010a4efaa54c4bb294f0b2406b54a58982156250cc6c30d8e2862a51c6c91055528633a8382a93f0874148458b8b9a1aec35c85c30b820b2c197842f0b1652760fd8240851f464c147549b86020d2aa4cc21b0af94ece9d9917ca92f0eb437254958762275aa49c2190c16293aa48c2bf048d523e10c860b04aa293c3fe8754a91b00bc00e82288e1f1c3c001800f272d522e1958244a91307ec1225487a7721aaaa42c5670b11520e32894130d614d360a8934d030d520625a82c90bda18f2a3fc4bb28fb0734985496b83ea25aa6cfc5fb0c0a180c6cf547b8d2a1a2c3488e14a8f31a942b285c0a8ef03d417651d787120a548eb48ab9156192aa3ac2950b0a51c60fe8226a31b1a1c8c6446d87c611fc236546f87120f2a8f1c20323c54e4e08c8780a08341041279392a8db51b4590821b165551b610b8219167918ee047806b068e0cfc103867d07f600d231cc63901aa18eaa34c2730539281e2ae941f0c32281aa32c6710cee081ca30c2bf04851eb62448045092e0f84a3087ad269d) (ReplayFast.packedGroup 6 0x1b403586a52d92172c33c856d06a628941c696430d6228bc42094950f3e49d44d156c98c06183c8c68a2f0c5628942af910f25a55a862088882aca316fcb3d4a078d1e281a144c04105114eae0dc93aaa72f055c9cb562b8bfa5942475c5fd2c55037e2fe88ea813b037c04e53a181ba4e826a2c6c31a89542634195088a331b1c28c523780c648da9cec1b3273942e603190b8a02f093480b458b8d3a162a9cbc1b12d41286e01f80769067056c50d91c51066004c0029396a89b1a04a2656c785ca0b8c06b56c5871a49d2b61c6a10c6e1b92a09d4130d595b06265818d0a395afe37282c92b660e1c08b819aad7b0bd4b5dc12113895ae61da83b301ad5ade2fd86051b515ad615282a305c609f2b59c529103549ae060926aa33b17cc8ce85caad630ccc33e56af8cf219c41a645bd8b7a19f2b56c6a50b8d3aae35291851d5559662b5821f0b1151ee18287809eab51ecb2c4f458a564ad2130c261051939b67a28f551cd95aa617a96a89a8b1b243628d44a0131b2480456ab8c1a180468a569f811602341c45227811e5a7a2a5c54b244e07341c256a987260dd2b53c2bd058617cab52c1c302995a0e2b385892d065a8e02d8586a67f011499f56138cf207fcb0953af805e4ebab4fc3ed006939beb4f8e6f02b63d2ab50c0ff02795a7e0ab81611d015a76163827cad371774132569987f211da9c6c34f271a0d2ab4bc6770b195a56aba8db70a56376ab49c2cb04855a461678642a01713dc805568f8d4a3aaeb40867c9d1b18341494a459d563a34522903aad1b085c129568b842e49c2b44c34f2d0f045433e5685ad020d2ab41c5670bee4a8c2c4568186065a02b3cc0c10186190a755d6791d555a061828034acff424c27b8facacfb3ab427b8e7aacf70b34121567984a2092c74d5677945e285c29389f4aceb093c85649878d06261ab39c393072a3282b38ca950a662a4ab37c39306e52ba65748af70a662baab36cb010a4e2bd2755d08f148a3aaa387c0e7021f019c387410d821a043c33e564b8d0e592ab35c5cd0d3a171ab34c3050695599e17a82f319493cb62938f2caccb3e6493d56638c0a4802759c2df1d6559860fa8714acbf0e4ca6a565d846e37eab2dc60527c157561b395d4aadb1ab493d956cacb31a246e755d78d5a49ecaeb5657846e3082b2ac605110d535e16f8c56a0cb535c83250cf8c0a433a1d5c3a90755594e30991e0a25b44b418650838a664fca83dc0c1017e0f22827d04f20f6177484156518abe17828f3c53323cd593e16083c8ac9b184ca0a93cea3cf132c8f354ed8ffa53b2afed5fd108d592e348869319a959263dd87c8aa97132caa543278d2214cc26583270da556ce1de95b30705464658185051b75254e4a99190ac8f14042838aeca96b19fca5a4ccd8a023332b22c5e112a6147aad5c6c52b5555f6abe857ca41714cc9055643a9ae4fcab20c66d0a39482e41b88350fbe462c905851caaa3157c2fe955090ab1a1c42a52d3a5a615f212ec25d1069579e29295e6a76b14049da532180b64c821b2c15506c94a2694484c48e0b1e8438252d390024b4aa1fc2a9287d436e34690daaa071a04a81554b8d32552ab1fd5fd0edd552e099954b0a3945e6401875922f154f61ca86132a7914f605c87e90a793c562fe82df11563c52b1ec8030ffa1e7c41083d12c0a192ab1dccd9072a3772b1cd4c52c3a151ab1bc7ff283d57b630995ecac6b0874aae563385e61a6440c563184362f2a35dc3590d7558be16f864aac5b1a443498c2695d314a42958ae8ac57157c2f156298c26178ab12c21b2c49589e3088c96851f0b741475625aa62242c78a4c078d8e1b146035037a06e3c52b11c6c70d8a3782a47c237291d58862b186970c22587e11b859cac3b47d425d94c487fb109c1fe554baa9613eab0dc4b30a8d58664a985e0ac2f26f4186561587ee10aaa89c6812a25584e2c3805b044558462e98ecca76b1a2c9da458b8aca162ab07c5252a6d583606a82c911ad582e16f9482ac1312ec2a35607822a053a519ca330ab15816307838d23e9504ea098650a98319fca60560385b6192ab00c6132b2957fe16e88248c9b0b7432655fd8fba1472ad2c5152b4957ee2958eb890531fdc41455f9882a161aafbc6132a01548e1789522abeb478caf9c32f07054f9e1c493e7070957c616e864aabdf167440fc805103d57b63088dfcabd7173c2e155e98d861b1470b55e78c1e1b8aaf2c2cd0481578e17991baab8b07c400b875f253154b60fe8278978f54b4ae28bc6ab131b1c3628dd8a7fb15949fe53b78d8a56224d5c9ab0eee0c343338661276d5786af085ff0c022fc2af0cd970c1a303aaefc6670619505ea0b86acabbb1a4c36a55db85b60a32aecc2f30d1a0c82aebc689192d57560a68348aba7158c30885e2aba31b1c3628c7aab9f1a343458c26ab9b573463f852718e95736295852918d1572e62d852718b15726ae48a970a0a31aaae4c5070a022a4aae3c4c127a552f633f94bcab8b183463155c3870a0e1c04695bcab83022c0468386a277154c2ab913aab7f44e42aa913cab7b0c1c1848034a3771a0c8dd551faa3e56b2addc3ad07ad56e694e8aaaab6f1b1c3628decab6b1b1c3628d6699bb1b1c3628cdc935721044d54279857a09e2ad9c2c90dc956c6345868d199d56be06a8546a3d7)) (q (ReplayFast.packedGroup 6 0x1a8c523854d14ba23d432086191e0a457a503c0cf017a01bc03484c708b926fe4f7815f019e02f4037806d137e0d8c28889cd098e130485f84ed218926fe0af80cf019a032c03686a50d46291c2a68a5d11ea1904510441d934627bc435815f019e0334065806f00d2017c4df89650d4a0d543518a471126153452e88f50c8218641198235025e04c48af8ed300eb106c20e8075146926fe0af80cf019602f400c8025046e291c35085cf0a9a23d451e8229139a131c10d95809347057c06780bd00de01b40358069003200944be83630a22273426384c108ae39fc7da8411049a08a47d2497d82be033c06680cb00de01b403586a50d46291c2a688f51f723fdc2cb86412009253e449815f03ae234a4a0c6a312ca1a84523815f019e02f4037806d00d6273426384c1222a429c7ed831b0b2e442c36e912492471a14b3148f594ba14ac4f748ef928614ac4b448d7941225e44f388ee917f01bc03690a309ee42aa444ce9b0b2e3ada2e3c4e91f65171627b88328ac30bec1c783208a77083c12d829c82bf033c066815f0a76248c2e28a2b0ac2171c2e78a1d0c06086c4448a250c7e157c85992e510061a343bb894f24e229444be4889924614ec2b085c70b9e287410d86030b8a28ac0af862b2afe28ba2b0c5c5145614ec0af860f019e033433a86a50d42253c31f8a2f1e0e0f142b0897d071a232c47a45c78b8a28ac491853b00de01b42e38a3f0ab615b450e8a251472086c4a092d28b8b248c29d806f00d6006401283190b8a174450e822904363eac8ae90788b8b1594037806d2cd514ee0af80cf019a190429d8a2b143e248c2e28a1d0aba086ca4c88030eee49c44be8a512a62253a2e2c50f2c2114ee50f815f0c1e1a24356883d0dea14ec4d182df0b8a192a29dc15f019e033450f86890c821ab441e880b0c1e20dc3b8853b1f7e1674331867f0ff2171630289be8a77288c5288355111225f20afc15f0a7628ac18c85252a6e28bc2e28a1f0c3201bc03588bf143a174c803915d22c122fe18c85252a6e28bc2e28a1f0d1e186443394d5071a22fc7df910f140d22fe036806b06ae0d22433c55d0c06216442d885d0ffa202437a94e88b8b01bc03685d10b8914ee0af80cf019614ec50f86890d5a20d43bc8867145e52544a78fbf117e0c8417d897d075a235a45fc0cf01960e3446b48678d121ab441a918b107a1bd4405883710221dc4036806b1d721864a6a81c1071a1584433839b129e0d241aa8889924622249398121117d219e47a805f12fa219c51289d993ce09ccab448678c321a242fd88a70ac6178cac99595093e16740fa8ea48ac30b6c30395948a77033c06680cb017a01bc036805f003200942e285cf143a180c7188a2f24f61a1c41a918b0ef23a642e589d90a9a1a944a78eb5144a3f4caca853b0da20e6c4be89e705d6089c47a821920b914ee7188a2f00da01bc2e285cf143a180c343927b106a462c3bc8e9913b2172c352805f129e3ad45128fd32b2a187c310883d0dea194441b877110ce033405e806b00d247f429d8ec112fa279c175967d2cfe08c4301824d01ce4664a0e87110cd6158401f8323026e1bb2760c94f019a032c037806906d20bec1e58321064613dc760824d24e2248a7e9c94f145e0334065806f00d20b6c47a85f304e60f2c4be82fb07360c848fe8323049e13dc7604eb5a4f620d48c5883d0dea20dc40887fd0d0e180c2af861312564fccaa890b32b2a178c3248f07038214e41098ea581da50fa74cc68700da01bc2e285cf143a180c034855b0ada466451286132b2a09441258ea49c6301b403785c50b9e2874301815f29f652542ad894f0d1a5b2a0afc0cd017a01bc036806b00d2268c17682df02be16442e285d10b9e28ac50e86031d6a28bca7d8e310ada3a648498fad213a289430a8941212e520c22380e72122056c8454eb580da01bc2e285cf143a180c2e88a2b24f620d4aca918b0c262894876856d129e1a942e54e3180da01bc0af94ff29f615b451c8a25143a156c2e289a305be02f406682ed00d601a42e88a2b12825b34969894f049a5b24b3e89d89283033c05e806f00d213fc4ec868b098e506c1ff845682bf268c16f80bd019a0bb443380cf0196287c87e89411f7e08d486a8a2b0baa1a242bc86ad107a20d442086f523161e7c718815f145e1a8c1e8838d0e1f151c375415f80de01ac0348eb90c32535487f8fd31d6a193c0de84f70946057c38750d585be01bc03583190a4a54dc517861921fe45747e94941943e268c16f80bd019a0bb4036909d0c3228bc4a08a2b2c1e0c624a0ca1f017a0334176806d13460b7c84e8611144a01bc849806b1f5a43544d18a1f0d121ab441e86f50eae02f406682ed05be43f4433806d128228742b38e31212e094c22394f29c630b7c87e806f00d601a402f82351c6243e47568fcb21fe1134223861b21ee43c407381b102b600fc90d4e31a1fa01ac03485970c9644143278fd31d6a181422380e721ea056c1f08e30a1fb01bc036910921fa165c84d49418d5201bc03485790c0625042ea960b07fe12f422c56cd93461ac441a918b05be02f406682ed0af21aa403683152d9a28948768fbf0baa426a876c31513460334065806f00da01ac2b694fb13b228bc1e48395296243b427b8fc6ad9b1a34301855f2d974b9449156c980de) (q (ReplayFast.packedGroup 6 0x45f42ac84fb01061254920431f83ba227211cc0ff099e13ea0efc15f03be077444e815f0d0a077c09781dd00d601a428888a302fe0bccac841df825e01d4342806b00d2243449e82f30a2248344e24179825e01d40bc86850d5620d48c588370ee219cc48b8997128652c44fa86a103a727544f241798d4a05e4a6989e4825f01d40e9812f0d9e032c35480cf00d601a42a681df06c23f7c0ad8ebc83bf04bc06580750d5201b40118855071a57520e9c12f00ea21f442a8395144221d2097c6a900ea04bc0bc836103a6292c44041d3825e05e4342811d122e55c44a141798d4627d2097c0750196057c35480cf00d6151c09786a10d460d840bc89011fbe04cc43841798cfe01bc036806b00d239247ef911921563af4279815b111e21d42ca90da825f26d40f0889680eb1a140af8075063e13c40bc89b9047204bc4fa8a17112e132c35793b5106e20d40c487710fa247a427d896902ae54ac939898e825f08e44dc80cf019605e42a684f1063e057c03a86a90d0a017c097886511021aac42a918d107e0aec3fb855903a6077c24d87190f6e1ce4352861913c91ce6353859108460d8c77c412f8d520f343428a070d5e21548c6883505761f4439c86a51166479c09748b380d622cc4a5473990aa463415d86a9079a1a143538315025e1864502412f8d5e075c41a87d1106e1dc426593b509f604bc0ab92730e71281e33a8885140e288635294d3111d287e23085f0940f21d442a93b5071a0e6c0c4838510f108e64dc817909e2055406780cb0a9a02f4037806d00d601a402f80270046006428890c920023b448ac8477014a066c8b28f35206a021c1f2849d0072036c0db80770df6489439287b9084208e491749b9863e01d40af850109fe141c44089b902f227d43618a0713ca1a944a182f313460474500c6052375268e035806902fd2616036806b21920c6c80048b386c622ca45fc5ed08f905e606780cb0a8e01d40af831f117e13c45108178926f063494e41798d0a1a8435186ab107e1fdc41a8779106e19fc0bc838d0dba156407589a3130a1b1c3ef87850d0a19c44a18937099645f417a9343105a11842ef825b0bf2257a4c2c6c70fa21de43ef87850ee219fc02f82f306420c8c11b89e5130a132c8be929d24e649c49a184f903f20f9424e8047056251524e6c06f00d23b2c2cb8ed29347252c8fb8a0482f31a143518178917f1a840af8501140e27920bcc6a900d601a435588370ee20f5c1b181790a2205fa0bcc06d00d604740bc92732192400489e831b126d13c618f815f00ea22fc0c189cd143e1a842938a050d0a1404355883709e2149c4e685250cfe28843b886850ce6268c36482f524e61444416811d0aba13942088a009443032c011819b2a3d287e35186a10d0a19cc4f28943140e1aac41b877113ab14444dc89d5143b559c2724a07819e02f4037806909fe26e4a2989d587fe1044a8e89de939b1a8c34286750196008c0cd91d513460bd44e68881128222d24e6c5271296272e29381331109268e4b9852712f125f617a83749283141cb5d48bf83060c7c03a86850d421a8c45f894305e63ec44e58324917f1a840af8527140a057c29380750a020c7c34286ab106a1de445f82f3046e0c9245fc6a312950c7e48b815f12fa22fc03a85250a021a14355883d106a202c3bc89a312821a8c48086a112521a14192831f0cd60e34374860f0b39268e34286a112521a8c480852509ee08dc28086ab106a1de441e880b13460e341d68907137f0bec19049a38dd2183c2d0497d917e1a8c480807502be245c280806f00da01ac4a0897d21823ecc099851110e125f60af8075117e25043518901122e140434286ab106a1de44be866d09e60c924bec9170d0a01d40af8501117e1a8c48086ab106a1f448f488711282033c065806d0a22151c86449418d462404350904c917f01d40af89170a02033c065806f00d601a42a689330a5622fc7fb8ecb12fa01b403790c300d63fdc42a911906360d5448048bf82be245c499852b019e032c2a680750a021aa40368941219243348c684a513460554036806b1f7201a47508917117e11342238355218e42f435380e70b22422a4d1c15f122e24cc295806d00d6033c065854d1f7201a4750897d82b621c24a0c68510d624a4352890104ba13cc035900112021aa442a85c7124714441b1486b8b2e463212ec855063609748bb45c780d60c6c7ef407582be01d4497891706321a6c29589328307057cb3b852b0305107644b852b110101d60af806f00da01ac03a83190d361a7c34e88ef0a1e10742958131149a08dc2e38fb6883b27d40c1c52913a904c6037806d0a5613dc2758a4d046e430203ac0cf019601bc036806b13de107403a8faf214622fc276854d21521a8c28889650266224a03ac41d0d06057c036806b00d201d44498511030604744e6813110d62594511834914ba23d41c6892290d708dc18d8e73148e1dbc350918b14ba23d440d4131883a27bc06780cb00de01ac7eb8fdd09d23f7c4a0854c80eb27bc0af806b00d20064012850300ea39f47ee897d049a25947f08fa1046e111c1148883148d01d64f7886b02be033c065806f00d2017c099812f026225943528a23148e153447a8233046a3af403a9118883b268c0af80cf019a032c03789bf083a281c28883630d4a) (ReplayFast.packedGroup 6 0x1fdc41a87d10ef220dc3ef87850ee221c417988630d3201d406780cb00be151c4e588850dce56b436384cb22fa0e3443c8a5b0ab220b427c849d07d257649a181df03e603ac15880472445060e06684ff03f2224c097887105e6060a0fcc1f902be033c06584df0a8e2474293825c83f3253c09782f3019a04cc27f818380ea033c0659459071a295a097c0cf0196151c066815f025e149c0c188e71295060e0c1815f03ae078445641df8d1623ea0c1c15f025e149c442412f819a057c0358069063204bc449887110ea1404345917711ce294441b883510fa21e43b887d103c623ec93881dd0472011c092871d0e461c94380807710863a0a0bcc39107a104be18c80cd025e259447381f8825f04bc0af85030d16075c451815f11ce294412e811d11f607844b6412f82be240447381e11219033603a815f00de01b403580cd09fe04bc0ef9177106a462c0c189330a561b5c8c6838d0c1e05e448083530cf2172c75c892882f3060c0af80cf01961534066812f03be24cc28884ff22ee20d48c582e702f1060e0668511072e01d4066812f03be060c27f815f22ee20d48c588370ee21aa4065806f00da01ac011836706c6556c1cc852b0dae46341c6860f06a619e42e5888f03ae23221ccc98f149a49c410d96a114810e5e20e8075019a04bc0ef818302be1a2c35480cf0196153403680230a220d9c1b1955b0732225c4c782f5072d0e6627f9177106a1f448c588370ee21a2c33f806f00da01ac361852b0dae46341c6860f0576189c1a982f10732165c78589cd1fee13e422681bd099e4554073848b02b20c3a245c863246d107603a80cd025e077c0c1851105cd0e66037806d00d6430c7dc859309e61bba173c12f062a1aa41b1418389fe057c8bb88352316033c065854d00d60b9c0bc8511112e04cc0c18fde85cf13fc0af868b019e032c2a6806d00d60b9c4b4834f0a220bc444b839792822362173d177106a462c037806d00d614ac36b918d223242ac1c6860f10d60d244ad85cb0ada184c4af417980da14ac0bc86d683bf04bc06684ff00ea245c173811d03be27d434380cb00da008c9e788fb106e25cc3b8955b1ce6250a18fc56d13cd077e0af851103be2202173c0cd019e032c2a681830a22097444041df83c2265a097c1df025e033406780cb0a9a057c28788f504bb01ac79d816102b63d320fcc15f03c226ba0efc023003204bc0aa812a825f04bc28880cc825f057c449841d0631033606680cf019615340af806f00da01ac09786c303be19fc343825d279e20d48c582e70a561b5c7589159219240047c08985056e13cc43580ff037a056409d81f926690b9e0ef812f04ba033406780cb0a9a060c037806d00d601a48ac90c920023b447c5918d10aa21ac252842301fe06f40ac87b3238a04f212ec1df02be033403580690a02141c0bf888083bf057c09780cd00d601a417381df0a56140c18c825c85cf04bc06680cf0196153417381df83be27ba173c15f00de01ac034852b06323ac48008f8102b209760bf8892825f0334035806902fe04ba0efc183063104be4fa815f00d601a444b85031cdd033603a802300320334499812f03be04aa111c6050915077e4fa81df023a057c46c825d14ba1a2c4e282f312d20d54111425d82be097c111c1dd1369077e0af850114ba154c18c412f819a27d40af806b00d204bc2818185112d04be06689f5019e032c2a681d303bd033603a815f03060c640668917025e27ba0bcc5c7215504be09789430d0e0474a258e72825f1a1c08e806d00d604bc88f838d06a60c044b988fb0726141c4cb8355110104be036806b06920e3488f40cd83060c64a8380cf01961534066812f1422033c065854d1d620c640af806b02f2224c281815b200105e606780cb0a9a077c265815f0d220c64361811d02f225941798e730ede462c3ee86ef0da645f42ad85db0c1e11842f88a5483bf01bc03581311fbd05e618c815f06aa42c2098d12709da4462097c0cd1d621a440af811d00da1404864824d0b910336348831902be01b4497891d0a02132c864825d1202227448e815f0196008c0cd9035031a241ca9581dd121901d603a83190d36060a03ac0cd00ea057c0978501132e057c066812f0a02077445a412f80ea088a066c075025e033418c815f02f2077446940cd80ea04bc0bc815f019a032c09889ef0d361a7c1e488ef13ea0e54287910d0d6a44fa098c131025e077a111d0b102bd077e0af85271421074e037806b222e13dc7ee413182be14ac03a812f02f21a6c34f869d12d2074c28a852b149a01b403581312425074e0af869b03c210720bcc15f135e0c6434d89b50a56265a097c07502f204bc0af899d0a4e265a0bcc12f02be1a1433981790d5620dc3b881df04460b9c0c186a1063e149c0e98942863f04bc0af817904460b9c0ef86850d5201d44a582f3138a04741af806b00d205f2173c8850a4e2202111c1e102bd077e351818282f304bc0af89170a4e2472097c12f02be01d434280cf01961aac41a918b02f2077c35286a30a9a088c4d48eb91369088e11186a303ba2362111c6850d560c7c0f186a5062a20d48c581550ce221548c6839907260e5c30784f1019a02f400c8025140a25e4aaa8a0911ae279c16c821705ce088c82e44f18d5620fc3fb88350fa220dc3ef84cb276a))))) (q (q (q (ReplayFast.packedGroup 6 0x7141c14ed3ac260892692c20f28d132961c983951949335e6928cd7071e357a765c60d05211aee34f86ba940b0e4c5024ec18bfe56aa75ec42d0b0d23d678988f49d6f10ac22a4eb58d0e463a758c46b0bfe586428d4eaf856648da754c69d0d71256634089589d4b47cc290402d805a10aa750d3550be9247e48f8f4e918712744614e998996147246ccf0f11b13a56046808b26b13a261cd92009d0349142104e7f8f6e24ba73ec84b25aa262272dc03300620c2a724c6c50bfe1fe2720c5fd2c4938c635095769aff159c018827313ce4d24684c4b508ed32de046808f2691303620b94d896cf09cca348b5985462b3e07880a495970e0433e42f985f2047c1874a69a32e507a52ec609073104fe07f813e83ef07bc0fb830c94b71a3472d4a57990208645e04a558436085c6064a518cd60c32406c6f710191f5e91287d6949b180c1cc49af935e2c12525d2d903a5273630589cc948f1e8c2044a4184e64faa517d2250f45116e22d8a2f275928fe2ae9466947b039c50d4a398c0618146c24a35953e08745884a2f81e603bc22e4a2b80924092512cae92cda2c2a511c6a506a519a6511846b233619a4a7e4a238bfe11acb224a218ada17ca50bc27304ea089a508c6972c3d28262b18611282d281e93f968c93bf0e04a5791ea938b0bcc34b82372b321674402876e937315b431585f2935f27143158b07135e2ab4b508b031372589454b49c58d421b944d789df138a0d72502c6c9234927164dc96a116061a041d68a97157e086c80449afad422c0c4e28a9713be2814583862b292a2b3c1b382df23ea0e3499d89ae940b5a8458189df1372157c85987fb1006203c3bb9271157e0eecac2825b0bc6183c8fa949506cd26be1dd89ae93eb0bd49a049df93be2c242e88e8893df086485943f987f211f24f2c10d0069277e54b96a1160626e44df49d586960d3c0e496890299273610e8398867719f42e582070675272e307949486770b2c19d8240938b086c54b49bf84360e624dcd6a10c062c0a4dac62b292926be9388abe8b17162c8fa49a98c5654da4cec39b0d1a263ca2b927a932f12ec259939e931f08dc4df4985930a390474a4985930a093c126905e930b411c128909a85ef0bdc1874979856a0ac4154909c92e7125c24d90fe83d315540f4496d80c2039415480b892d31a2c29391de92cb06a402080dd0132183499e495f80aa490a4adcbdb04362eda4aac39b05f60dca437c4cb10dd253e34686ac929709cc1c38383022e52ca469c1a911a5250e0d481a31e0524f66bf8d09073632da499c4ed272d24be0d980eb0e3124a631c863d09761b9a48ec2c904f9245e36285fb122e20542f0958b0caa1be248bc85d1056194c36a490d8d2e08dc2b04907ad721b9a480c1a303523c3246cc8d91dcd23ee46b8eda91eb3bb40d28f5e91df06947ac48d9834a3d6a46bc1a51ea1234e0d18f089193085c10c8c8e916b22d4616821717a122d610d8219176921ee43d80d6916700f403b48ad9f22059c0ad8fdc9147228c0b3815b1f9d228e4568e7a825f228c0b3812e915b057475748a39d22057473a489d848e090c19b8206912f00bc095489380720262448c10d0255223e8dc93a8911b510413b488589662772440c2030b5a090a43fc2ad244121f62d3867c90f306cc7ca487587ca1274210487185f60dd2435c1cb02a108ae02d8035081e08aa431c1b110c521960d8885510c74a3c09d485582ae3b82386c7ab0e19210e0278587045120b607593388fa344ecadf4739969a08dc5cd46af8aca49da2edc203058a09022e4d49d009e030491545c782225a922c9c04d239914b625883f3085513eea6a82df1d5113e627c81e103ba29a227ccacb03ae2d9a279c2c3258a46a2278d465288a1632245c4a70c51107630f852d0da50fa6166824687330e6432e957c87333e4c356422b80b608aa1cbc4b308ed0c6630c8a4f06321ff41c8c38d104222421b0c53901710c66a6a9255283d0b9ea7785e084f7016c913425d840e091211cc03b0202068c07193790329082ea45842b2c2a00cc19b824483f3128c9a741f3892e13b49a741df81ee01a40e68b5883a712741f2841e830712149be415f84f609dc10585f082730444a594137837e4cba098c5ed257d03360528075804211da02fc5670be5009e28991ae8033017c01388810032292a02fc05f019a01d406780cb0262295c1d883628033008c00c812a82630d9c02fc50f02be01d40668027122e0c6402f888100d601a400c80252c22277c114821b203904be0ad8fa680bf1494371860f09fe154476696110ba2277c4f2855d0c0653b4a4c4027819a01d40af812f004e017c18c8ecd235e1494373855306320c540af806f00da1554098813309ee2554860413180da01ac0348e811f6e3fec9c4824f1f9d017e0af81830272017c0af812f0306009c18a80cf019601bc1b081d30a8e04c202fc15f025e060c09c8133112604dc341805e8307140428188928273009c097831500d60d8c7ee4137804e04bc18a80cd02be01b403588710a0604cc7db8fdd06c63b342e8904c804f143c27f812f062a057c06780cb017a009c00c81f910e2224c8bb88370ee204dc1b095310272151c442887f08ee029479641398822086c446413789fe07e444995070306017e0978137027203340af9177107e) (ReplayFast.packedGroup 6 0x22ca96ccee709ee16440d6831502821cbc96ac7b7257d4ace76c82511de24acc76f46f39dda02fc068815524723954915815d003e3b5477086f31db60cd412046f39dda057476a81c31dae0adc3798ef0a5a713a40fc85410fd21eca379c1671caa112c772843f08a23b9c77580eb0de54026804923982ce3bb2804c15501a2056c76a8ee1201248e476d5009a5a63bc40ad8ed508763b9c07181ad00c2072477182bb03863b5c041924b248a4b54223900908414b562cb843b1dcd4b4e25392d31dde072ca085239866a48e2969c4a509363b9c21a8eeaa57f13dc2115277a7563b72459cef11caa038c77181ad01a2018493b8315293a176c1238ed91dba16cc2d68ee71de6129487b86ff116549de7788e5501c63b8c06992771db2094476f8ee125663bcc91d8ee70b66082a959c0bf0b5a4d94a2382a2a47706b415d84a5247613dc77781c71dae50140419236a47742e491d8085251f003c76e84250b22511a93bcef11caa038c06881fb13f250f477385910b5a3bcc252908b28063b9284dc29505d53ec618a8240840b16cc778413584063b7404281fb1db23b5493b82cb09ee3bbc0e681ed0b2201c49478fb1040a3ba409a8e319dd603e484d42058186080c102857107f238c43ae43f98be60fe27d8ced91daa13b477684f71dde07b40158025003e035c25684b31dd63ba409a8e551f6248aa09ac3e500ce00f496191cb0f5e04d4376528fa3ce080c76e81fb1db200cc01580251e163b9c27b8eef236207348cd90cd01f549de1018edd03f63b64019802b004a0ad4779927723623bbc27b8ee70b7e3c2a93bc2b51de60aa476f91e7233549a60e48152a4870ab415d8edf1de603e425792d0868f12cc7774341a8ca125c15f80e70682490c01b803d007e3b6477281fb28010d0603386fb0dfe48942108591288e090c1238edd040a0d041a3867d1dc643dc0e081b91dde52bc76b524381ce125c03382bf00ee05542e38ed7010648bc2c885ad08423bcc922923906823b8c15d81b9249548e6120802f029d48be15f9445048e431c76c5227892a0f8c2375221801604ea90dc591058a3b7403190f7248a3bc42d984231dcd484e2a68eee828706f4031831b001a492c92f9263002208ea006c00b001a050a4c1c23b0e56260a906c0fd0f0147ce1a08ee2a3cf16b477851df82265a1a8cdc0f91dd6466c07a8e55049a3b6c06091e71dce477c12151e781ea39540ad81b1010a018407c8eeb01b220cc27b88b31dde1bec37f87b921ee0ad477193451de5477e01980c30855466e24a8497232f3ba42968ee6a31b0f4c984414b82aa056c0a58ed4a30f13dc83c50eda1da3baa8b0c43f1de1457e2eb827ca2bb023c7748ef108a23bac21f909d1dcd45662c88640a2ab01a407a80d6a27f051c030807101b2061c19a835506623b6c77182b703661ee412680851db23b7489dc29505d1446607c8eeb01b2030c05f8ee52832286c38187cf098a1554887c5471ddd44360d982ad0f7143de04282b32495051e0a390f7221705cc770414782e2051a87ec2ab05623b7c91c8edca19b12bc9854147a19a051c77550cd82de01ac24b849509363b9c7748ef3011e0fcc29690cd0d4a16fc03c9684a1ef124c0c38339065a051c7758ef1092e126c7738ef30b5658520a3c14701f203dc76f8e55030e43c619a90db849e3b6a0a3c14700d63e4c72a8187066a3b6c86d8ee721db10dc77850db892612742528ee91de6023c06b82c321ab093c76f50cd811e126424d8eef1de601ec8d850c7849a430e77083351db542fe1f793fea17b3b8419a8ed4a13b42f484e8edea17b03ac1f2849500d203d42259419217a3bbc85f90c3036606c40d78ee31daa3b5c0b8808b1dda46c49a88ef30f964914210859727f20d0476d50c3a17e0554225941901ea42c40758067092a021c2ab93510f8e1f343dc8747054e4acc0f550bfa17a3bbc22594191dca03d4075849508a648ac776801d26a21f2c92281f325563b5285ec44b283203ac24a8555098a1f2c92281d309d242c62298eeca13b42740d881af1daa3b5c7c985c6a13b22040338087092a03ac3dc87c708a603ac24a8eed213a4d42440c2a705520aac1578edd1db62204779509d8896506284dc2511dbd424e3238edea1230f4c770507982a63b52826c49b1de5077e25181df1ddd411e3238ef2a0130f8477250078c8e3baa7f0c3351dc13f7e1978ee09fa70f941f18ee708663b927dfc3151dba4fdc76b4fb98222509a7dbc4511de13ed61278ef11caa191c7d9c4511dd53ec60bd8ee083bf127424b8ee91dd6023c0ef4fa5a88e3b727d0c2511db13e560d793f91dad39fe778843f1dce112c7728085057201942cb84a507c23b849348ee308a2108473f8eea9f2705bc7704f918b5251aa696c6c51a593e162ab90589eff182c3048bf89137234c44d4f5fa9ba35e249ec93d1a820e3c67b4f5b99e635ec1c78d3c996b3d6c65a839b1a0d3d6e1ca8393194d32a649e8395072632a27acd18719e53416659839b1a093d4636491ba9a5b1b1c3648d2c9e9f50647bf4f4d9e9a3e142428eea9e9b122423f8ee89e7712e4b2885bf006610aa796c1b109da0502789c0ff246d3abe0428eae905f036c4174f0f8f921eec2374f0d862a2132785c4b908553c26a23944505453c1638990b91e07004c20f4ef98712)) (q (ReplayFast.packedGroup 6 0x1c5c37887190f6e1ee437d80cb10624afc0038ed500ee48bc0aa8edb1e1a05423c8c06701d61c643db87b90df6032c2c88831257e001c76a807702aa05340a88305022a431c9fe948d1db10cee075806708963b940da924884cf0afc175827f05da183ca328497083212cc0e48ee925861ebc3da92510f761fac3c885b10fb63b7415a85dd10a2472c314826706d20e740c78ee31dae4e4c19d47db857e09fc2598ee925861ebc9288791052a176c1018ed9132e5ad41d38ee3218e0aec76a81bd23951e46a2382431dba07b4396c2b52d3507262c881c91db61bce15f8f0905d507260e48e550b22125c07580670196165c77984bb058618f48d493450bae1b3c77184230f62035c76e808b03ea1c5476b4423856e01ac76a81bd063638bc1e6815b07461e443c98729244202e20e4c0cb22ba427477484b325a2455476d82c30b2e3bca0a1d0b9083d032e3968eeb01d6108c77380cb1db6050c24c8eef039607340e38ed51dc63b5c18d81c91caa056c92b91c51de21c0491d423594363b920e4c4231dce48e40658edb0e5a3bac0a184991dde073477181cb1daa0c6c0e3940501d6155c0ae92c910c5050e3968eeb035a402472a81431dc607240e281cd1daa50147778555046a1bcc77684eb0fb604f2379d009253d08d62118ee70387057491c41438e5a3bac0758235201239540a184231dce032c76d8065035a0adc05c874703863b540e58eef0aaa4b240f5843d0de54b2605f80d1079a0f3c1768ede8de7072c3798eee8387032c76d80650e5a3bac0758143035a0adc925926308463b9c18d823b002210f491b815d1dd9050e3968eeb01d6108c77380cb1db6020c0578ed7038607140e38ed51dc63bbc0a184eb247310f477650098e5a3bac07580cb1db64024041800300163b5c0e181c51daa3b8c0ad92c927214026778872d1dd603ac2118ee701963b6c8048ef30b5610c47729239056e0ac47718edd039a4b64a408eef14363d342aa9346a473108c77384311dca1cb477580eb01963b6c03281ad24961bfc50d843b247140263968eeb01d6108c77380cb1db601940d690090572492c37f923b943610c4772423588463b9c11a8fb3a2c2395211acfb3019608d476d4fb388463b9c7d9923b24ef3b942188ef0a47748e40658edb00ca06b450d86fb046e1c943dc808300163b5c09d81c31da93ece2118ee70e9f10ec77844238e5a3bac0658edb00ca06b406980d1092e1d3c76a81c90386072c7718ed71dde0adc041855501d6492c05c87b9248a1e4c3e384c5084613a47768fb31de648ec2c886411de21b3c2238ee51e9a520411b9276a47710841f08ef1088e3b927d9c72d1dd63ecc72a80cb1db601943a78ed501d6125c0e18ed7010606b40e48ee3056e492c37f92452012165c2a0c077000e1082211c0cb1db61d3c76a81c91dc60adc0d681c31dae020c3968eeb01d6072c7778065092e02e43f4924b248a155406980d1084615027d9c72d1dd6125c3a78ed503863b5c04181ad01963b6c03280eb03923b8c15b80b90fd2492c92281cb1dde034c0688fb31dda13a4a158423884650cc36785910c823bca3a7c72d1dd6125c0658edb035a1d3c77680eb247613dc77781cd038e3b8c76b9405056e0c6c041923702b64a7e7d98e54a4771cb4775849701d620cc72a874f21b73bb47d9c4531de11d3e276872d1dd6155c0ae874f0fb71cbc3ed85088e5b1cb4778474f82ba032c76d8f2d1f6648ea396c72d08a23952396c0cb1db61cb47718ee127124352396cef101963b6c0d680d1056e1cb476a81c303963b5c777808301c61d3c86d8edf26124cbc3a0929ea65f032c76d8065035a1ee4251930b886e3b9a984c3cd2709436e06590daa53f07ac2a9844d1dd91d3e3a78ef08e5b3bc4396874f889a48e2396c0cb1db60c6c0d6872d253e050476b81c71dde13ac27b8eed086a3b9a396c0cb1db60c6c15b81ad01a6034439691c50f2a1bc4126824f1db23b7c9c59385052a0f3476e83a301c602140fa896b0d9e1d3c2c891a91de54b9614a938aa5b307240ad8ed4a567510413e523b86363b8a7d9c1ad039207140e68ed5280a4e6477748b39fbe3b8a0a4c5b30485032e05f80d102923b5445980cb1f66090400f91c79f2648aa7d9c149217922ce0a48ed5017e03440aa88b31caa48ac00f8fe1048122ce0a48ed501a240247798ee125660cd4a4e41499166052472a815b019522ce05f80d10482007c0fd88b302aa48ac72a900925663bca459c0cb22c2034412391e71dce032c2ed8edd010a06b477984a5056a3bc422984511dda3bac27680eb1e0905260a485911de216b42d98ef31dce22cc0ae90b09167112c77283151f6612941f080eb2476108477187b3038a07348e29405026e3bba0a4c0bf01a2090c123801f062a48ac0aa81491de10cfe2528ef28293114c225843f08a23bb47728ee71dd63cb48e381f28197034472a80cb287a091c76c90c71daa3b8419788b281973bc472a8061035a02fc06885910b5a16cc2d88ef31dce129496c8ed50392070c7718ed70576020c071908b0e223b9492880cb0482176c0f68edd04c609fc16d82eb1dbd032e06580c5047a431c19f8149217e3b6296ccef10b5a3bcc2d98ee7094a4b9496c8eef039a22ca972ce55017e034412081fb1db2094476f82ed1caa3b841288edf07a6) (q (ReplayFast.packedGroup 6 0x35c2458eef1dd64b8407b8edf0f7b093c72a45418c7a19042f486db0cf9122e24c84a321da3b9a1c5c0230052032c06c80eb01ae12bc775422782223b5c0dc838d01623b6c089801701fa008c014802f01963bcc11380d901d6035c77584ab095a12a47738eef1dd2165c36885170716205c3de848b10a214fe2eb873b1db90e2e0758eeb095a3bbc2548ee90a2e02b491887e9032a076c29f42279de6089c0888ed70106005c0dc80b11db6019443287190f7e1c5c3f586f10a823bbc1c585971dce3bc429684371dd210c4775851708da3b921c5c6d1071a02c476d81130222005c01780cb0916175c39d8edd12d60c541c581508a832194018934b1dce3b840588edb0b2e01940888ed70106005c0dc924b0dfe4914459886b02aa05bc2a08e54916702c476d859700ca044476b8083002e06e438b86f1071a0454089801d005e0c5419c896b047619f476e81ef1f6a285476c8edf0ace285ca114865894a12848cb42279de602c476d80650222032c11386a10d4a05441c588650926129c90948658bae16447798ed70372020c00b87170fd618a43688eef132e032c2a7438b82223b5c0dc838d01623b6c0328113005e1cec76e81f510ca098c770827f02de395412693af1db1089e77981111dae06e41c680b11db6019408a8113002e00c400e802f0cfa15b42b2873b1dba0e2c0fa836f10ca098c134827f0bba3ba41138ed90ea2086477786eb0da234f2432c083002e494438884a509423b9c8e78ee88e770e1413e40b19fc202c22e2c47306d2457a2dec02f048502c60178240802f005c153802f01620902238c9891dd102c600b80b11de60aec45940b1802e0a9c01791e7048502be2db85bc802f0a9c018801d004600a40658edb056e0aac1588ee31dbe3b7400b91551caa02bcade837f0162475c059c24d1db102c676d82b71dc6005c15c8ef3016251f477740b19db60ac476e82b91de617b477485d7056e3b8c057837f1dae0da41558edf019600a4153801722aa395401190fd1dd602dc07e851713121cd439d86ff0f7e11cc238800707ca5064773842f10c63bb2057cedb05563b7c0658029054e005c8aa8e55056e3b8c01180d721fa3bac1588edd05723bcc05b80ab006200bc13e91e505ca0f049e683050dc24b4c3158eef022a3c2c76a85c51dcd005e0118edb21fa3bac1588edd05563b7c15b8ee305723bcc05582a701fa00bc06584bb1dde02cc00b83cb078e09f418a8305079a0f4c2f585552d120d144328ed4802f0ae477984b51dd212e477383e509763bbc01190fd1dd60ac476e82ab1dbe0adc77180b7016202bc07e8031003a00a41b495bd06fe3b5c28b89890e6a1cec3df847308da175c77291d71db207bc00b803d1caa112c77840b385723bcc25a8ee909763bbc01190fd1dd60ac476e82b71dc602dc05982a701fa00bc367863104fa0da41bf8ed70a2e262439d87ed0aaa14fa87ec2b91de6032c25790fca5a71b742f5867ca59307047ca83311dc549b60308551093203ac3dc87c7234e49b2787c49b097a3ba47a6926d0bba0f8c787523b806610ac2968f0b092612dc7748ef31dde48ec76d82031dba1774778843b087e10c47768e551dca50642a883e31e1e215a91dc4b71dde124c778843b087e10c47768e551dca50642a883e310ae1f2412687bb1db211bc0fe85dd1db91d2e30781ed005e032c2c8857125920c54352823d0b863b6c0a6843f057208ec0aa8e550e961bec21b8eeb01d648ea964c02f0196054a8cdc5d51de1260e15c84f70b2e260a7d2c49b094a12847758ee71dd2023c41d4f3b9dbe0b3477885ad287a3e82740c1bd00c603ac0ad919b245e1bec37f92250e4a04ec00580131d023bcc79d8ee7092e20c487b85911f4948be0758076a33706f403180eb0006001c002803d02763b643978729288a1edc2c888311dce16fc7798e8189360aec925492f80ca3b7404286fb0f7218ee0d98ee287f31bec91286fd271210dc2218ee31dce3b9415b83e107f23b740fa935301fa18ec1618ef3094a165c210463b87f23b749c48ee30df61d6c065938b04fe4a6413185a386d21e0476b43f9857a4b9219dc555036a3b9c24b833b1de2114c776861925a50cee2aa81b51dce125c77884531dda13a4969862113b60cea1a0cee51dce0f8424b8067011e03ac06584b30b463bcc1a0806901ea455496887b105823b6c76e8ee30b2e06cc74090f68683023c25985a31de63b9c77284bd0196395422c83410b22165c76d9445057e4b44a328ed900ba511ca4882431dba00bc8cd83f90c763b521a0c3e1092e019c075908b084205540ad87b71dc23b541a0886b0b8e3b6c1988ed705723b8c041892e8b4712cc7738ee5097a032c161915508b2032c25982c322aa395424b80eb245e1644845815502b63b5403592ab10d6007401881150b465a3a917c03f07c2125c03380eb29024d1476e8ee3010a06cc159924b0e221bfc50d815502b63b5491792ab1db603f49a952a78b5614b2936c0eb097a3ba47a684950989492616780f5254d48e61aa8ee0a4430b0c93650c787c212942c884210f6e1c0c85cc03f10c540267da8ede9e1b43dc76e486381c61f6e0b380768f2306d407584a500ce0ad404280b90e3247143db87910fb6165c76d9491062a48bc76a84f71e0604da3edc085056a12943c8806701d6) (ReplayFast.packedGroup 6 0x3b8c76f80b903850c5e05a85bc840b02b477380230052032c24984a50946125c7798eef1dd60b3497080d701ee3cec72a40b5805e02d41658fdf048102d677880b501d63bac2288330816b3bc42d38031003a008c014802f016a3b7c7559284816b02c476a85911dc63bc42d68ef30b4e02d403180ad1dce12940db801701061c5c07e925f09ee3bbc3f581c31dba08141b494c90bae265c31480cb25e508160588ed50106018c9ce41c381623b54041806306de4e7205ac0ad1dce3bcc25280b11daa06dc0418063002e03f4018802f01960c5418e8edf01d209042ed87110e2e035476e87330fd60dbc2f9847d1dd217744c4862925e63bba056c0b11daa06c40588ed5015a081476d8ee106363b8c8b08e55038602d42c8831500c6005c018801d004600a40658235062e3b7c41d83d31dd60f241e080eb0d9e1a84ade824d1de23b642d285ab0cfa3bcc08c8ed701061c5c3f586290bae475a18bd1610f7908d616090d4840b081405a41c39f6602d405680b11daa3bc42d985ab1db63bcc18d824f09363b8c76f848b1dd502d6018842b01623b5400b80fd092612dc25884ab1dde3ba477581bf010e03ac05a871303863b5205ac4ab1dd603ac0588ed500c6124c25b8eef037e005c2588ee9010e1ee437d80ad026613ac776842f087a3b9450d8e54815b02c476a801701fa02b424984b7096212ac7778ee91dd606fc04380eb24be13ac3a78eec815b02c405a91c50e02458472a80ad1db608d476f83f101d2286c93b4235805e032c18b82bf06e102b68b08e55016a4714380824f046a3b7c0568316846b02c4778843b0862504411a40b581623b542a080b5036e3b5c08b811921da0c5c76f8031085616d4823454181623b5407e813b0387070c72a83f18e9e504218bc0b11daa018c00b803107e20afc16082bd1db63b8c76e81bd010a0c5c92580eb21d914fe395896a87e302c476a801701fa008c01480cb01ae455406c8e5502b606c409d9237238a000c1f843719f4a3bcc2df8242863b0afc0178fb0862f498c992896a81730c5412240b1803a02c406080b91de60b0c76f82cd1db6093c8e38e54817302e405881111dae020c08a8113002e0c5c76f82bd057e3b7476d831d06e239fc72a8ef10a7e16bc773453f9db6019425280e30e210dc618e80b1062e3b7c15f8edb00ca044476b82bd1dba02e4041801710ca1c4473f833181c6395218ec1111dae02c418b8edf05823b8c15e8edd06de0afc76d81f501aa005c018925104d2175c2ee847d1dd10c5e7da8edb005e044c08a8ef11dc20cd412285b110f906663238fb71dd502e608881af1dad02c6014802301960c5c06b80d903323b8c0588edb00ca044476b8083002e3bc405c8ee7086210dc21f843b1dca3bac72a8eed007e093c7708edf06620f4c83d81af10c649b437d8eef0f721b8482640b98052008c065831701ae03640cc8ee301623b6c03281111dae020c00b803101723bcc2cb8fb5094a3b7c8aa80f91caa3bac0d78ee10e2e472c19883d30fd63ba483d86cf0c52175c23e40b9862e3bc40cc8ee3022a044c7c880b91dba190408981151f224b4c31e40b9806204440898115062e00a401180cb01ae02c476d8ef11f22150406c81991dc6019476b8083002e03f412d83710cfa14fc3708eef037602e438c92310fd21efc18e8ee90bd211f229fc0cb28de14661988ee086e31b741a2946e863b06ec70d8e1d07ca145c4c4847306e2175c2ef85d92d221b3c96d8542862f066477180b11db601940888ed70106044c00b80fd1c3638742498519063a3b742e28ee70e2a3bcc25d84b51dde3ba40dd851707ca02e49258719246249143df8989062e074c23983710b2a166429f47159f6a3b7c770838926d117160588edb0a320c7476e81f509260664771806502223b5c041801701fa12dc25884b91dde3ba477981bb0a2e177438c87370f7e0da44298fd31caa093c77093691dbd14fe27785d9233d14660cc8ee301623b6c075838b1dd63bcc7da8edf09174e24770431d83323b8c18e8ee106623e5218ec4930186066477180b11db601940888ed70106005c05c871924621efc1138ef31f6a3b7c84882ec862f124c2104227892603f401784b9097612d47738eef1dd2145c4c483e50b8906660588edb00ca044476b80830226005c07e802f071a06e4113838b091648c40cc8493097212ec25a87191dce3bbc77487bf0a2e26241f2836f0a7e11ca0ccc227022a044c0cc8f911de10666113838b02223b5c0588edb022a044c0188541102e06647748a150ea106660188227102e0e2c0888ed70106005c0dc80b11db6019408981150a821c5c3b1848b0f2648c41c680fd005e386c459873b0c863b7436786db03ea0dbc9d582630cfa1c540cc831d062e156c30085189167019406585d7142e19f42f588b2942f1b6c2a74817844e0e2c0888ed70106005c0dc80b11db601940188113022a150438c87bf091648c41c680fd005e3bbc50b8ee90a2e26241b78edd0e76175c23983e5102d285e76b847d142b01942eb85ed1167598476e45418a823bbc25188179e163b9a2a0cf0b1dce150424e8ee88917089c1c581111dae06e40588edb00ca020c08a8113002e02e42458497092a3b9c77485b50a59122e11381111dae06e4041801701623b6c032838b017200a401180cb0926)))) (q (q (ReplayFast.packedGroup 6 0x3bb405a8ed700c6005c065871124a208c40ef8edf07a64fdc1e08edd06d24a6413f82e883bf093c94f401580e63b8c0068eef03be081477981c309761b848ac801480e702b477380b11daa13b477681171db6018c00b80fd0636081477981c30e2248dc00a841b022e3b6c0588ed500c603f411986ed00e64a7a00ac0b11daa005c031924b24c6491408b8edb015a0054773420583be045c76d80ad1dce02c476a8063002e165c102822d815a3b9c08b8edb0b2e183c0068eef0062008c01480cb010a021c3c58edd1dd212cc23e80d70eba17bca7d41df822e3b6c0068eef015a3b9c01880cb01aa077c04280871dba3ba4164847d1de6153c2f7859729f61e2a0efc1df1dbe030408b8edb01623b5400b80fd003a48dc0aa824f245639520efc1171db602b477380b11daa018c00b82c3057a3bcc76e8597010a08b44b54137801a04dc7774117801a3bbc08b813781aa032c2a34117816a3b5c08c8031003a008c014802f0482090cb4785a71de102e601180290196036407580d7095a3baa006c02f001a3b6c0ef82cb1f62003476d81df059602c476a81bf015a3b9c27b80b51dae046408b801701fa00bc09b872f0f6e02e492f8085010e003c76e8ee9084a0dfc2c894c9049217bc1a1867c817300bc05c41df801a3b6c0178ee303be0b140748edf057e02e605c859104850b167718317015a3b9c07e80b11daa077c09b872f0f6e1ca40068edb037e13dc05a8ed7022e018c00b802f24be43dc0078edd084a0b142c881c304923bcc1a686a30da227da18bc0ad1dce03f40588ed503be04dc39787b70e52003476d81bf09ee018c00b831724be43dc9474317816a3b5c08c80e91dbe0afc44e85910171077e0068edb063a3b7c074831501623b540df80ad1dce13dc017824524360902006c0b11daa003418d83651dc500360ef8edf015a3b9c18b8ef30b2e0cc40588ed5037e13dc00b80fd0172003492f436583be3b7c0568ee7062e3bcc2cb83310a4a02d476b80b11daa005c07e80cb062a3b841e993f707923b74a9b808506ca038ca3b8e5486cb06fc27b83650e250cc60568ee701623b5407e82bd05823b74771831b0a7e04da18bc317038700c40e1431783be3b7c161838b01623b540df80ad1dce13dc00b80fd0e26497c0ad8855063639549248ee283bf02c476a81bf015a3b9c27b801701fa03a41278e551f6a3bcc0ef8713046b057486d41df805e02140438edd1dd2077c113c5ed1239077e05a8ed7015a3b9c0588ed501fa0da41bf8ee3063604dc94683a0838702140438edd1dd2066625a88be816b02b477380b11daa018c00b8083036e0c5c76f81df01d2164405a8eef09464b5438c40b583323bcc05a8ee30dc200a418b8edf046a008c06580e9044e1d7406b40b5862e3b7c05a8edb01623b5418d81c2862f066477980b51db602c476a81b7010602b4773801701fa008c01480cb05860e2c11380d722aa03e472a8eeb02b6125c770900b246e3bbc18a831b231a3b8a113c1991de602c476a81b7010602b47738063002e124c25a84bb0e323ba477787b7044d077e0cc8ef301623b540db8083015a3b9c03180171dbe03a418b87190f6e077c25a84bb1dd23bbc113c3e509ee107a0efcedf01d202c476a81b7002e020c03183170e321fb405a8edb03be0c6c7718315046a06647798189006200740118029019651f47778331044e02b477380b11daa13dc0db80310d9e150c28b83f188ee3ba2198c0ad1dce02c476a80cb03323bcc76f823503be0c5405a8edb06363b8ca3e8eef09ee00a401180d701d206dc00b808300c60c5c38c87ed0e221ccc07e803106621b3c2a18517117e3ba2198c0cb2cf20f2c2f6836908e10c5e0588ed5016a3b6c0ef831b1dc60c5476f823503323bcc0c480ad1dce00c400e80230052032c24984a3093a035c7778ee90dc2278c2f68227879656f4a3741df9dbe08d405a8edb015a3b9c0e18ee3044e077c3de42279dbe070c77180e903323bcc0588ed5036e020c0568ee7002e03f492f84f7268a3bba0e1c23501d2066477980b51db602c476a81b7010602b47738063002e032c18b8711109e070c39987bb09ee3b7477782270a8d0c5e0568ee7004600a40658493092e035c77580f70f7908d607481991de602d476d80b11daa02b477380310196035416782c91dc63b7418d81c3094612747778ee908fa18cc2a74199816a3b6c0588ed5062e0fc476f80e903320cc472a831b046a3b8a1f8c31701aa02b477380b51db602c476a80cb057a0b0476e8ee303ea0c6c4c1910e862f02b477380b51db6165c0588ed501fa008c01480cb062e0fc406c80eb01d202e406b8eeb1dbe0c6c25684a91dc63b847778ee907a64c9c73e43f1816a3b6c80480b11daa02d476d83311dc20c6c77180ad1dce12940db80170106018c38c87b70e2e1fac18b85970062032c1e983c90d9e18a42eb94771caa0bb49c280c31dd611f41b8d2c31dd10cc60568ee7094a02c476a81b7002e020c03187190f6e1c5c37880b51db6165c00a4317815a3b9c25280b51db6165c0588ed5036e020c0318017062a02e4102c7170e321bc43db80158476005421040b9815a3b9c0588ed501fa008c01480cb01b203ac06b8eeb095a12a477793a31dd102d601780b5017203a4a308ede817302d4102802f062e0b1416582bf1dba) (ReplayFast.packedGroup 6 0x3ac0f68e5500c202cc042924b24c625ac18a80b1004a01bc00680cb01163ba404780d7058204c4771408b9dbe00b40358edd0562017477580eb03da395403080b3010a492c931896b0e2e1d8c38c879703ea022c2ee82c10c5209a41cd8ee281673b8476f93570c7502c60358edd03ea0ac40f68e551dc2017477580eb1dbe009403080d5092612dc25884b91dde3ba4779808b259206fc76a408b810a1c5c3b1820480d707b472a824d0465017676f8ef1086e00960168ef11dce009400a8ef308863b941f081ed1caa110c772803f089a3bb425284210f6e1c0c431402580ba3b9c01680cb1dd60094774808b1dba02343d892d11db602cc0358ed503da39540d891cb056e0722045cee7005a07b472a8eeb004a3ba496187b50de2052c0458edb056225ac09b91cb062a3e5476a408b8296096c773802d03da395477580251dd24b0c3d787bb00ba3bc4065806d28ca0afc43d80b125a217e49f58ef301160ad42ee88511dae472c0c7898a829700947748ee71dd6052c9298eda829700b40f68e5525861ebc92881f50562472c96f8ef30c761cb416092ae804b3b9c775849703da3954075805d00c20034065808f25a23b6c01280b31dba0bb496f82c11de63b8c31d90f724c6213418a8131863641e2059c0cb1c5e1ec2012c05d0196023c9688edb1dce125c075802d03da395403080b31de60b0c06b802500d63b5409b8edd0bda04c413e86cf075a108c7714137892e07b472a80eb00c23b841e98ee30c760c6c05cd0f724c625aa059c49703da3954075802d00c2003406582b9049a3b6477083d31dc606cc1188edd125e43dc9229263084221340038315029601da02ecee701aa0bb49658493005a07b472a805d1db6038c05c8eeb026e3bcc25d84b501663bbc7749245010e50b40e4d0911dc504de0f68e550572093476c8ee1052a0f4c76e863b0f22472c10140b983da3954071849301aa033c0648061001a032c00a92e1095243f47798eef1dd206d4043924b248a50d442591871daa48e40a640b383da395400a84b506e23baa02ed2cb005a124c7788f090b5a3bcc02e8eeb0166176c90b82a2816707b472a80e3026e422c2218ee480bb3bc40f68e5504ce3bbc3c88edd016a176a016c02d25be3bcc1248edb0b2e3b9c1248edb1de200b496f8ef3057210dc21d84311dd63b9402e80cb00de1ec476e8eed0b2214b477585571e1d017625b84b11dde3ba404380b8805b092476d8ef103da3954016936505d63bcc15382c1057a165c77384311dca00fc77881ed1caa10dc21d8eeb1dda03ac24d892f10c500b61248edb0b223bc406582e305023bac0598ee700de017476e8085056202e477784b7005a035a05cc4311dca10ec77681ed1caa06d4936405d9de210c403781ed001a032c14a87b100ba109c91d91c28167092476d82811dd609fc2c88ef103da39542cb849703923bcc77780b923360b1476e829501650b1677780eb03da39540308085056207d48488ee3298a070431c87170bae4b5a05cceeb092e10640758ef103da395400680cb049a3b642c282951dca115c76e83e1010a4244771942d248a3b8405c841e85033bc400a8ef30b2e4c2a124c5910de5081e103824280a301449154235809e4a8a0f6c1ed1de108ce76f8ed904630af484d422d855e492a102c2eb04fe1cb2101c3471dd107b60f6843f1dcd07b61018edf1102114477580eb03da3b5485881df892e06c40ae84ed03be003c78241df82ba077a101d15d04060814779420388a23bac065916104063b9c84e8ee8840b112c77284511dd610fc773833b213a3bbc1a08ee8840712d4161915483db00340658f930299077e0d884ed0285070e24b931a82e73bcc25a8ee909763bbc1f2808703da019c0758493001a032c70d8e1d045e07ec1018ed91dba0aa414081b50e2e492ca1f8763248a4fec20f84210bbe461c27a84ef09ee19bc76a836b23e50526778923b0291045e06584b702e60afc08b894682e712dc76f842b006659ec823413782b642f208bd49101f23bac05acee1062a0cd41978ed51d023b8a039c4a5055e03a405a8edd010a01cc776923329123b8c19a8ed5282213b40de8f04816b511c03940ad8ace163200ac0b501ee39540568014817313dc76a8173029902d677880ad1dbe12bc06580b11db6093c7db8e5481630b342d68946815b3bc405885ad015902c616180f91de212bc0658947015b3b6c770844d1dda11442218e551dca038c0b3803f00ee0fe40594029836a50ba011c0f92441005e00b80bd0926131a00bc0230196005c16192e08047023c7748ef1093a4c2a00bce55002b3b7c1278f3b1db5003601880ad1dce0034249849d07e1003605a8ed701623b5400b80fd004600a4065800d1dde005409b81171de6070c25d80d701723bac97380f71dbe39540ad9442817304dc08b8ef30386003477780b9002a02b477380b11daa005c07e81b110661c4c11a8e54822f003477781370172005405a8ed7015a3b9c0588ed5002e03f400e80230052032c08b8edf25ce3bac0d888331caa455407a84b324563ba40aa80870e25045e08b80739f6a3b6a00ac00d1dde032c00a95af017100560588ed50362045c76d80731dc6005416082cf1dbe3ed47794015802a070c1168ef2802b02c476a81171db60054770831500e63b8c0568ee709da)) (q (ReplayFast.packedGroup 6 0x59322efd5350bbb517c41b45d9843a41222e2c6130c3238422dfce150c22385a2decfe302b63afa2dac09723260a4a119c2db046516c6315939e8b5f17dc2f885a7859219022d2c08524cd168e72d83f68b3354fc5274595aa7e507a2bdc21b2a7e5262103c34d069e0b2c103454f9f5e056c74d4543a1120dbc84f454188d6254c2f0425f8d36097a29fc4c12cb514661cd8bde89eb086c21244ef9046122e4048a1088f30114202870d01351096341882b0d9a20043bb842488e3182c10e87fd0ee21096528857c884714048bb442187261b5a20dc35507b90fe60d881e68473058411c43f185ea44b21e0c5ad07d10e2e42c87850fbe59041ba43719d8e120c762436b919e3fc21b2c61311d508d614a8234868f128c2a984e9083e1f5c28443438d421b9a1a0d31d0dcd0cfe8d38457067712a423b433982c620b48db940a8663127ca06432f81a650e218ec08711850c6e38d86630af50c5e1398d7f2a2d0b164c7880d14210afe30485ff1c190aae085819a85170aac145850f1c0614440eb8b1e8573143c6f842ab85160aac700851103ae2c72155d3b70bf613fca5e428b97622dfc5cb846b174213fcae38b8a850359cc65742698bee099e25a89dc84935a5470142338c0e18644559492845b09cc151420589821922101c605299d07b634191a4839354ac9f583a70222511c1a941c18d5a4a5412a41738cc646620a5c68b1b5d052630189be828f04848dd4137a3c6288a09ac68b0d1236ca098c031004204aa08bc4a908f103ee6d9852b1bad032e0e3961a81730c04a3d40b7acf617ca05ac69f0b8e0d32059c2f32d7502c630680972a51025614592f50619022e2fd95d280e719c4948406d8c1e017a035c4cb241501763b99582807b0b7c937403794420a743078094805b09cc2fb40258cf219c41a54017893207043dc401581d208b2006c0eb2701002e31c8641096a17da002c00503da39540058edb05560adc158824d1dbe3b8c76e8ed91dc20f4c89d400b800a02dc00a80bb03da3954065800b1dc60ab49218edf1dd602d4016400b800a02dc0064005800a005c77380150186002c76d8025093612547798ee907e64cdc7784025802a07b472a8eeb01f24352005c01503da39540058ed91c62005c77381ed1caa126424d8eef1de616fc08b401783da125c25284a31dd63bcc00b8eee801707ec00a80c104863bc44fc85ad067e3b9a002c00b000a3b6c006cfdf004a3b5400a80d9018207b472a8241048e486476c82511dbe3bc407c85b31dd63b9c09a8832800b002c0128ed5002a03640f68e5500c2093c1268edf1de23b6477080f907a63bac0ad81b1006e1ee492586fb248a286c0068ee5000e001491b8237106210c47734037804a3b540d881ed1caa056c04280831f7e00da006c01501b207b403b8e548017009476a801501b207b472a80611dc606f40068edf02b6002c76d831b049a3bc402e8ed88017003476f800b1dc600b60f68e55242e3b6401e8015004a3b540ad80f91dd606f406c80610bb63b7487b86ff245d003600581ed1caa0944127800d1db207ec76d400d802a03040f68e55049e090476d400b9dc600b476d800d0016000c18a80251daa06f400a80d903da39540ad921f00ed003618a80251daa06f400a80d9018207b472a806124964914394800d00d601b476f8ee504a23bc476c89f9287a3b9c2c881c2801b009476a801501b207b472a8061001a032c77580f91dbe495c2d1939c80db07b472a8015017a02ec006806b1dbe3b8419583371f4207ec85f406b83da02d472a402d862a009476a8ee3037a005406c81ed1caa0184016824d049e3b647788edf00bb00dc3dc92370df64dd201bc015004a3b5406c81ed1caa02140058edd027651d48e28ee50e02286a016c0251daa07b40ad8e54804b00340658153218600940168ede804b00340658153004a14647714025802a0094773800d0196054c0a6814702aa0c5406c80c3018207b472a8061036600dc76d824d1db201742c885971de63bc48ac806b1dca446450d8ee90dfe5204786406b8b0a466c2238359235d017600a80d903da39541268ed9036601848458ee51de251d405c8edc806f00340658fe102a5009600680cb029a442c00680cb02a6053400a81ed1caa009477580f9030e43c476f4025801a032c0a9814d002a030c0f680251de6061c19c832d2c2a16ac7784025806e009476f403783da395400680cb029a05540a9801501b2030c05e80bb030e0ce4196913f2c2a0fdc37d874b006a00dc03b402583da12f400a82d101f5005601280151db600b60f687bc802b009400a82cd1de6401c00a82cd1de600940f68e5504a23b647788ee1086e11342218ee71dda3b948638072802b01b401280e903da395403080cb005a3bac91e8ee9010e0174773849d07ca094400a8ed91dc23bcca1e9233293a0cd415785911dc63b540de924680bb43b4016cef1004a00b42d69046805b01ac773802505a2032c849824302e6251a012cedf1de2009402e8eeb005a3b6c15f806b8b660522016c05d1dd63b7c012806f019602c4016849b092a3bcc77482c3011e035a016c0b3016201ac76e82b1010a07b472a8ee100ba3bac0758edf004a01bc01680610196492c931896b062a022c77982c325be035c3c383d32b81022e76f802d00d63b74158805d1dd6) (q (ReplayFast.packedGroup 6 0x20cc0e043a3ad5e210a1d0c181119d0cde03384a5248d06060fd8ef1048603540c080d129120e8c3518337074259eca30845308a2153477687491f9a15447e74733928e13921d1c1fb1de2090c9b183a2837306e49d5836f0f1e1ccc0cb47499dd63f6a1d1c1fb009e16b4778969307423fcc0c0946108a611441d18eef079e1f421d1c1fb2cf65a4c3759447291251841d1835507a90e8e77985d500be0e8c2df8d5d1b0614ac80243a38a02357c6aa8d5b2b4e35221d0c1fb1de2090c06394890b5a114c770804f00d205a41d0418183f63bc412180c7291216b42298ee1009e01a47748181074305145068034830316b47789489009e07ec77482290ba615e412182a7062a59ecb49944728c2114c21f845102aa3b84107822f00e206041aa89731d560e847f48a471df90e8607481b303d609543a487550eb21e543b8884107420e8c938927b29ad291e07487a90e8e07ac32381b31fdd25ce7e68ee51f963f1c7a18fbd1f9225cc07581b3009202141f087b9148d3aae1e78eab1fd1102602484089dfb3d1c7f38fe500920f842044ee983f63bc412182a729120c54b3d9693288e51842d6843f08a205540b481751fae019c77e8ee91ffe3f347e08fe9094a03a404281b310fd3bf67ea83cf1f893ba624b80671dd203ac0d981eb0e921d043ca87b9074602143c586191f853bce7fd90030c8e3f3a778c04f0b6d3bbe7e685571f9d3bb67fe8fd10c8e4012775c6471fc53ba67e38eab8c8e3fba467cee103f6172602782290aca210a2dcc68b110d16de0fd922c86d7233c1b58ee91df916b6027922b018250f477081fb0b7216b42db88428b73172421f85b88b931724027922b018250f40fd8eaa9dd312247fc4eab9d5608a22dcc04f24560304a1e8ee103f616e44214ee789aa19f2772c06300ce3f2a24dc497093612548a84ee383be43fa770c04f03f610441144eaf837a3aba76fc60518852a762b38a9d0b5d3b7636287f894131a245044edb805a12d44f34ed980aa08a2692c2d11a493b5e36186c91a8d3b560fa82b104c93b1e2ba82710be53b160ef902290f306c40d788789d7b09cc1504eab8b9e51e2751c87b274a4e3a744c08d29512d9604192c69447125407580292619285e5118a1716c915fe2ae821b0afd3a06644853318d539feaa98df8890f121c23f85e09cfb3e643554e79875a0e0a731c35306aa4aaa72ac6c327bd38c64c18f5693cb01a402689e49c5f0864b184e1dad025ac270dc4ed03a536be04282a9249516fe2e285be9adf49fc12c4cb584e6017a64dc4e909d63f9a64ccc991b4218346094c998c1618245fb4c93aaf63e3a646c20f24e13216302884698f71b1c3648c3a98e31a04301945e921b0e3c9b8890c98c7071c0ce4c5585be555a621c4c10ca130c633f90e69763173c7514b7fa0d243ac12590a896e305747314b6d8c0a180c6d14b458bf61d2a5a1d1fb1d712cf630186051a252c7630184f4953b18bc9cf4a73886e3af251bc18d2c7e49ca511cb43142f285c5b8839b1689286e1c78870942f0e4c1c78b56942b186410249f98352231a103c679040d278e17a821b10a126ae33c83052bf1265e2fe8daa931f320459e81dd18a1262e2c684310b1126263018ade85670adc15990888fd31fa46b78b9d03aa2c1a4c1ccb51eb525b60899268905f45948b58f351da2120c417481b8736206a4b5d64b0d3233f24a9d6951be1251e0938129006924be30395f083930c140e44239835e08e2461c1cd219922fe25192be83bf03ac0ef48b382ba3cb2455c6912a91224e2fd962884c318041304881810a25b241dc0d1107521f623f92268e77144439d487b892e4d3a434c0f926cd164e0b4859290cb036c9bb41f989d207e2419c6a91065215607993ac877b0ef4b5f48538d8e52b22a5c4b30a9521462fe9036909f1a0c4d5464d8c0e1932426c6832c65212e305949e90770eccb0648338d0e3d52416c5f10bee12e4a534817844a4aa4114480d8cfe1a0c63e47f580b2480a3f8c24504860c5415392368fdf127c23f855508da592442b47ed8506224a38bc063037a1c5a164c2c90bda4ef23f5c2cb048d1fa63f481d703c22db23f4ca7315a91e462d283788e971fa46428c63098218143a58c550a1e57443f586b91d9a1a7c3c847eb8e9631542e98c8d05be1a049f047d58a263f623a5cc8518e21f54280850319321d2c54e47d58faa1fa63f48c988fab1f5464d8c71190a14ac63184c10ab21fbc8c595fb2422324a3a5cc710faa326c3488c850a560d6cad2874f0e951f566388c8518c61f542938c7a8fab1fa464c87eb190a13043f685590fea1bd43f987d50fe218143f48c990d3631c4102860f292a1b9461883ad23d2310c32b945e8fdb1fa464c869b18e2321427f850327ca2a723f5c25f15391fa66318c8509823214638850112d231ea3dec61926651ed634b898e8f2f19fc3fc47938a563a223c8c7911936532c642479198623acc64d45c18d3a170451b8ea3059a52723a8c45f07d611723a7c5d110d11d2e2e98c930e56323239dc12908261392102c6050409083611e820c8e6f19ac190472b8c32219c75c471585ba1c363488393252639e48fe46f3869a53d41c246f1831a57f2376d4150d591b8630c83c48d7f1574508466f8c0e1c6a31dc5d10d7d18a62e689c28bf3181caed45e98bf6) (ReplayFast.packedGroup 6 0xee406b4ed9853a3b641504f87839a035a7c1c8e7097652527bdc301074e53dca9545b58c1a16d27b7c3a707ad3d6e93893ed25253d5e302878e9eab0f9419b4f478b8e0d4a11ec23d2d593d0e31b863501ad3cee361918e9e631b0c3628e0c9a731b1469c434f82120d3a796ce6b0cf93c3e309820487170e6cb598529031a0e2a786c529240120760c6881c9e13180ca67481d908e496c40e4f058c5a18bc06b49ed8c5a27b4258939e9e030c040e383849dfb53d41a94ef38d02519a778d17929253bbe23584cb031a541429045df8cfe177a776c3b106aa0f5a775c9290dc939863fd880f11d5397e260933286e30dc4730847f0912397a774d2eb05393b961d695ad2c121b92771d4af03360c248f543a181e2029a00cc01907413a2600c8e888e67006439947f580321fd24a3c019128d387600c8e1c905b006441649ab803226aa770c01924793b4600c90be84f7006413d40238032008a762c0192d1d3abe00c93c6920f0064483422b803208aa755c0192d8d3a0600c96b8875700641d54e6b80325a0272ec0192b85105600c84148f6300643d84e29803250226afc0192361035e00c80d6806b006401a4d5b803246125d0c811100d2e0e16f8ede923b083ca8942c784361574179954329cd09f613e891d058e1b9252bc56d233903fe85980ff1005294613995690059291e04b8e289447526416f963c93af208449749a38cfa25a600c92f6927718ac18f406d84b601b248fc62b12751c2e36391a0850b0dfc0ce426380860a140f880990e16098a48bc4f71d4521de8ef814c86e30dc472e40cf882202b205ec5fb297901be2ff887680d35294af382048033006406780bd00de01a428889a309c6514a467c50112d122ce8408ed1049a4322451d06b0aaa419a446cf6f1cd609347b148439146059c0ae812f049639da40fc24d1f591fc631e86e28f2b1a243ca47d58c221d2a3dbc7fd0ee22944a4c47958bf61844376478f8d8e1c6a0c0c1811fd91e060da81e68e93418c2cb906c8e5f17ec30886488e4f094474f470f83023faa1c0c67d070222322e4c2fb05ea30aa2dbd60507a116b682886b720b5130e315858a8937174c28786b8890f1a7c3ea4409ac42207c32543a3890e19221d0c10d09ba1fd20f9c56b03f616220dfca5514ad050e0a1891e82f706940d1800482ef2e345c18533174105160c68986828706a40d18f00828357347408c7681ff1db413040b9809e07ec0a080b9054e48b4a1e40b9828207ec02780b9245a5a4a07ecf31229e12148a240b9828207ec02780b9245a511a05cc141009e07ec91685ad028210fc0a28177037e114407e817502aa03fc0fd94612912090cb3d831501a202e40a1849902f613dc075800e82f703ac24c81bf03be05ec817414382aa44948749115094e06fc27b80e9001f3c14007814282f7191c0bd41df810649020e0c4b32d3105de0a0845101fa16b40ba81fb009e05dc0ef81c10b6e59ec89241df8282013c0fd922d291107060bb81c1028210fc07e85ad02ea03fc0a2804f03f616dca2382432d2659ec06881df22520c540ba815503e602e608580b907061e020f9c0ed025a21e40f983a1092e446a1d0c063246e492c0818729116640ba0f9c0850106407a0efcee3220907060a0804f03f648b4a2241778282013c0fd922d03f65224b49824301aa034430781770d461c3a0bbc0ff01fa16b40ba8145028210fc0fd824301aa0344a30845102ed05ee762902082ef1534891864721f6077c881414181fa16b40ba8145025a3b840fd88cf29125a4c1d1413f8aaa288a09dc613122d03fe07e8ee1009e07ec2298177245603042e4943c81fb05140968ee103f6013c3ca948904865a4c060922b01fa114c0bd83a281fb07ec3ca94892d2659ec4eb8795009e07ec11480ff0ba603f4b3d944700be01c409d40ff81fa07ec3ca967b288e52240278243018248ac114805f041e08bc03880fe827716fc419820f045e070207fc6bb0e9103f607e81fb0f2a59eca239489009e090c060922b0452017c2bc8155054e035418a969328c2051477083a108a210fc09f915721fe3e0c89b90df228e03b407f81bd1d5e04ec24d87270f4a10241ef847c827f13b409f81f3225e43d486e9149037a03b404284971e0904fe09f8141037a3dea0f9c3e10e4e1cbc3d287b7081207cc7c443a183f63b843c740fd83f61e54b3d94472912013c12180c1245608a402f815501aa0344063969328c205140968ee1041e01c403483a10d760e8c42193c7041603f426191052282438c8ad81bd010a03a43f884a30a9a45d2261c22f0e910e860fd87952912013c12180c1245608a42bc8155062a51840a28ee108a210fc1d0967b2d26511c8b6910522823e34871915b092e03b40de80ff010a1fc21d0d693288e0e8452384a5037a130c7c3910121c203fc04282e10fe1130e25294470c8e434c7bb90f3010a03fc02483e10fe204ec26187270f4a101a523d1390c8e43ba1d0c3a122a525ce1f0833689d713b427590fa8f2b07ec027922d119d0e8632390f88303060427b84eb2261060689984ed2279051677081fb0b5a06041d085c903f6013c03494890486051411480c7278e210a1d0c1810b5a3b840fd83a129125a4c3ca817507451e560c085ad074252240fd96931dc20e8c0bd878f908619dc27247498b7e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x410474e824b1d5944ee5bb81d715bd44be16f912ea27336846f1846b1c151206467848122f9444630391109cc3398485951258c6618c406b43e787ce0cda48fc6a10c56247c3729125265144de3028d94a25b15b4350862b225a16c48d385ca938f293c4e386bea2670eccb6142e78c2211ac26082e6a26311ac5d0512f85b62faa896c62b2257176c510512784b644662309348a09b1a8431585b1123e1b9425983b50a8d062e0c5904c9a3b446468e4ea79d4e0812412c67f1049449625985b08a83063426585409743229c5d09620a243253caa29620a237130446751198a0e140455d5117a22e335434a8cf4a22f1a5c34c8dcca12f091484b81f2a22b37dc5d381dd1af1444616d86eca21f149c385510d8c0e18145fb45059b7e1414583482990765082327c6072bfd15662ac88290c9d442e36386c915790e261398388a20b17eca5f50ff8bf618447f250fdac6e1c6a7afcf5f1c1d214e2358852a1f7398c1f6934891df24044778004a1ef0e5c37150f590d61b9a878c19d038a071c37350efa6ba4bb406190dc9eff196c9f04e699efe39a23f8c5470fe12ca60f08b28a1cf1a2c3448dc29a0b197486f4b2983aa2ca2680c6090d9932966808ca51a094386b1d8d608793439c1e481e1173d39a66d1860d182928fe3408a3e87130e2477c82aa87932b5c8738b6e86e30e0c77c83c886d739a41b8815906d535ce8708a74995b181c3018a80993f327c1cd839519fd327e64f8393195934de1fb91c32c29340669b8d73071e33aa66bc0c101861902140ccd705020e6cb398d0092a71b0c95e40fb81f6254a876c6c30d8e3382875d5ed1c01109e1f984270b5d2d665ac829ca1d33d4c67950e783ae07546b850e38c0a180c6d050e19612077456b49898c0a262286fc681237943762158456a1b71b1c3648d2ea1ab1b1c3648d28a1a716fc89550cda5363792863c27700153f0e3088fc2a1871b2469e50bf8c0e18143018bf281f703ec6f585271b9d254e07d8dfc84935a5412489530a4e374a85ec4b30dc53a3604b8e8c94cb299484ec39b14ed406e84e8e649efb4074126901a9e9f08dc5384f4d93ba16ba734cf4d1e9e3df2733ce67049639a2165c2cb113942c625c86e282374c1c08d509d8286093447d509b843216d284bc5db0782017a742c1a51d09002e00585f2a0b717cc2fa808f12d1412e11b88fa9d234a14a0383d88e4f1c9c8258e91049e416a393d0970e4e411284ad26928b906160c283d6922f3f748938f2b222e448448b9110a1270a54a965091807600e400250799b8e378c2998e0e8c7b0b0c31e44ef89de081265cc6890d1635624d7c9af161532be3028cc696a75aa40d19272968f1824a6747e9968e1fa465c8b5303ba339a5a3c7e9168e32bc83c8cc10a0232f283cc6c50bfe41e2657ccb30a0232ba5a3c7e90d8a52f42ff8b47195a077466050798cfe1c6c41c86ad0d1656c40ee8b48a0db13048c1506b8736535218dc6ad106e20e43fe831aa0cf023404494628fd31fa4811874b14b6083c34686ad106e1dc4739811d20ce41a62889046a0cf408c8338d9f0d1a1ab441c867f0f1e2e4c7a981dd2b11419e811868d1a9e1814ada8886a0c7083c52d504da77658ac9d882b52b8941262ff8bd6a08f1044b4b84e49fe71b147f950358bf61fe23f4d035208e1fa45788501160d411e3f485070a0a36fc81ad023206a1b14554868b206f17ec44350358fd2408c2838505199d40be30085ff14f9408e36285fb1ea51fa680387e8a043096c4aa501f843654c2805c67f0e352f9e0eb8be6a0132c142608ae097c70b6c5f150078d8a02f2801c23718a53ffe36294bc9ff7086c10c8bb89f433e846444ff38c021fe27f8c5ff16492f76b558bdc9fbf3f7ca8893b91ad9060e06d81829fdf1a0c7244f0187723c024b5c68b12d51cae347872a8fdb036c3f641738cb605ca504c5fb1411125e075849683d303ac0f44fed8bf6533a142c1c505093fae30190949fd3174c039496d867a25b27f3c68328bd277e1bf89de8de31b243784fe58d8a4f02134c2690be502d61ab80b486371a0418d42c58d2e0b1218ec06706390b9e2fd82e6877b03441de4183808a060a7f1c603233117062e685c08a8317fc2a041738d9605ca059c68d01651c7e0b2871e9fc303a4886400d836a003224bc49726a107a60da81e8904f1b24413448d8c1a12327efcb6b14de07845cc4fdb9a8a52f27ecc3ad1dd53f56b2391908c6f1a8431b4fd3a60a0f5a7e0c4cb0a661bc20c2c1851f8249a231bc6370b853f1e235822286870eb41a14fc58d161a346684fc38c2638227e0c187021206127c6d50b1f1932a6346868919d9250ea928df4927b32a449e48fb928623ea7dfc68d2a813ef63448fbc81f703ec29494e4968f2d1c2ff8b529a3b34742828abe99f71b0c3628cfa9f7b1a2c3468cd29f273e4c14e4ee3838e3b8a7dbc68b0d1231ba731c05f269218c423b434b8d460d2c73188e690ef034443b4fb583960d4a166c6a31dd61b9416683528df31be44554fb38602188a7d8c4110b1d3eb606080d5098d3e96a1b83dc9f4330f41c98c4e9e6b3cd40d29034816f511c05b4f9981861d427cac0c101493e4e99182a09f230e4ca864f8fa88e50f414e4d398d9234e27c6ce7f1ba9057e0af85f4826f0c041d3952b27d653d409b4f89876e) (ReplayFast.packedGroup 6 0xdc50e949513be049a15fc6c91cbd049e41990bf0c1e19fc09382bf0cb6107441588270dea06fc10b820517e50afe41986a90c1e42fc09382bf0baa18ac69c8886857f20cc85f891b057d049e5e18c3f05b6049a4efc8e7292a1a8c9f589df2a552876419867f143a196c3468cc3169e2f4445a82db0b69287650e90bf110e45843638c04943b42fc5e18c5f190230b416d916a857f20cc15f499789963ac220ecbdb05b6209215fcbdb042e38ec4434037943a107401b8833178e26fc15f8996978f368c7988df9057e2f1a50eca1d029200da50ec41d143a20cc6fc8b6d0a5e34f43648bc7a96a37225a3c50129491076419841d1e1249ec41b87df299e44dc3028b771a26363c49b8d848a5f09cc5b3801d0042141433c951527b1107650e8f09083914160168edb08ed107634386c3110e20cc89b8d9f2a16447c6219064806f00dc4198c9118ce287464486090a0a311c20e94b70a5e54ac0c48c75276a31fa297c60922a5141636494b518e91076520946929760b448b24365a9b6221a06fc5050a02141c5784037943a2f1c93d8835231620f437a883710221ff4343827f006e1d2c85985fd01be244462e821318e2590c1b29601083a14ba06fc7fd0e96037c2fe855f17f100de5a3927b107a1bd441b868718e2180c61b946904e60b4401b4c43871a307630789d88a5f14bc170943e97f3204430983a2806f00dc376861918c12f1e41982038406317a50ec833178e28747348e2f17c305cc6828886973b19845ce8820978f20cc50e8c151922085c7348df9109e14046e44b9d8ee2566250ec83314392dfe16d8c4296f7242c7924b2d85b60a4a50ed0bf299d250672d897690672ec401246eb8c0a2fe2278d1c91d110ebe1808f4707090d4e303860517c1009606783af0bd200941a984f08bd31b1c362950f2b1113c6443868b0d1232e45c381dd1b790ebe01286b106a6033c33f88391dba1e3c6ec8d6703ba2e4a1a9c0cf004a18142fd8d971a9e07745bd42798c0a53020e0c6051b0d04a62fd86051b11049e3648824816717c40e086ea804b2ec40938411016600941d383af019e04a41e982790b1a163c27886770cf219c49598bc684f304a416880cf016600941d383b10bd104a60678411016600941d383b104f204a2093c0b306aa049a094c833183a53c2093c511082241a42c68129024e19e4338856b0ad2081c75791c31a6e05a405d945284f32e7414e42078cee081a012c0cf0166104484c858f07b2009459683d905a2104413c84ff2132033c05983530bd2163417286770ad613949ae96b48bd32fd460e8821106e1ab493d8b7e86a70c04a95902f06a509e62089099019e02cc13c828b91ce3e0c8a4854684f3104484c80b307b209e4012858e84f3033c657841121320f6416880b304f21634172858f09e219dc33c86710ad63bf4b5a935d09ca20cc145894110662d145ee85e914fa1814b5e8b7a84f332bc1ec80cf01664aec50e83012a5609e4017819a983b351433f8c1c86a753d41a986710b1932be208909901660d542c783d5004b00942c64c1d97ea1fe25eec5fb0c0a2b8a5e3d38d003a2d625cec58d0ad65a725bfc68916fe559250ecfdb183a1a1c9048a1c96ff310c6fe402589e20092596c6a3292a0b0c4944a1d965a2872542c6a31dd50836181820c943b2f1c50e8bdd2d7a2a12596cbc72d162f721a4d66925560d22559c67f1d692aae1d883d694fb17ec53e42fb85f60de24aacf0700da255253ec6051a2928767f88b2c92ff573c443473b8bf632ba173c5fb0c0a2dea059c411213202b4059897f19ce141c50e858d0cee156c2b4856b0e762aac5588aa705ce2aca50ec411015a25fc84c8cdd17ea3ef4443497f8d1a104405984ff0d5a20dc3b8897f0d1a1044056874b2ba240da4bfc58d0cee2872059c411213202b43548a7d0b1a163c33b86710ad215ac12e873b16fe0b443588837107a1dc437a80b312fe2e748038cc722aa310a5ced179198125fe61787950e9502ce358883d0dea20dc3b88c0f173a25fc2fd912118862b840598b7892ff3b7c4bf4b9d9d5a02cc5cd91211739303e803874a97a74484641473b8e76453c3994a7d882202b453e8bf50cfe1ac441b8c0f22ba2f4c7f78bcc981f2ed47f9874a94fb2ec4208858d0cee19c412e856b0ad2163c05686a916fe0b44a2887330d1a1aac41e86f5106e2fd46078fff22ba29f2399c5110e6529f632884c1164a02cc53e4b7fa2be1c9c5bf84e502ea0d8a8afc51108a60d8c5224fff97ea3ffc3a54c0f8cfe457c8ae8c0f1fde2fc28afcc5d1c921d2a673c67f1982457c673916d0d5945e67f78ce6a2eb093c821516d8bfe3b728b5c68d22cb1ab441e86f51885458635688370ee256643338886a2bf1a243468ce4a2bb085c427515b8c0a181c5dd51598c0a31728abcc69031a2cda8aac5fb0c0a25fa8a9d4bb110d3b7676e883692ff1d2c5bd8cc712fe2b8a4a0d56b29821b1c3338b9718fe37744a08b0084d309cc134515196ce015c1164f418cb63d02889c4610c1e4f5a77ecefd070940bea2395f2950b40bc542427984f20f4c1c150498bf6444a5eecbdd2d5641228a7c08d16b1452635180d1077e3baa8a3c62b00bd451665b9124a2834c0497882a0a27f3eb49c2513d95fe11ac5724f1d891211fc78e4ead960e2c148908aac9d3b)) (q (ReplayFast.packedGroup 6 0x43f27bdc3ad083930e661c8eb89ebb4f6433c802c9eb70b7c7ad4f53a692084ca104f03841e209a780c68323813bde2ae859e838712248d581c29d3b083c4194857892a11fc42b44a38e4a489427b84a31e064e9a747cf8d219939d627591029cdf0b6c16f8a7a89d713ac7e884e91f95207e40f8e6f1cea092c74e84ed1ced39d674784ed1ce939be8208251049e3e6a5b8ce6f02c6059c5b84e7b82ba3f2c7e68ef70f5a3f2264dd0812206092c864481f9e0213b47cf881f1cf5060664d818089f313e4575484390861c9a5f1c2df17c53d3e06a92c49e8f3d3c5314ec3a0de3b0c12690b49e8b176ca48829e9e8325dc23b4f2589ca19cc35c4f11ad3216ba784cd5b09c93c1e16091f49e033a7482a4edd8fd60fa48fa434f826204ac735834e895f12bc3204305860a47ba1a4c6a307620d244734ec5a8960c4a51aca35150d092631c85450492434a213d0a3094642aa106c26f04190ac62e7852d084e3c2c9eb41f583ea0ac42d24eb58a1e48120bdc17b1e223d72758d6932cf647d2757d4472d260e0a756c5d3138515ae2b5821f0b193a9e33b8c0d1ab539a60988a0c9bf3394c4a946458d8652d4ac785010c8a47725f9d1b917e5368e2938eb09b2b1b1c29385dc882b4ebc20a4d6d8ace002a6a7c5631fc9352e3458c6c9a8b4ccc32486630cb657ba69bc6070c3234da69cc6071a6f513cb01482d896220b268ac6c30d8e379205bc1fb016d341630c8e0c97a31a945e84cef89961c2a673c6a51ef52f4e3058bd2977f086c10c8bbe94f3086410d8a7892fb06344be40b586020e9c05a952a88eb3e0c2a388e687fb11d420583fc998f1a043018c3099731b0c7a24caf8602232a621c30117c256cc1dd8eea8f7b1b0c3de4c39a4aa3faa618c6c30c321be247ec6a311f92fe6257845697e751045ac4be186020eec46543f589ca0fd422b4bdb8aae41fa5e9c6c3043a10a6340842897a354ec084938c978f183c3274bc38c1e4e7a5ddc6130e9528be5179024976f544c3a548fd8776526a2e5c3a72935170e2e5843b0b8510a638d88fd21bd109e2148426897312dc25c86e8976b4b348d44b4780665382595c225006d29a6534892c937f44d42cb90b686e309cc1b849ab8c1e0c7a4cbc579132d18be139831f0c5e0dc24cbc1490316083c3768be09173118445c418b906610040c58b771b2a00dc201c1dd1a951006302818b106626fc34588872c4620cc0c580370c0a26ac4cb89bf0d161ab441e86f5110e1b243638401080628760ee8dd488072e645b0840320da2caa4d5c18b106626ac50e86c7153b37540ee8b8e943b20cc0c58fc52ca926fe419818b135636ec0ee8b84935700dc419818b0c0a265e6ab8d6d296a1b1c6b1491b970a10845b04915906e1dc43c28b528f3b533c874465f8d86430a201c30106350d96299899683170d944df80370316312459a81dd18b9100633f879b0f3a3d043fc43659066367c200883306c910060c58603137e30dc62e86c9296a31621b2c52f217d0c6e465920728d1062e30489bf0c120c6c200840317c20d941b4867f12361d2c3628887108e212432f868b101e1f1459b8c69122a31ac2358ec1091a062a48dc0370c122f841b2852f1356287454e86c712352a760ee8c76943b312c626911b189d26ae33f8b3316762c8416e891189823dfca09436592220d943a594b90c1219fc443865f0d1630e463491571d810d96488836492b715b476249118c1226fa1b2c3650c1219fc48886c9110e1b34330868b0f1a3edc4dc825b22ae0de2488cc7b110e1a2c61c43658c12244436494cf06c92446a678c468d7f186435f431b8cfe0c6c32e865b28cd23ae361871a8ddb180c376482585b6426a3c9cc310cb6199c8b946ed8c0a317a106c5710419126e7f4849a8bbb1814ad443a38d9220721a5c6c7270d0c663488792858f180c18c42bf87620d2a0efc683058d06de0db81de8427035454e4127860626aa057c0af075d00de2ee8603137e00dc10994950bba049c25f8603057e52e4a4a860f0762256c41242bf8c06183c33f862b07461a246418c41057e31822eec037042652543078127106612fc2ee86ed0cb652f47768fd48ddb1ab4443883d0d921bd469982051a25177689b86051dda44ea25fcf8311ce0ec474a8f011d560f62109c037024e17740a48213006e049c2ee95cf0747180c63d8886842720cc01b8127075a10746cf85dd137e20cc01b8127075a10746cf85dd0e96084c6158c252b9e2872109c55f075a0da413f868d129e4484a0d9199106e20f410988110dea0e8c4888c5d18c21a841a186e50c1e18d4376864911d60b8425f943f035b06b42a343a3929e20fc3fb883d0dea20dc40891210abe0eb41d1860f0dca1ba4350852517a62d1c63745dd9066177486a8bb51f8a221a5dac8330bba44dc59e860516ee363c0c693b51b0917761d6841d1b3e0eb433f85dd0d8a221c7a987f90d0a338c66188211d4d177667796231ea51076139894b2941049e01b8833024e1774a4a860f217e2ed44df90bf17c206fc85f8be10cfe107410c865b1cbe2eea5dac03713be177248dc2190b722ef22eec127006e20cc85f89bf12362f8410c85dc9237246c1d68bb517822eec3468a1d8982504c4adc2d107b1246e10c8be08bbb19fc5da8bb70bba253a20ec88717c21b2410c895a824f) (q (ReplayFast.packedGroup 6 0x13dc2c88faf19ae5a6423b867d00621a8c0a94003a156000c09c83ee82e3069480a41398032429c24c80bf02721f2c3e486ff0f761c1c0b8908f01e203d47908e9b09064cf460b886482e3006485382ad0552427c8448171214210c4b3a84331d3505c62368517050a405209cc019214e0364262847f02e24282001c019214e42ac09c8f2101de03c474d908f00060a2485690a50862215c85040039d36018400c90a7093203643e3800316ca05542a782af8b8e4052001c0610f961f1c37f800d000601da144c019214e191c85792a7215905c621890ac82db05542e341398102006485390ab093204e400680611d3610fc85641398032429c06c86fb0f8e131424490a1085e42a42198e9b00721f6a07cc647211d00a60b88fae8033036407980f71e423a6c01c82af00ee00640da81af036242ac09c901480331c043a386fd0e0e1bec39882af01ee3a6c0798f2101f2423c06c80c100323dc40d48289274207943f6903b04fe0f3c844942103fa427c1b493f50326405200cc6fd0e0e006485780f71d3603cc790803901f2423c06c80bf00520aac04c92ef0fda09fc0b642ab834a0aac80a416da0760b248444029a14a00a40b690a2805300a485486fb244a006485780f71d3601840798f21010203e4847849d03a621d47f084e90b22427c9a290aa82db429437e870701ee3a6c0798f2101f2423cb3a84311afa4282014c2af003242bc07b8e9b01e63c8407c908f097a036427f88c300523dc421a816c80531c043a386fd0e0e1bec0308e3d1c7e06a414493a112ca079c0f287ed207609fc169908905924ad401490a4918706d40d990ab1186427a0b6d0a30e021d1c1578019215e03dc74d806101e63c8407c908f01b202fc0b6849d084e429446180cb213e40541e7938282db1bec0408fe1213e230c85584a31f5e05b492e42af81ee3a6c05f82ae9b4b05542a78161255a3dc26bec2db2735006600c8d3fa15233d622690ac992b3a6c5d5c865055f05542a7818382c22eaa00cc0f9211e0abc07b8e9b00c203cc79080390102036443186fb003242ac25381b50f71006606c80f901ee03cc790801921423a6c01c8863148a1bf438386ff02ce018484780c1192a40540d281af03061fb404c871f13264294844827f1ee212949de8059214617bc5399470992b1bec07c908f055e03dc74d806101e63c8404080d9192a1ee40d8813982723eba64ac4a50942428c1f7d1a72149006607c908f055e03dc74d806101e63c8401c808101b210b485184a5088242a443186fb1fc21ee484f81af036240547d78a4501ee00640c385c68033044407b80bf01764d344b683451da20fbc1008018982f05542a78baba4ba3dc2596ce9b0a9e05849898f7083e707ccaf24a518d024fa24ecc2db04323bc2450c8a1292503fe16d821901fd252e2b190fe8b8b5a9c7c94147828e35f45d581dd1bf5152ea3f854b0be9051e64a86830b8a36943028dfb0982051c1ec82d127c112d613989d914a2252ca6384b519ae46a47c945c5828e2cb469f8c170d861b1470a841d1c210ea646582730cf2002a0a3cb2d1a7e305c1c683a9075a38546e68e071bd238442e285fb028e33d434986c3192a1a0c8c74de984e635b26e6cb2d1a7e0eb470a83a9192a305c6e682730436002c2ad86030d86437a6e6cb2d1a7e0eb470a814719ea1a4c1c68c951c2224ac42c87fd29d52cb68888b2d17561b2442487e51bf637a449b8dcca233083c06751118c0a3692426c4cb1099305e5d58c17028e33d46d28097192a2c5e3038b16904b1b0c3408824965b1a0c64a4b17ab06085c3ba876b1659172e341871a828f172c69f8c9505ea36945d586c90c0a44441aa8147162d44466d286050b9634fc64a8aab104e083c8888411015a0922888cc950b9634fc3648b1d1c0d43f612d91190a4143a634186c51fca19ac8dd45cb8b960d5458b8dfb03ae2eaa2e5c5cb0d46072412445cba7d60e9ca2385caa1a71b0cab0463b86b618ea40fc6910c265632393c5fb2ca51c3e40f87268303060438750cd98ca085c5fb450d89d21432864c52b0c89217e295885f1155430e57384c1161514360fc87b30fb21432382c3e3090a0cc4382809a9f0f12b47c350b7989e0b745e04da38996368a44bc01f112d42d6042935e8c4b18942374f2f834a3cba7ffc6ad107219fc443866f0dd53ae66d28eb91b59172e7ff85caa0df41bc464821b179107261d3952b1482426c180969f13be066c8c4801d0062256c0e48671216e4b3485a50b7874e0f6285ac4770b5d426e95d83d8a0df232460950418cfe4102836c4610c1e4f5c3a550698c0e580a820c6cd2a9a221a1a5c4cb0a660d2a81bc3571edd09a62b3826901593ffe1aa8ffe940f0b6c11b8a072b05409630289529fff0c0481783ae9ff717ec7f24f5b84363d6a4ebc47113ad3fce74e9270973b181c8888b9d2c053f6e16d8fda80bb1a0c02e4ff1843617e47f5c76923da1ffcacc866b29313fa616f952e9fb7085c130c26125ea5a2a5f4c2df05b62fa25a9c7770f1a2d4a7e8c27326b53f36110821f00691c36295870c8a3314645ea4a6594ca298a7e5c067010e12749254fc9837e0784628cffb18a2085c5f44f9f85460a9415e94769f3705440a780bf26d93e366f4823719bd3a3e7478f8d1b912ace3618ab29f0714049d94f7f8c06) (ReplayFast.packedGroup 6 0x6a42aa80f082db01f47b881a30202000ca05816c802b000477084a900fa3dc439a8193002a423c3d882c10a8500560d780011dc206e485780150387469c8514015835e020c03384a5002906e600182c3059e423c0b8909e833301f47b881991d36038c38f419980fa3ebc7b8810100061114850940b0e3a1c9449981978872428a0b8c0e925b905b62a490a0800f13dc003802989d213dc01490a882d328f495b885682c3111474d40f181b6000c43280f10e0242ac3a38780825706c41fc84ed02561d0209fc86501b64dea095d2250e4a107c009813c81e303ac00188650dfa1c1ca07817081b30f947e5887508de0a9c30e85d7215e51fc494407d81e242a403e90a7215a036485081612146115c09f84ed025605a47d74161800610fc74d8a3d0e061f3c2ab885707dd04fe07880d9214242b4854807d214e000c0b090a3087e3a6c51e813f0e01058606c90a101e242a403e90a7000621ec3d9813f8fb2155c28440d9a15a03c4854807d214e0004205844b08623a6c85180d90006219438187cf027e13a4855849709060e5c852413f8006219438087d9007214248528551072e42aa022c87b008a1224517412b89d213b485592ad1f5d03c627090a100fa429c001809d21460f84078812b1d3600fc8068a3c8257144400092b881e313848508001091203669ae8f20817700fc04fca3d08fe0f8c806407d80fa428404d90a507c6000c00084df21524d747908045090a10143d187ab244a1c0c4328e9b0872164c8518e1b1f5d026e000809a80fb000403e809b8952131a03ec001085a428c27090a9214a01f485584ad098d01f61f28003068d010e3eb850a8073292c43240078b8e3eba001c1550002000c74d80071f5e055c95c8f70801b122423c400782aa171c0018e9b02aa00040038f7102c600348544019800200369b68449214240547b881a3255642ac227843d214e109c075855503324c04790400780063a6c000807c80070554038816102ce153c7b890a90212001c8558003001a053c0a685c717a2034c80a83eb0a5a428485284350a2e1fbc853400d80e2059c8548007215605847b8854f0212038c0aa90a3001a405427090a1007e0f84095813100a63c840d2870508f21224852833b214d0036038816d0a9d000e03881672152001c85581611ee2153c07181550cf619d433c800d1e4200e40218315067a0c04181909f09c2428404d90a3084e21dc1578039215606d407181a50e0a429484f80392156018400c809f21120acc001409f810209dc113827f215e026415d924e813704240a685c7018a40540d28705214a0fcc29687f50b8640ec11382632111010e03881611ee24bec2a74019827e427c01c808100c200049a787af248a1c1c9258099055a09fc175908e801b01c40b08f710a9e055402991cc80070dbc041853106de020c0cb81b924620d82000c0bb017e000c33a80011e4203bc74d800d02aa05845968f7100a60d3a006c0011e4203bc74d80f1211e47248558019214e03640219089001a0a645224043836a155424c88810e8e0b7c0f5400d80023c840778e9b00c203c484791c9215606d400c90a70aaa126400186790cea19ec06c80c1041209dc1c0837d202a427c04183cf10fd00068e490ab036a006485385550932036404081c3098a1f243e387cd0e0e1d1c0e981e903ce026c0aa8001008600e4006903b1d364bc484782d3013d074e0e98f71017e0aaa0e1c019214e12240e190a083a7006485391c92156155424c80d9008206a40cc90a103864a2404d41c38032429c061848313ba42920ccc48925124cfa0c1c55702ce4b3c4314171910a4292003cda51d35000e8e480070005027621d90ac800f42ac00c8555214d000e85580032146001c790808100ce0064853849901b206d404e800d24961f1c0c184c51d3612248508139889642b204ec1390032429c24c81c31d3603d484782ad0552427c84482890f961f2492287bb0e0e027485283e50906074c19884f7202a3ee47d7409d8032429c06c80c10bda066404e903b03fa4ef4113827f06fe05c404f4199891206641f690a08513006485380d9098a120c85682c92149070e00c90a70932036406181830f9613142418489080e42920c1c071017e11b209fc4e1214104e60338019214e126406c90af0272423c07a8e9b038642941f28483098a04fc3e587c903061eec31241c3a15e04e484780f500ce070c144446d8dfe2eaa0e1c019214e126406c80c30c3a070c203c9dd2141060e05f92450dfe22fc4328faf02aa060a144c0810032429c05f800d0df6325209cc0190c8e429a003c003214642ac00c90a701e2423c00381390c8e42ba09cd0a507ca03c484780ef1d36019c00c90a72156183c144813921410a2601f885708fe1f2c3e4813f04a21e9c3dd82a9080e398443e4139a14a0f940da80f1211e019c00c90a70932036409c90891b5e491420f90ad09d20a2209cc05701e203bc0608a4505324ef4a3885852d05001e0da80f1211e019c00c90a70932036400386fb0dfe48946d781390c8e42241ef8199215d001e0da80f1211e019c00c90a70932036432390ad215e0b248448daf000e491409c42c9833252042d48976800f03bc74d800707c2218c8508289888e42a209cc019214e03c48478647215e12644ae80ef1d36030c05f841f1062)))) (q (q (ReplayFast.packedGroup 6 0x16220b6cf2f204d05a61808efc82c31a2c73e413f8d1e1a546e941398ad21632095c0c70192190a092ce2f182a085c648404394f2010a08ad46d037e077462841019b06380c0ee8bb281f34c1487a40f19e0a0c7a075c4c11995036631591330d420362072c5330996565c889851a81c308dc00040db8aca161c21785c081b315948a38a572842262a06bcf6d1eea093473840cd91123afa065c6c3163902ae30182df163a58f4331949881470e4c1e2409d8c0e1a0c10b8d3900da465204cc603043601d2044c61105be102203ec3952b3501d652788030eee0c34333842480cf49740a6811509c9012610c8bbc80872a0410b8a98802b0054014c225031500561748225225e41bc828836702aa38dc64c95090d9a20ac01480430eb21db43bb86f51826323c6fb825905260c4c5bf81dd0029010e1748225225e41bc828836702aa38dc64c95090d9a20ac8df842500521d643b686f51792321c12c8293230607749bf4041884a2eda014cc57163a35e200ac03b027d004e7858e5b2c2900268a68f39090a45a2003ccb12c42359a001c2e7166a209c5ad40018002000c853855501d6001c852849f00fa3dc400490a100920f8c23f93ca8013000c00980431e41000e00081b5000e429403e8f71000600248508049002a00a422784351d36428c07180770dfe3f2a014d0a9000e429404380092142000424f81b5002a012c74d83e3000610e41a390a2802b00540008029214613a469f4029886e42b200ac0ab01e23a6c03e8f71001242840248007214a000424f800300ee1bec38092250fb24d3c85184352152154c2844009801211048544009801200040da807d1ee2154c0b0803b10c6498497e400980fa3dc40d488551e41000600390a50012127424a90a3214e000421690a0800342ac00a8007214a002424a90a7094242bc854807d1ee200a474d803b10c61bf43d286fb0eb600041f18405090a11942318f210472022480a81c71d12008c844908f27f64c8c81d4029800e4294004849d2146125421c90a6801301048578029213e06cc00a90a92156001c852808700fa3dc400080091d3600ec071809b05663a240e3901503461c7a004c0f100fa3dc48558041215e0004014909f0132002403a82b31d12071c80a81a30202072c7d781b3002a42a400190a70aae0ce409590a10866428a004c007214a018c00480671f5e428c05190a70866428423f809c8147019c0cb4099a15612ec07580e9214e50dc8474075808242bc014909f0366001c852808700021c443dc87070e8201d498a8f2080eb06cc03e8f71000606a400993a102e2079413f908f079a21a2020c029213e06cc00a90a9000e4294043807d1ee20aec03a90a101323c8402080dd0026058404dc061246a218a04cc0750086428203ac029213e0aec0d980152152001c852808700fa3dc4001804b1d360264004809b00e9027600390a507c601f47b88049000610143d48723024a068ca7a90148137121477d4099800e42940438015215200a484f81b30576012c74d809901d603c48534099800e429404381b30576012c74d83e300fa3dc4024924b0f4e10142428075a5623c82025c06101c648d485c4029802a42a48558007214a01f47b88001039a00a42568e292112012c850804907c601d474d818700c2038c85c86fd0dfe1e9420284851e4202246af90af216a06bc0d890151f5e06840888f8926e501d60788028809700a40b080e300fa3dc401d90ab039a000401484ad1c52422400a90a910c61bf438388551e4206a404c87ed04fe423c160938a8053005485490ab000e429403e8f710006000485380130aae3c840448d5f215e00a474d803b02d2218c85086fb0c8e015c3ad908f01460a5c14d827f211240ec0f8872c8053004c79080152152429c8558007214a01f47b88029214604e4850847f01b611fc5154029800202246af90af039a12dc06b82c101f1005600a90aa802701f40098f70802b005422390ac802b33d48508007214a027485183e5093a000c85380eb08fe42b42298e9b147a422c37d86ff0b2248943d0846f0c22151485786db097606b406c4007800e3c8403e804b1ee1001e03e8f710006000404d90a701d6005406984b32156001c0da855503ce068c0529015003300740cd401580020332003c0752142005400187450dfe28f474d8007087a428a003c741000601d485087450dfe28f474d92452156005403e887b000e00a425180191f5d01d603e8f7100863c84025c09b002706a4009404380024eb200ac0151e42010c025816c808701d485580151e4242a42308e9b01c2032c07290a7211e469c14d90a309d2000c42a818b2142010c0fc4075896601d400a8f2102db000405240db8f4e1f2c24b40cb9d36039c070401581b642ac00a80cb2029005606d90ab00fa3dc40d48013215206640e580150e4205b200ac745002903c622890ac81b7118406d807d1ee242a400180dd036a06a42a9801303ce15243a290a1248a07e40cb40db9d36036c070d0a9214a01f47b88e9b0076000c04d90a700ee1bec38092250fb203844ee90a103f2070a070c551214a000c25890a309d21422009c0e11d36004c03e8f71214e0104001813f090642941f6839701e242aa070c1390027429c850800300fa3dc4006d33f0e121c84070940b00260032078c07d1ee2) (ReplayFast.packedGroup 6 0xb6464395d7106e20d4420878523161de43cf833d18561fa4a8094b10bae183c313833905124a4c8c08561036a03a40fa4339807a1fa465a8338867b164416c8171190e575c41a918b106e20446448c4f2cbe535414482b306021d2c2fd862285b305c46448c4f05b230ac932885b1012126c35f8c8085b30d840b88c890c321a3c627860305be13ec433864b1f420acc41083010e96204431142b3807a0e346578fa082e305c46438233aa6a20e462e867f1eae31da0b8c361189e05c428a91af06b230ac16f8233007a0b7c30186810b2258f4a0f820f0d3614bcae883bd234a0e3477542338566313a0b8cc4f016a075459d40db8d36310a01ec2331856036c641803d0692159c64086710cee0b6412e8171189d08ce06d8c83007a0d242b38c810aea19e45e08607067a321c16d82332926322475883572c7a313a1abc3b12a8d0d261a480db1906322419e8c87178208cc1b043498692313c85b8bc10c0e036c641833d190e58f4a4983608693036c01e8171288e0d241f485f2869305c411780db19062f0416d833d190e3ab464081bf114105c619e8c8702e2036c64183571856270c75692050002114c21d81bf044a1454522874906922ed21abc17101b60384641417181b6320c19e8c87007a2f041ab835b185602d411b89d91902174c84b948518d64ebc099814f1f75036e19e8c8701b605c42e890b705d206fc112905e82e300f419e8c870b9a1a7449289ed0ada05c4a429683275e3b4cb4c89a281b70cf4643836506ae036a1b2c33d0e9e321a06dc33d190e0d6c34e920f185602d4635813317820cf464382db0d6e036c0df82251f56417c95d815081b71adc06d403d867a321c01e8bc105b61d2c300864b10421ff44f783618936320207fc49b190d00f63a5833d190e2f0430786130c22322464186a10b161b94640838d01fe0a244f783ad100600f462742d997820b642bc8bc1037e3bc219ec33d19061a2433f8bc10d5a20e463b86c70cdd0d3e3568837107a1d9c37a8347a2f601b4497433dad420ce635483151901036631586a1292e0362169c2d30d590cc6206888286074564181432da2b2177c1444315932e321a181d4cf19110b9e31596c523e90b3e62e82e7059d0bae4ac933308fe3bca173c611190648446438c5d123a1002169c68b18d50b3e2af860505be192c41088110bc20b262358c7685831d2c2fd8c890582195432e814112a50b066448c5d0e9631ac1b28c76857f484464142b3921a0a22157c603226d0a4e7f5860b043a0b7414986830ee606a418942adabea0eba155d4af15950aa61078268854f35bc9384299942258143da4289987a0a2469a849b1a66349c14bc6c716390a2661e86831a22062c6938605041e1b1c3c7954f110d09e6831883284c70d7c000424d846e0004a4887eb07a908e610d8de2844f578c674421982422e7a104c5d70d062bfc0c981f18996443a0f5c1eb0a1e14445848af309fe2bfc3638527016a1a0c2ee8ae483d7144427f81eb03e22c1c10489af290e144456e846b15ed082628881eb03e22c1c27f8aeb22ee20d48c5908315ed07c628881eb09fe07c45818209135e1b0ca8142098c062bac8bb883714d2083c05a84710bbe29fc2978abe83e313fc288850f03d62bac8bb88370ee220cc2b381d3041e02dc58281f116162ba4a7c41f18ace08e405a836714b609341138aac83d7143c28884ff03e208240f581c3031608642b380b70d6220dc3b8823906ce093411380b514b62a940ee8a62849b02d49388a5b061a2a8c17886a313a908e605a92710ace08e452d830d15460bc43518ee7057d08e611383ad06c60f5a113c1c906ce23f210cc6b1043220dc3b880b524e229345608a5b061a2abc3338be1195a52d210ccaef14d22bb20f5c20903d6144427f8b19125a20dc3fe821916261574a4c80b4843313fc0f585111066083c05a8ae70c0a213a104c1f103a613fc104868b0d5620f437a88370ada07ac28880b504322c4c30189cd1512089c56389e70c1e430ca2442278cfe517a10cc1f103a6082428884ff132e1a2c35588370fbe16c4230917d15f108260f5851109fe2bd43508adb0d6220f441f86f50fee01a20fcc6c7297907c628884ff03e2401c57841f189fe14440f88bdd296a1b1457141f18d161aac26088cf016a2bf47f7883683d7144427f868703d61aac41a918b03e207e4ad18ae283e307c420884ff0d0e1aac41a918b03d614449b585cf03f257ec57041f98a222b6a0f8c99703d6144456f41eb89fe09e20e9c41103a507a625b90b083cf02d48858428835b209c56040b583ce06b405a8a98835b06b424d8a9e83cf079c0d68a9e83cf079c24d8a9883cf2a849088a9b2ce21caa0f2c2df1409074e2e7936a839b173475440b5839a15e405a8a90839b2a3c54b81dd14c1070e107818a83735a9c97440b5953207340dc83ad1532182405a91f51516183c0e180432422271c54d41b99532074c0f28a8b152e484454d855d0d3613bc30786e5071a06e20f2c3571555074e54c81cd932e2a7a0e1c1c317c25614a4a80b50e96096c3078a9f1cc2083c20041c3875a2a2c4cb8a9f23ea183c9088a9b0aba13bc54b41b9951a31c43bd87b4835f08dc3248d451046195424541ad95262a4454b84c1119e2a520ccd30507b1065e196814e832744f458d4171ad46)) (q (ReplayFast.packedGroup 6 0x4629583ef0c0a1304348965307e6187c31086c300c2177490083190a060e74423925b10921f140ed8a490d9e186439e80f30096517c3e983930e360da404980970e86026c00880fd020a041c273826503423a1c21c902c84cb3fdc21c8e82820f13f41f386ee820b1b0c29586210c321a4433682fd09fa25cc18e822281fb133c17f810680970da40258097034a40cc0d08ffd00231c5c91b876300220414132837880971244799804b25623b3a079c36928761d74079854d096612dc19b81a509220ffc025897301fa4ac47644337866e0f940d090311eaa40aa1f2cff91eaa3fd219bc4ed246e483481540f3838e072c0798f9700c63c4c91b81ab0022041404b879081e7068c0d281b71e924d7477f40618d9e15141f7860509820fcc310861f0c3214ac72881d703b6074403084ab0952393472783e5010e0cda030c4c7286e03dc0798e471c3238ac03088650dfe264a1f9c52b0d2247821f7c3f907de14ac36183f307f60ff440d8859078e367431d913a87fb075c1fe8cc515c2145490243fd8ba218ec4e18aa687f70fcc1f783690a561a441fd91fd0842327c6a685d10d76075c56443fb8d8621641e3840287f3126c1f7c3ef219236848718681059236421f7c3f307f2063449b83270fc2184c41c83ef028e074c6d443f98a5619146c843f3abf6216442d87df107224dc1f78d91198e57ec42c87df126e126c6c743ef8d2223ca1f6c5670be635b466b85c487d303fc28184c107c6195c302866525690f8e2818a3287c337ac2658dce87ab0bcc9608e7286930dfc1a4849b15810f3e34e920e869302d41a480cb158d0f1e340930e86930dfc1a481eb1d990d261bf83490ba62b021a4c37f0d021744561910b06923dfa1d4c67f12210e5e33f8f5710660e068f6952686ff2aec1bf8ac1016a2b14419820f0512108c41b87df0ee20c343338ab9157a1204a5a437f932e2b121b7c55d203e086c4de43658d8a40d2044c5fb01110d868f68839061a198435643578c0e01721a4c21b01690cf674e9040867317eca66432d87365772195c6c306471c6c3be81f521a50c56305882683e70f040f943038d163e0a177d4891e8909ee26983fc840f19c41034109821209ea173c1c92a71065e0898196847b15c411e413f8d1204fa16ccfbd222d0b4e7718c62859f01c47be40b38ce602ca164c6c71f810b0636186f8857f18145bf42b3865640ba14cc607278509ee84a927c826f072409b426780be096c8bd423386020c5a117c4c127c107d61798e5503cb092c8ed41958ace00b46bf827a82075974674406f8ac601ba07fc07d02061d2c07f8c83209a07d464481e518561a4c01e81030e9603fc641819510ba0c7c30781410da507d664481e518561a4c07f8c8302061d2c2b6819510ba1e24144839b0daa183c81085f283cb3224361807d01fe320c0fa81950c5232043408603105503fe0ca81030e9601f401e80ff19021a0430181e51482528c14441e580fa00f4081874b032a1dfc61581e51ef60a24117838d0f6908be07f8c81007a01f4081874b062a30ac0f28f7b05121a5c0ca85c9046e1dfc1eb835b064a02d40998c6a83cb03fc2c8819510ba00f4081874b00fa322430c906b284a0a241c6827311960ea418382e31db103fe11980fe832b065464381e518561a3411782890d92595462e422f832a321c0fa8c8300fa07944cb8c8118561a3440581030e9600f465a860f046e54d450888350cd61de4190838d096907d6081874b190e07944cb8c810ace30ac01e894f106e1e140fa831f005a099c44141f580fa07d48268c8883eb0a244cb8c8112aa30aa0f2cc8702061d2c03e803d14820cb464189b5060506561b08c5d0c0a00f4081874b101620043408195185607942be820f2422320c63b8b3b0a5e1b1c144881d28be32243bd829883cb157415f41959d6a01f2081c07d0206065475a8c86832b19fc2fd86c525020b4a081c103190e408c615410386c230ac4cb8c8718ba484464182c9174101f6081807d0e96322430982c0827b0bbc4374103820606d415f4103836a320c350807d0e9631743028c4f190e0b3c640856510660b4c107883d05be1d5c37a82530c9608bc30795ea80fb3174302813d051201f4643867f28be20dc169407d80fa04f41448c4f036a320c26182e7190231c43cd407d991206546158693027a0a242e48fa1189e175c0da8c83007a09fc49081032302096c510860f00fa3aca0cac13d1f42040c64482890d92313c62e8605036a320c0f2966f0cb20bc433081951786463a0f2c13d1f4232241448c4f18ba18140da8c8304b6288416f81e50c1e194cacd419588c206d464186a5027a32241448b3b0ada313c33e84c9032a183c2f9825b18ee06347528376832b04f47d08289167606d4641969901aa034c31683c7033a31dc0c69028827b06d4641856d18ba181401e893b13ce00b476d8c890c1e06545598c87027a5a64aaf413d836a320c2b6803d13ce183c6278c5d0c0a24ec64481951566321c361802d124a30ac317813d0612462c5288c810a5e17341fd8fcc832b32246278395056630aa09ed5f72a0226ac3a541038f06313a03ed50110b21e1450d81bb2302216c3be839500fa158419180e91daa040c0fa875f0ec214e429a8729246206540ea813c836b1644627803d04fe24840b88c890d1e) (q (ReplayFast.packedGroup 6 0x2cdc02b9205184e08dc24d835b07c20f8c5b8807107220bbc47d8c6d05fa095c168829f050a0f6217ed205184e1d4c40286bf2c4231d43a5869b1ef643c2007d20501be0d6c02b849b07c20f8c17e83110242003c5c242fd867a0bf410d82ef19a208dc7b9815d1e7d0f8e1ad930727f24bfc0a7886b1f3600bc00e8031298a091472e901b16ba2cdc5a48b87170a2e2c11b821b073640f21c8cc2718de2ef4a478c6c80af037c1ad920526020e4402b824507c6091a1c8c5d30d72116c338858914e63e64991405781be0d6c980920500ae2114a46814f07dd015e06f835b240a0fa406f835b260248141c88057159e210c1f0439181be0d6c980920507220fbe5b883e087d3053c0cc801d159d0f8605a8aa915de003c5764391826243ba1c4c0b504362b7a002c00507120e441f043e7acae31021f2c245048e0bbc1f1c01f1f290f86112946d14e23dac7b38f650f5a3da21c8c22511b2050c47a88ef02f61eb40214389800a08941c48f611ed63da40a18f651ece1eb47a34389a8da22d411b88d686f342440c1436da2fe522c3f58382867b3dac0ae8f3c866f4274531432182c63a7a188cc2702422d2217ec21b06d90aee3618d36837b42ec8628f231d4643020acd5c10f0d003e11b82f30d2e157410d94990ff6200c3bc88050eb21ddc19083250b3a3bdc1298255062206f415d861b05c205640074125a6024c7c15240fb854a013c40b40df824a1b0490280fb01be174c61640df824a03ec07f8125235e481461a80df0c32309c35e868510ce57ea092c68301be46bc90280fb024a0bf4679821b21da3dfa17ec5d30d81049636085d3240a03ec34182fd01be186435e868502490bf6301824d8c0a330a092c6c31e761fe41c840fb849a037e36085d305fa037c8d691af240a03ec13f8225066e33dc704812505e6182c19e43378d862f4c1ab8cec81f70bf406f91ad235e481407d8cf719da086c3618603085103ee17e83790436037c1888775100242cc19b86bd0cea19cc8d691af07c6306470984e5175a03ec1f08deb071228dc6a043e386f21b0c58e82fc873b34242fb437985fa0bcc06f91ad235e38243618a011b390cf671c91ba866f46b406f91af0a8a03ec2718f7885ff0b6c74642fda35a0bf424d8c8a85fb46b463080ff05fa46bc64b852b0d7a1a143388609167e20942608011178a4784620860f13ce2eea17ed1ad18dd037e17e91ad235e03ec17f80df067a31841f4833701690cf608e86bd0ce613941ff82fd235a46bc07d82ff01be19c43418337067a048457d8b19160a2b84363838b2b4e40245618b1511ba3d3476d8a82867b2e6c5bc8b9114e2130426583e2866f047435e867309ca1b04194c44b030d0bfe17e86bd023a19cc8d691af079a373c63786c30d0613945c38dbd1b0e0ffc09181210982181446e88c703a21d0a17ec0df049b46b4902824c81bf0bfc34182fd0d86047435e8673235a481427283ff01be2d446628ce50c0a13044fc40df8d7a19cc08e920509ca0bfc34182fd0d0a1b0406f8ccf19b2330429986192049037e1ff91af065232f406f8c390ba6330a194c6830c0a13043de42ff85fa1af434291ad235e4814617861901fe30940a090ce85fb46bc35e811d240a30d4341867316ae13946758ccb01d643b41ff860513f1037e295852719c1012e4cb83290a02012c6fa86c50d160bfc443404b9066083c06f82fd065214040258a5b01fd0ca617f82fd065217a419e897e85ff0bfc280812885ff0bf406f80ff0096296c1078833066d0bf617e811d06f21d2c1ce81c305fd0e7608e81290f250de61bc81c32a250de61bc86c505fa04742fd88870f26352a1bcc6c51066083c2fd839c85ff14043458ec501fd0bf60e182fd07ca03fc2f4833720810bf61f280ff09fe037c1bc82ff0bd220cc10790412bc2088410f82fc87cb17a41f243298bd2062c107832886f317a41bc83e58a02062c10783e506530f9c82083292a264f521f3c74b2a2631b21f2c129073b221c82096a11f6d0de62f480ff0512062c107904124e21ddc42086ad0d1604a21b6c21717f90cde4a195250c12365a194cdc50c12362218ec4d509a63f3441942ff86aa3dba17ec41120ce3c2206fc0df0d8a265c7ea8833041e17ec82095c8858f1a8cac383bb2b0a546c0e384f10dc90b0e2938b9684cb0ca41b1425f85be2b420dbc88d1cce09441278f6083430b0c78341719cf63f3c0ab8f7681e70b6c07941078e1e13e2082cdf31732412c67140fd961a29bc8258aae81e703cc52f8a7b03ba29fa079cb2917ce2c8a030c49b00c2338a04dd2710511018607f804b155a265c6749211043633945a681210b29012e0258ce90936338c030825f0c760d6c07f8ceb19ca086c1634061809633a4030921119c9018665982df009633a424d8ce30c0601843fe88210c961864675809902e101862ae949901fd012e4cb8ce31066336410786c701fe41043028cc0802314ac34886c321920fbc30284c12ca60fcc30c861f0c4201842ee82c92402517c42388490632140c1ce83930fa61f140ed8a4900220db40d281b7020e4f2426684730f7e1c644cd8a0f1d6a2522008c52b07de1814260869107e6187c31086c300c2177490083190a060e7442487c503b6292430c873d28be1f4c27f8011092206ac1ff8973023a3c4c27e84c909c9) (ReplayFast.packedGroup 6 0x262405a95372b5a183c1a481ad05ea49c4b0b87750aba1bd4582820515c1001606f835b00e2003c90283cd000a01440098a2500764bfc0988061013e126c05a821b144a015c2658af8813f3ea484090711d2613b407181b1007e41dc0c183cf04ae2412030c897016a4c04995936f018203dc1e7849b048203ec64d804317b6091201dca251e4a139426486772c0e163402b8fa9210200ec276843f20ed015e05a868300860e2410d8aaf160629bc57c8b1307160d248d1852f161d00ee7b68e931f524204838803b09da41dc8d3843720fa027c83f401380a2001406f835b00e248140098f2509ca19dcb03858d16e2015c00780df06b64c04228843f00c2086c7478f810242055c2818b9880c32534090812520fe41dc8408f1f0f5a41c2009c0df06b6481497f8131112e0184980932b26de030406180f7079e126c120842b0025018624d80df001e481497f8071000a015c09780d70436047468a8e8f1166140c03082af2bc5035e06f835b112e48147484057801e481407f81410a06400409981d716610146271920501be0d6c0078071000a014407a83d3020a0f3c2098acf01ae126c5b880b500ae2adc5898b0116321b1c096405780a2481406f80f5020a104c567835b001e01c400283cf09360f4c06b8b71016a057480d8189144a3b0c1ff815f0fc2058c02b877510023a6457c857f15f5058e06f835b001e4814adc806082bf02d48f687ff00ae2abc2bf8ab080af02d4341839b2b06407c1a48a81045a015a0aeca6f14ee29ac5388a630d8604b626581de81af4fe497f8197070a406c0928ec301ae2992092c1770a560b0a06bc8b301ae140c0b28739064104161e7949081eb014400280df00e2041407a812d0d6a0f3c90280df001e04941ad825d048e1fac1b684dd018203440c0819d16e24eb451283491cea0cdc7328251028504b606f86b909ae1a7416583d8824b082c34e85b30d7103d60828051001e03d44c2410581be0d6c902819881eb10c4387405181be0d6c90293011f3610cc2228051079e126c06080f5048e004e1528071001e037c1ad92050026041407c80ff00c209140998fa909d23e8a07cc55317b5004e0df804303ae51b2002c071001e037c1ad92051d9a1a6ca6295372b5a03e41e983c100261c3c22580df06b63b3403894c507a6003c902869b01f254dc1e095ad00261c3c228930121e21e1c15283cf093642fc002811d0262225c0ae855b024a04b40df81d7008504b606f835b1d9a53141e9800f240a1a6c07c9537078256b4009870f08a2183c1c68105025a2f6c2ab9072825b003c06f835b240a03fcb33828900c2585c1628284824b51b408281250a0603fc2bd8b98824b42fc0f38a6e800b1c3c9808005024a02d4021829e824b05c4092824b11f651b2092c163020b326c7d384f720e9004e0f485ab002501c69028545020a01c41e78edc820b46d435c80df06b647249b18545240a21ac107931f020a0f4cb1c91f502b2071c197936504620e1c0928845168e2dc416780b50692262422b81ad07fe0fc2092c6b9039a161410f82211dd63c240988e62820b037c1ad931f2646083c902886b1c5a0f641c691d116e202d41a482f524e21dbc92d837304b60a84b08822480e3037c1ad800f23924d8c2a291b5240a21ac0388e2d07b21e1c8788d5f1f0e3a0417784b709664c049958051245604941e7849b003e057c13b8005020a02d4021834901fa050c18a8a5e820b04140de8163025a3e9a082c74b01fe140c47a946d209d01c606f835b240a0f4c0ac80710066008409883111e1101c606f91c90a8a0f4cb1c832f059e01c499584e308ad01c600782cf0a8a037c1e991f50c1e58e419781c7240a0564b0e82d106b64724292831109ca19dc33d858d05fa115c0389301079e0cf408282a701fe140c47a8b3f166a2cc42ae84ee854f086c0a182a705122d6c2818390820b041428188f516ee0e462608558867b02d41a480fd04360a9a188d1b50d72037c8e4854507a658e40e382d106b64814435844b275a2dc480d80b514da29ac53386830d8e14fa17ec3ab0709082e12380d50415055e7c58157200109161228aac837b51b40de804285df003c1ec870f03d23a02167c4b7269617448d9429f904e0d22142cb0d0a0637ca12bc43720fd09165828a0714fd06f60eb8a54825b04cc09688b5203a4cac0ab82251e963dac09988b482cf2deca994057ac462b7c5818af91f8e2c3a007c3cf240a037c1ad849b001e015c0b3948d029e21145b880df09360d6c90283e082cf013c9788816809352340a78b70801f037c902804919a631bc007811d1ce61dd4400849b1b86086c6c3860913d20d6c44b813100ae0f841f185810afa0ffc2ad812f02bb4cac4f280c301ee1ad475b4049801e047424d92050092057465e8cd10c12086c2cc415d8092037c007811d0d2e08dc0ae936f07b20e341ea415d846e037c902835b001e225c122805709360f841f1816702ba3a7a024c0df240a0d6c0078897048a015c24d83e107c6309c11b804904fe059c0de825702bb057473b425781be015c902849b07c60d6c1f0800f112e0914613823700924dbc15241bda1963a7c2258451087e06f20b3c167059d012663680490722403c822400fa40a037c1ad805709360f841f1800f170e31bc6e1812104360cf2007c0df001e))))) (q (q (q (ReplayFast.packedGroup 6 0x27da043c13302be1e14a55809f0fbe1dc4073807f0106021c4b8815d11ca058c186953105e224e452e897501be159c4198c0d043e356c33e86a31322148c4bd41638f0a057c04f820f1066086c06f415d8f0a1d9c04f8081010a212c0ae8e9d01bd057e3ef87710ece020c043815f02c6083c186866d02f6057429089ba82f7020c043852111e1058e0c5809e82bf027c0e180e70ee2027c0b287df061a19ac33686611fc6020c04385211405057604080851d95055e1ff848e81cf039c04f8a2702ba1ac40ab883682bb012c04f40e7813e0574409883901cd0576362809f0cfe021c04285fb0bce197494140d78aca08fc2e78636811f027c06b86ad013e1a243c586870d16035c047815d0d62012c4da89f682bb027c34680f78d16251207ac21b23f1037e49394ab1301035e41b8785011e027c06b899701ea03dc06f815d02c63dec3c28083010a057c48182fb1211058e3ef8a0b0106021c29084cb13d5057651d892729563dec4c040df813e265c06f8957106e1dc404f8927038654c206fc0f5106e03dc41a918b00fe037c307815d0e96240c49a832d1212058c1348d7f06623f320aec0f5106e03dc41b8771013e05ec0ae896082f720dc0af81778ee20596134820f2b3e0c5a0b1c0fd0c71057e3c294ab0ee2027c49c815d9d3a54c207ec27307d9037e06f80f5106e03dc3c280fd02b9037e41b80f7107a202c2ad85670aca25843c580df142103f641b80fd0f0a52ac302897113ce27220aec083010a1d2c4818935196a0dec48440fd906e1f043c28839013e19fc0438081295603f49e488eb13a503f65138cb5051103de36285fb0f2e027a07ac09f132e03d447b88e1106620dc3b8820f2a62237a07ac607013e265c41b876701020214148820f01ea027c4198a0281eb027c41b867f0d8e1fe206bc08f01ea20dc06b80f701fa20dc099c7c1010e020407f93c9122503f641b80d70f0a52ac07e81330392289c0e481578f82021c04093c9139104ce3c294ab0fbe020c043828927a225ea07ec8370fbe020c04380fd1322239c292851f12f503f618093eb2a560e9c0e48a59292a1a8c47395b31252159415540f790221e143b8809f00fe021c04285fb141203dc2f393c50f1619ac3079495126a52acacc899111fe0c049f5826f0249035e4088785124e52ac4c081c9147603dc9e289cb1485023e487808f11d2181c040808501fa20dc3b382170521023e099808f01ad04ce04f89ad0d8a17ec2dc899881ef027c04380850bca49ea047c0f7013e2f8465789b7071a0f143078619011d035e07e88370f0a035a092cea727f903f604f86ad0d16266207bc90f127e027c07a89a7132a0e5c4cf40f5932e027a073c04b0d61027e04f80e71176027c45780f501fa226207ac08701ea03dc45d88c1113e22dc341852722fa132c3f087e723da1e34a5588a9058e229445895312346083c29788cc81ef027c073c0e713fa07744cf40e7813e021c07b89a51332039c8be40f78d8e027c09286830106021c0ee89db099603dc2904125921e04160ee80fe81eb03d451880f5010627f404381050a46276a082c0f501fe1a0c50c80f78fba32144e040f5820a027c0418087010a055c45788db11764f4429480f70fce22943c68125060204cc46682731196152c07a81e110d904ce09988ba82af027c0ab81dd136d055e0ee809f0106021c4cf93d101cf1f8c3e180e68267021c471412f8d023402096c68129a1049604f8083010a22a41bb88ae81fb0204042829901fa1f743b2410591aa027c4d881dd145903f63638083010e03f432b852081fb02040428607051d03de1ca8083010e4f4493c96b281eb0d6486c40e79492265206fc6190c22296206bc96f2956243a04fc09f018e284c04380d722fa27c206bc09f018e021c04087e30f864f244e740c78a1e001204fca2d13fa276c265800509fe020c043852101fe1f9c3c694ab051240dc04f89510d3656ecad6835b0a4a552c445409f946240dc4a889db000a13fc04185332a96144c445408f863e1e2a046c08d011e031c0648ea080fb089c07f402b96fa35440ee8d988037006c0154071a5520a92030c313168900ce0198060805700ac65b807080c315d4138806080e308a4a394061873a17ca02dc30d01fd015e1e48d7280a352f4333803a8093026c03e403b861a303a009c05b009e115a007d64b12d6374a002c0df06b600140079301009e4bc424d8816801f001406f801300b6003c35a8585045207fc10084d90cf9003e002801300b6037c1ad8071001e48141e686b91d9a1a74271849b291a0894114814f04fe07f45b880b5144a057401d842d234e0fac06180d3275a3e4c0cd817b105e0f4c43c8e6501ce0de201dd20501be0d6c00786b90d3a5224a46814f16e202d4766815d144a016c11481fd0ce219d422e845b1f02152440b85f707a64e541c18f19034606a40cf8ef51561004e90280df06b60014009849b108a0122009c0df06b639a4002820f00e2003c90280b5079e126c19f890529122114a4686b509ca053c4c48677002628940ae803b0be24edc02884570856030c06993232312109407e405189ca4c0c21b8051098e50dc05f8e752312399412788fa80a33e0427280d30926462472b89011e6a236447d80e309da422c2cb9004807719dc31c8f0b17f23c42009c0df06b6) (ReplayFast.packedGroup 6 0x83c5d840f781b6037c04395b71bda17ec406871b0ffe0bd441391bb041e058ca758de2810f021c6f18f7b21b62c72043c0cf1ef634bc10780868133049c06d815f01be35a407b8183041e02646f18ddb1b22021c5c18d2f02ee20820c1c0cf1bc6026604c8b1d028e24ec86d417b811e376a07bc12701b6037c6f6817b1bc6060c6b482df1e2a3904a75861110061e7c3ac877724ea06cc07b418381b6037c11c817b9bda35a440696a1028e252c12d817b1a5e56140448cde82f737b42fd95b705ea209c8dd820f02c704745ca812103d6411a0afc12701b6057c0b18d691bb607745ca4163824e057c0c180df02f6036c00a81630c0e20cc10792150326196c82041939066083c30386ad106e1d9c146825b1cc656143f4418382be058c5f786050752300a0bdc0db01be00540bd883302f630246978d6905ba085c13080cf1bd905ee107817b181234bc6b4927105ba1dd4130876b0dea0d1c6f6417b82f618143038bee82f7083c0bd882717b105ee1078f031a0605ec1a7868b1a3505ee696904082bf049c06f80db02bb049c0ae815f02f6060c10b860714b63364666884e830709e45e7417b8762426c23a415f9812057ca4a860f13be34bcb4587750dea41a20afcc0919be2c5c6c8809717290576093815d1812378c16d8ff104b611c43aa968d02be337c7c68e41137237b20afcff104b64fac69782f51fb6421c6f689b5028d05760ae8603177e0e620aecc05042e2e7452d860f292a336a06fc0db18fa037c62d80ff0c0a3134073c2df0751037e63e880d18b6039c0aa80ff0a0e1ac441e883f0dea1fdc03486a30d42037c614836301c231e2073cc5b0c0a02d47768c29129e20dc41e86f528be30ec07f80e71dbd036e0ae80db242231e42878005189a2ce40ee81b481b7036c24d86030c0a363a06dc50f000a484424d815f02c60b7c6b28d63210e0bd417980da82c70b6c16f8be482bf143c76680052422126c0af822505d2058c6b28c5117ca358c2ca85ad140e11c408e8cb10eaa121cb468259202e2b320b1c49b2422058c0558dde82c7143c766963d093600140af82e9044a54846028217140e16b466d848715f2140c6ea415f8a1e0014908849b02be377c0558d6482bf143c00292110936057c54e8d6282bf421ca9082f505e658f406dcd0301b632c20aecc690936143c9088db1000a36cc301855d14463552099cdd5045e363a093c15d1816049c6f8849b1bca180c63f8133000a35ac0968ce105e6086c80f8c550eea0e341c788510dea34c46f78c1d2c5d05760938df10266126c6f28c7f025a338417985d9079e37aa099c127057104b60938df1025a3ad46b5412d98fe04b46f5813301323792099c127093637c2096c1271be237742e886bb03c22c02093cc7f025a2e5c0938c0b026604840f58ddd1b7255bc4198d93266214045238ffe826705741898777108204ca0aec127042e302a093c1271bca37746dc956f0846140441b8d931066083c73e8d310ee23fbc0b28dee826755bc356412d9bca31fc093c21b14ba364a07bc25324e207dc15b83a50e9a08ea00dc3b505ca006c74091250be617d433890bc81bf1a8c35087eb01bd03d62ea858508ad037e35186a129220f62043c0871b21036673e8a7d109d021607f966700b5020e33884110b1902060418b1b16122b942ff80810169020e042820f016a020c1a482f5050e2b9430280b501060d2436485ca810b2c240428b11016a020c1a486c90d06023c572409fa3da3232047c4c10c0a02b41ff822322264cca041c0851622020c56b80b503922ad404f8f7b150e0364047409f963e02145888ae50c0a02d40418ad703922ad4179868311d647b4ac1830d05522a1a042c08315ae02d42bc8085163e037c55a809f06fe0eb420e8a352aba1da42bc8a35150e020c56b8a7515ca3a34073c2d11c59027e06f8ab514ea021458f809f0c561a84372838d016a1b2430192a1025a068c3c68870813f02d406f8ab505e6027a06fc085163e020c56b80b5136a07240a3834905ea421a04fd087028d023e5038146810b1b0c0424083813e023c04180b4813f023c58d8aff0d8e02d43418ae50326321440788a7012b5a840a3408f812a051c05a868315fe1b1c047837f013e2c447bf820f0a5e28d204fc0b50d062bfc3638ae50c0a1fe441086cd0f3e023c1bf82df24ea0274325838d183a2a1a04ac0951622173c047837f016a1a0c57f86c715ca1814366876d012a2c4404f8f5723da2254a42936b041e0c34a9882f1156a0c5c11e8414813f15b42e791a7290a4d24016820f04b645ec5434095816a0a5c57f408f95ca02d40478b110c12086c413408f95ca02d4067820f010f18144134085963a02d2041cb11163617f45848b1b01030824579407f98ca2d0404b8bc8807b027c0478087104220dc358807f04fe020401e85572305020604f8087106e1ab403f80df0106198404080851d3a025206fc08f05ba01fa041c07f013e021c41b86ad0d1627844e6891880ff027c04388370d5a1a2c03f88ed013e021c41b80f70d5a1a2c0738083010a037c5f0897513c203d448c40df813e021c41b80de80ff027c04388370d5a1a2c93d89f701ce027c043883701ee1ab4344878b0d0a01fc2d885cf024e27b47a040f7810e20dc04f894f010e20dc04f80f70d59037e93d86ad0d16)) (q (ReplayFast.packedGroup 6 0x1ba40d88457065e008a0d8c52d09724d2431e40618d6220dc08e87710d8e19c4419820f0db617cc03094bc830319cc0b0d36f09c904be02d824b004e01a4350809100e60b94338883304620b8c94380d90b0e03d4031827f07ae061436f8451087e245a031c24b004e20cc354836322823f4c86b8fdd07ae3aec4568f2b00c606c436e8e8110ca038c89484930dfe42d207ac05b04961aa433880d90b0e114c28883631fa607ac26f8e6c81b31044125407387b219c403986dd0be6012c607824b0ce201cc36e85f3009601a4419820f0d0a0362039c6cf0496016c03486710d4220cc41d922900e6020c363858504c217c4296846104b6083c34286730cfe03d428884e507ba05d422b83d9097a0e340e6812f06061ab462c883927b903d602d86a906c60f72039c073049501a6125802700d219d473c8833052a38b2034c24b075a56b477291c907b2071c1c382311065016e163824b00b65a84145405b804e092c77689b50ace20cc05b820f01ce20fc3fb883d0dea20dc3b888e707621a8c354847523920cbc0fa83d9263e0bc414a90fb2692161c8d380f509fe07ac02d81d700d20582013c181049620cc41492151cc634b45fa80268303092c4198181075a1b94ad695bb2b82277c35482d323aa476433d830904560d8c90a8732830309641258181019e48544148e6284c31b741ec42598496060433a83ad23aa033c9d7909b03350606351804b0d0a092c12c956b1d3a060212cc6a30d421b1c36295d1180e33745038de6849f1b9c25d86e48497093c073883704961b3c04182578d8e09460c5820f0ee219fc3fc86ed24e22cf2127c18b041e07e448f89970d9e020c3638ca9110e1bb452d824c83f3012c6cf86cf03f2020a125cb2b075a107412586a106863b9471681c7070e424c0c5424b875a107412586751cf2062c8498e2c84970ef47ec42458386296a0b0cb5b16e6058459a42418c0a00f20c0cb451f3a4122012c181004a26fc8a1406f824e38046fe806f1b3508ce9d682a48137026c07f41f58d460efc7da86e6829308dc619412b996e04aa097c6a905b21ab441a8779106e1dc4938812f119e00948fb8ca0825f328c8fb8d2a815720cc1078fb7069d009e02594bc804b00946e18c6f004e051c419820f0132296c6694099804a370c01381471066083c63786831b0e026407388370ee249c469082331c92372a013c0250936370a012c025028e05246374025815600941ac80271b9e1b0c58e8c6e804b36f4577802503c23562055c0251ab231bc0978dcf132e02ac0a341e5872a0bcc3cf87770dee0f440f29530825f00946ac8cd3072a1b0c6378d87025e18240f686f703e9026663782411b862ffc0128d590132373c3618293170d02661208dc317fe00946ac89cd028e0b7404c424197fe126c1208146804b031c6de81470496370c1228cd305b231bca2580252a6109160a3824f1b9e039c41e86f5106e31bc6c386051e1e3f9c122424f81ce20f437a94950c1e08146c34241848231ba125c997028d091669081c91b9509066c388330c1a083c01e421d841e1aba0a5c21d029508fe3038217104d08f6a4c890b033d08ee8018c228473309c11b8c6e844f103c09c420189a64be206bc607040102ce05980d7277a5612111c22305cd083610f820c84470c041aa81c9074e0ab2059c62b0aca0c041dd80b327f9082e30386ea81cb039410042098a66565c40f906d2af1080607388370cfe1fe4a6786c7025903965a2860518b2316c0728c66838314cc5f140e78d5a1a2c344820b01ce31bc1008c6c81cf1ab410586890d16196c07390e71066083c0e0904081cf082c356868b040236ec10586ad0d160824358804b136a355c51c80e71b09082e0c586ad0cba180c107857d0ffe196c8054209a4f61ab43458c75041205246e442098d5a1a2493d868b1b9e080635881d3009507fe1108832807b410432d866724b1005e01e801683ef00f429e41e9807a488a0f3c03d0e2505f6736817d0101077e16d82df17d9073607f89f5051106f630286831cbd06ce92d87dd031a43f49df419f963a086caef4199980206646e382dd0139066660082931711064e26086070c9a20ac047860f0ed6083c13341838e360e0404741779442051a0b1c6f51dbd057e10b82fe8297182c21241358d9e020a099c13303ae07546b04133959a077457b40df838a071ca62409988e2275c3cd85b6810f00141ae4025841e0092041c12701be057c0438083013204cc419820f14b60b1c65f8cd919621814073413381be020c419820f026a1ab441b883d0ee21bd493882891a062e0c6874099824e057c04380db0106037c40689971ac6375404c8d8f0c0a052cb1182df0265052e3028be119b60ea46928a5a8133375486a8db11b1e1814a5a408381be020c0b18177013249c43bb88410d5a052c52d86b10a0e293466d8eed15f105de4cb8d2882c7020c06f8163051220cc107836114b61fcc4118ca30d463bb46878d1d00d1058e06f8833041e49c43bb88410d5a04d6b5081348133083c01b40839ef6026433a8e791c5a1a8c4cb86a1052a020c6ef8cdb2242378204cc3ad2b8256b437284bb1c5a3aac04c81c7070d026614a818a810f057c09380df01b6026407b8d2f010e37b42fd95b7101a1fe436688070eee0b1c66f82f3203e58841868de3028e) (q (ReplayFast.packedGroup 6 0x16c6b080ff018e54c4ac1820f180609a43578dd90112375a063c05b1ac21dc43cd927501b64382003c0830d9e1b0c06380f701ae025402d81270d06077458e83571ac62f940998d6501fa001c6b38365100d04ce02d85cd0d5e4c64b2c820f1aaa0654a988d670ede462cad141278d9e016c62681411d6503de063809500b603da06bc0c7012a016c06b80f79962077466c40d7818e03dc02d824b01ae09e407f40d780b604dc02d80d681ef016c07b80c681af09e412540c780b62da404a8b4b16722e3406380830d860e547f4813318aa083c5938269171d031e02d8b6905be2d2c5c9953d0105025604a80c7171a035c093413396721a0c02d8b69163a2e3c0c98b74824f2e5434f805b16d2049c1ac81e114d5049e18086f281af031c163838d01ae2e4c093805b0c262da45c0869105be566a06bc38d018e2e3402d8b69058e049c06b8b2705ba0f443cc918b0dae2e0206bc3b9076e0e3459c868300b622f4093830127b20c5c7e89189171e0074018860312b604ec5c840c7858e049c361805b012a0c04063815d0d06035c6b489a117ca04cc1c683b7077205ec6b393d9062e3f448c48d63003a00c41e3895b10b253546b2417b8d06016c2fd86131e761a446aa41338602016c657838302f6359c12d8d630bf6184c2af8fe481af0254180805b03ba376c34f80d7070a53d41a683590265035e0ee81851baa180c04a82c7018e300c4ff815d0d06016c0938301071a0edc1dc80d71bb24f647e89189003a00c44ad8dd702771a3c30c8f3a81af180c4fd86830d86175c30980d7027607b479d885903b2073c16b86910db2127c0fb4185812a0b1c06381dd180627fc6ed815d0d06049c180817b062e0e346ec85fb0c2606146eb8125841a04920c2c68f1e7505ee180838304de0e14a7a8e950d3e05a41a682b30d5e4ff498c81191da1057602d815c818f049c02d80c702bb03fc09bc1dd1899031e02d86c30d0603dc30387f910422c7406381370ba6358a09bc60703ba0734ace8dd481ef35a40ee8dda818f016c35d8132812b04d40738837024e1b0c04a80c700b60f1c50e8d62818f0f1c5c7409581ce20dc33f8301012a0c5c06380d786ca3762063c09506020c5c09380e7106e19fc86483651b69025609380d7180643245fd405b81ee0254063805b01ce000c09386c3107220349ee8d8c825b086c3db40f7812a03dc0e480c700b6000c09386c301ce20dc40687f9219217ec6da40f781ee031c02d8003024e04b40e19664825b031c02d8003024e432468d40f7818e016c0018259024d031e75a809480b7376c02d8d2f018e2e5407b8127002236da02dc0c7012a0c041d3952b195e53d409b812d11ce52543518eed059a52bc02d4137818e02541d38caf1bda17ec180838304b620343098ffb0cba099a063cc7d02ba30243038c7d101a025447591ed05765a2c0a381371a5d0256063880d04c231f466f80951bc6180c041817b181258d4475417b818e09840c2817b1bd9099eb4a8952830b09840638db719be020c34980951bc6180c5ca880d1bb65a54618801112a6051c4d58d2e82f7031c13080830d8602546f186130c0620340c28d90812b020c06382611b22181463e8cdf05e6203436188eb23da2024186820f012a05ec6f64095ac420252130c003024e1a1c361818b041e221c3028c5b14b632fa12cd0c918d109362d0859f0da21cda0b0d5310eee0582125c245132e263a118c2e9225e0d7c793422b9a8e184c6a142218c22341210ccfc31c0907fe13696a70541073630c95f08363597c5a98860830b157c1754183812e2c5a0c0c68f0c26219ca12406da0d201b42fc416d8d060caa0b0c6050d990436341810c825f096c3088d4e821b1814781808e82131a0ca9991ed0f1d03d634b927523fe47da06cca5b049a00f2062cbb903ba2c82057c0ff05120abc7f3409181fe4d0c14440858316083c3ef80850c0a2cd461b8c592d82316a042c67f0ff200f463d4073968a49c453e406980061fa2031c6710cea232c36e89e680c318140c1405b860202ba01dc21901fd009e36395fc80372d049508b628007092c0138833043e000c030806900b65a8420880911d4e00ec13e91410a221ccc2b4801a807710442b3936b08a6006e18e80728007092c031803b004e0b94062823100360ecc9438221041e0f4c168806100d2016c878804b0d6220dc41e87710dea021476f800302da226c2c1889109be0612062c833049500ee1258833049600ec2b386a900b6009c1ee836302aa087c74b806300c201a4753867d1cb625b44a381eb02fd00ee013824b043e083c74b8063076a0ecc03080c51d4e1fc402585650d6219f441b82f10ee200ea062c0270496018c034821f2d3a030c7c940738cfa0c2c086841109c9018e1ec80630d52016c49183d680c70184373824f00b61aa42a383d703960d8c0bf84e300c21aa402d824b004e0f5c1b186e7049e151c0e5817f018a1b942b58063110618f2031c02705ca0184034805b0496159c06781ff021a08c401a89412691018612580270ce619c4350883300e60b9411880d900c213fc02585f3003645140d883d700c60cbc22b406389fe0582030c05b01b219cc07a806102121392030c05b0496009c03486a1012201cc172883304620b8c94380d901ea018c3678083025e0f4c0c0817f00c2) (ReplayFast.packedGroup 6 0x572a025c049007a00a45f08997187e1b2407388390cfe4f7462f403d932e00f40258c2d1922000c125404b807a00dc0c594891f7e01cc03586c900965954633404b806e062ca44803d00e601ac364820f1f7e1aa4001835f000208ecb2a82df18c2012c61240738092159c0148037005a001c23080fd006e062ca4486a900060d7c00080ff060608e2035c0370d52311c1f3800304c500f601b818b291201241078fbf00521aa4367803d000e01cc07e83e718823084000953500960d8c41b883d106a05543ef87571016462c3bc820904aa53e417082d500d501ce36180371f7e01ccb2a8c6080e71b0c4ce9655184900f636780490316083c0148037132e322c616948d009626741688c3f1d7a09cc991805519ae416a014c0490d5200a40018015019e083c04c83610ed2208c036807300921aa40148003002a033c107803d01331aa40148003002a00dc024809918a602ac5e240998d5200a400180150092033c1079535106e20f43b386f500da03140da4029815e00a48ad94ce8053062c10780af2cca01240148099006e55b441e86f5106e1d9c0368a5b04822f5c0e48bcc815f00dcab6883d0dea20dc3b38049031600a4105820f00da00f45e54099806e55b441e86f5106e1dc43b380490d520054067820f00da02645e58c19061a1a243338ffe813300dcab688370ece1aa400a883d0dea0124067820f00da533c039c60506a62c940ee8bf080d714d41268537021d012e11b92972a6900de0358049009615b413980372d422d1c2824037809200dc0dc404bad4201cc4cb804b0cbe02645b6879c8133265cb50804b1f8a001c024856d013202bc29986ad20ca20dc30787df036102be4cb867f1a3e2e1451c83a28133265cb50804b0cfe329c6618cd10c0a0b245a74073809244b4025c04b0602039c41b96a1132e01cc045c65f04a101ce025830101ce20dcb508997015e20f437a800300de1b24128406f9a262e0c683406bad4200a2025d6a1009600a2028c67d1db65a64016404b80925a842b686a50cfa039c41b84d3000e141412b404980a25a840358049276e0264073883f0fee20dc408804b0316083c045806f0c0a03a4a52406b800e02640358049276e026407388370ee2014403994cc813301440248833041e02f404c804b01b502f6b508050813355b441e86f501fe1d2c04c8c611fda4484075872e81330814787962680d70c040738835231620f437a8837102201ac09480991f66362450a8dbe80e720cc10780728117039c41b88110ee236ac6338da724e21e540458d1905be096c9f58d5280d31a9c4a040518092014402589971c1a3cc405e405180a2265c6fa899721923712028c049132e3cc419c404983f201a40a096a10316083c02880e7106e1dc4001816900910146034814100960704b508833041e05a403480e7106e1dc4039805082d3087c1808eaf02d1070603480e7106e265c33f81c106ca2e920e0c1dd00d2039c41b8003132e19fc1b28d76828301a407388390cfe2fd40a041b9853a06e415141bb8ade256a0d8ca1f2af106169b79301054905e616b817882f750a48b1406fa1d601ba0b9cdf71b8e05cc69d817b1c1e00445d3417382e6061464c417382f6383c0c28c1302e635e40dd81c919e21b0c02e8c8e830b06ec64795091b8e05cc6bc81c919e20bcc003827302f6383c3488df702ee183c2fa846113ce156c1a54177899622ac193885903121f7c45c8f5c82e7323c1e6801521c606140bd8e0f036205dc003868302e506c60bd8dc7000e382c34190790996468c6d0418582f60f347078d3b1ebe371c83c869123fa21845a98ba682f744540e0817b039a2e9c0d883b111ce0d540c283db0742318c46941b19b4207046098ba7012e06c464741cd8382304c64789df1b4233c458b8097174d07060e08f7b0377382c3628df7220a542442387dd0376001a0e0cdf721c634ec0038ba70d92542442387dd126e371a0ddd1392ae505ee5d38da10102323c090817b1826025c0c281b1962e33c20c2d0e3191e277c0c2417b8102323c09081b102f612fc69d417ba1c605ea0d8cc8f19e20bcc040812121c60d8cadd8f511a7506563418846830b4a8469d417ba542323a0bbc38d072a32bc6784173aa1a371a0b4c6a3077605a20aed5631dd1049674a8301024905063c78006827705fc5b88e6e8267312c0998d570276198c11e413b989604cc58e8d568267126c6ae8133189635744198d49000e083c30286c7208104dea678d5c826b1b1c00341339aae180c0c5820f02e641046254025878600941408ca5127a149c78c41279e02578c45a40f781fe2d04622893718e503d65aa8699171103a6820814081b71ac441b87711f3a036c67d873b110d036e33086870d1a0c3461a40d78382077a063d3cf1eb1028e6798ce32192334204aca5b19c502260f9912a810749ec420879f106a462c41b87852d5247c480c9293014606ec15a80e9094e169202dc60f0c3205da003c0830112025402d80071a062da40088d54812b001c04481dd16be020c5c082df0e190226003805b1ac203fc14480891baa3d6c041408981fe016c00382891ac22e34041808919b206c448a81d51bae039c57b8ddb0b9a1aea044c38f04f2376c16f80f5211a08746eb4007812a035c07b800701fe016c6b080891baa04d48708c548113)))) (q (q (ReplayFast.packedGroup 6 0x7ac26f8367029a39b214ed2df1f2506e62b381b88533181406c405b80b603fa146c1f70266025416e81ec84eb077c06c826f104d059e0f081df1fb6036209bc137103e0a3209bc81f026d04b608f860b162e04b416d882102ce1224328426d86de036a0ccc03504ea0e7482d415b88ee3a82066c60f0c32118413640018b7a0004066859702b63f5a0b4c0ab02d2047a0c9c19903ed05a60b4819303cd073e36381ce852f157c2fe86c50d021c6ca61846b03ce21340ed429383b603ac13c8326852303ac13c81d92a02079a147c6c7001e206426580e702660a36afb82088517569c02540e589820392143ca71160a07745694285a7ae012a064c0d30186032441642818c72169c1f6427f8156025c0f3427b83160c3a090c1df0242074213cc61301d509dea62961d26c23baa138cb8516c22e645d4870d16d5098e131812284df000c10d801104c1084611780e50a4e039a0a5c1df03c203ac361814a820b041404242058ace0ac2078c6b301e1022604490968403103c10041f18ae609ea0e7c6811efd06ae0d5804b02ee077c0e7950901fe001c23581f103ed073e0e796a1028d073e0ef81ab009618442b181f701fe368c00341ab802224ec5f08147036206ac30781df039e195427780fe839f06ac30780070d8e05dc3fc882103be081407f41ab8022018c13989e70bea15cc87b413d88d614cc09e4011815e001c00880fe80531594352802882ef18140ef405b8982077a008c08500b606d400881f680b7016c02595a703bd016e139805b02ee07da06ec08503ba0702049c68300fe389203ec6830d9a1ddc39f87f910b21e6c9f18815042201f40f7830123763c0417c82f70cd61984107831b009609c407295872b0a062412d81ab21d24f6c06e81cf0126185430b826e84e3224c9f8892a84df11a40f4426da73e051a0b7c16f1f3508de5a782371745099e05e804b0006278c10e41bf81fe0a240df882683170bd417980c482e74c8c29740ef83ba0742035c0ef01f5012e035804b0315000e001817281ef000c07b40f5800603d2118c0030461016e001805a8457000c11541498006052200dc003003500ee001803a80ff000c03f4199800606620bec00302f902060018080801f000c007402b800600aa03ec00300f9040e001810280af000c02b410180060402131c0030a31051e001814684c3000c837425980063ae212bc0030a19095600190cc84a3000c886424d8006438a125c0031dad0926001912e848b000c64c4241800616fa11ec003119108e600195e8845f000caba42218006441210fc00313a1087600189308433000c4684211800628a2106c00313e5082e00189b28413000c66a42038006348a0fcc0031b8107de0018c7283e7000c68541ef800635c20f3c003199107860018bf683bf000c63241db8006362a0ecc0031aa107560018d9883a3000c5be41cd80062e7a0e1c003165d07060018c56836b000c62241b1800630ca0c5c0031b0105a60018cba8283000c608412980062faa091c003183d047e0018ce8821f000c6c140eb800636b2074c0031a8d039e0018dd281cb000c70140db800633f206cc0031a2d031e0018bde818b000c65540bd80062632057c003193902ae0018bd48147000c5b7409b80062d8a04cc003176502560018c008117000c5e4408580062d02039c003171101be0018b5480d7000c6ff8003175e01cc6a1806b00de385a039c08300062ebc04281a300061d2c03595e92bc601ca042c0030e9601cc179806b2bd2021404191ba810b000c3a58083175e048408f812300e6000c179806b1c2e1a4c34180072bd2294c6ff94e303a2076c3fc86cd1e1a211c4a9877b0eee0e7c3ee9531253a14749e884d1094207a40f381ef0649020e00196b680e7000c67c807301022ebc0eb8dfe80e7000c035835519ce0922037c0111ba101ae001804b1b0201ac6a183ad1bfe1d2c3418da907b20b44b5b95b7045d01ae0018dd1175e37fc00389370fca1b243a5868328b636a2025c0031bfe000c0ee8bae8093000c60d8613183d00f60018bbb193900de110821880530c0433e4003809600f40248029006e01cc41b877102ca062c107804b007a00dc33f806b00060d840038f5700de3fcc3bb884100e7039c7de86ac80df0a2467f81dd16b501ae0c5820f007a00dcab688370ee249c4144806b04823462035c03d0316083c01b956d106e1dc493888390cfe1b0c86493dd1a19012e02580e7107a1bd441b8771009201ac0148be1000600f44cb818b041e026c938806e80d700f44cb806b00e60914668407380d600f44cb818b041e01cc280809480e7265c03580c7106e1dc40c5820f007a54c4051406b80d601244cb80e70392022c41b406b8096039c41b8771132e00f40358085010601cc683408381ce00f404c8083122a0a22041c0e7106e1dc401e802904fe01242eb8997118a2d8493882110105026641a918b132e077448d4085807a265c69e8073838649c2035c04b01ce21043cf8997009200a4657838d00d649d46bd406b8092012c0148caf071a09cc07388410f3e265c01b83c50c1e3b1c76c82d107a21b846ba404b932e00f40c5820f01b100f64cb804b007a080c648403d807a012c0738835231620dc3ef80e4809700f407388370ee220e402480290cfe2f840258833041e001c042809b1eae) (q (ReplayFast.packedGroup 6 0x4a8200dc03b00ea006c078404783ba01ca00dc03b00c6009c364868328b61f94003852710de012c49b829d0006028c01d8063004e0da402a8683000e078c364945b0fca4a740c7819122fa119c23189371fce1e6c10c801b104e05e4023821503d101d606e803a80db36540034063807603bc0ec403b804e00ec02581d500c6051c3088563000e07e42a081cc80c70754031806d004e03fc17a803b009615940038c0d03f2073423584cb031a3bbc290825b0fc2027c5ac406d804e03fc01d804b13c6000a028c60f0c220414372403b81fe009c364803b163a000a01dc08f209a018c07f806d004e07e402888e71dda149404080070996073401d8a3680a3051c07f811f0112040c070807507b20b4402887750eae4464129407586d20e341e987b50ef61dc43c292710a760242036c02700060bd48269087028d018e07f8027047e0502015c4d30331009e015802700c609540f081df00ea198c33386c52b32012c3ba88010ed61bd4a4c806d000501d603181d100ea0a7c0ec407580c6077c0f089df06ae079a031c06300fa015403a813513be025c03f8092812f1a0c10b85b500df017403740938d060584055407f8d06085c29f814080eb018c71692cd00fa0154a1b805b074201fc713809327c1018e03e806305d20d7c72280551c861b343bb801500ea08c403f80972a6209fa04bc1af042e578c0d481c280eb493405388732662030484c82471489018e0568063042e01d2031c07d00aa018c03a82e91c6e38d41dd830127de4652031c01505d201f40599331028e018c045808500fe388404b406380aa018c03ac129038607740a040638d06025c03a8667061a018c0e6407d85a238b41244075842e0b6c34180750006027411b8d3880c7058c3ba402b80aa018c025802b01b20a2426081b50d061b14415809b163a01f204dc6f50e5e051a015c04b00aa06ac341802b1c5a0b8c04d81471fb219d40978e78813706ac00c95bb1c5a0b941d681590d420534a4b8f43038e001c1c3825b052e01f6b5080028057012c01580a503561b1402a80a103561a0c02a86c50d9a1ddc04d88490fca39cc0f3800708d645f403e402b809600ac0fc80f180e60774099402b835601543628683109200ac3f2800708d6132c8be8ec103460732052c02b00aa012cac2825b2b0e062442980068143578c104409b9ce601ba031c007004e06ac49d81470d06018c36380550a5e083c0e786cd00061ddc1344027800e015406c80a1036a1a0c101809b0512132c3c785271b2a47b4013850303460204776827a81430ab40f94055800e18140508055053102861288083049a2f8449d8f7b03ce0d7c04480e1028d015630281db09960744041824d02ee06cc3b78051991a033a018c547049e151200ed26b25be0a9200cc1c9003254ac81b84bf000e04949f582210096096c0c48853052500669f58007206e0e9c13581c9150a0904025825b2a56062410886690525002e09b80f106024f64005822d0032042c02c8030803304dc0058ebd04e603c4ab1822d195e0c049ec951901fa007419982ed231246e400c401d826e002c75e827301e2558ca3b81ab02fa04dc005822d041e03c41808caf01fa000c1a2824d00a215b42ea8e4b0849002e09b800b014205ca005c13701e2007418093d904e6558c0468031023204440dd8207001500c618093d904e6558ca8c808d12d2002c8c481ba803b04dc07882732ac6023402a801d00620294061815a80ab0c041398caf066601444b4805502b903c607e813704e6055c18480f1070e05940b980bf0335059633c8307045a3af40ff82ed003302fc00c822881e309cc0ab86790be63b6c83d932d01e205cc9458ebc82af09cc1b888cb1df20304b278f92826f012c07e8221047203f4001855f0d0220ac4009499035503f600881010d061b0c07e804b010604dc3fc88470602049442c880f0c46051a07ec1d301f904de0d5868302da04dc06d82f301ce0594025823906ca20ac38d826327be21643e1820f0522001c14784cb08d6156c760858d034e055a0b2c68302ca03ac8f68f57000d04de0d586830d861c6c8f681650d061b0c3fc8859009604dc0034263abc6036a0b6c09900de05b4051423d847a098a13fc27f00dd08de308804a805f00bc18391d903fa54520d7c21701550526128805b0362022c0a4807f05b606bc9f087d50112387a0f7c5ad20723e1439c41b985d22fa411b903882d33bcc7ef4097812e0ba41248e230b6905363718635120d04163508146815b04140e0408f829a02b405181d9038207bc34181350d9a023c058877702520aa478181f2816320ac04787c3041e123489380b0815b04142b380ad02d20aac0ee809b037201ba155c289023e06e6a8d95872b0a1a8c1554169829a001c363911927bd02b60a68f03029a1b240ca925b03721a0c2b38cb7015a0a740038227082e13644be82a7071e05a20dcc14d05621b2478181b904b6261c14e818d000d0ac6341814d000e1b1c366877705520ab604d81dd05110aa603182698ace0144a918268853f07740ea414d84a2020c0a682730532096c12681770d96001c14f80ce854f1a8c796429f841e47e40c6829d839a04340e8414d81060944126805f269218c431981b9234e11dc4ee8031053a02fc14f82a125624c0c0a6429fa8ee50dc0a6c4570a22) (ReplayFast.packedGroup 6 0x1b3c00885110e6613940038227023a08bc1078b430625003e000801b02010026000800903b2002400081290146000400d810f0d8618340e093e30ed6057a004c00704a2006c0048147027e08440078683015e016cad0400f8d8e003c00d8013099608440048003108e1c2c8c587dd08c20964437804b0ace2f1c2f84013808e07e2004c01b000600240fb81df015e04f40e9804a8013003c00d80090d8e000c34186cd0026039c0ed81e5041200a426480152346064c02540158002006c073800f0d8e0a34368864e8027006c10884cb0d8e1a0c41586f5032a1f74385892f08c2006c001860f27ae012c4378278801f006c00180950116078409184cb0d0614cc34889530e16468c307846105090026004801b007602ba004c0030d9e003c0048203036a1a4426585330d06254c385860f08c24f5c11540098d8e00041c9828d1f221a0c004400f812a031c04586831f2100260fb85330e29000e000801b0012002c1258003163a0042004c0150003006c00380090032000401181d300065424126800f004e004c0628109018d004e00380010046074c12695090012003c00c80270006004c091810901b5004e000802303a654240038211049a0064004824b001e1fe442c8013004e062c36687772a1a08f4186401381ce206c104400f8002008c0e9824d00125424008824b0d9a000c3bb819e8013008c00480010ada00b4230831f0c1e00443418019001e00f400980e7008a001a01ed6a10499008e041823900960024008801900461a0c00786130027004c4a940238d06211c3ee80e701d6001c108886e8013094400c800f00020024341950900b6074c07f80af03ee14ac393804a801300240118049007a02bc06d8183013100f602486c3009e07dc07f8085058202c401e404f8d861b343b6815f00a1002600486c301d5012604580950282048c05582c10d860184024402380060984a2688210296008c027808a8047008c15f80fe809f032c091402380060afc096401980021a9401180190445008e02e800700be0154126800104221514027832f04ea018c032856d00d217c401183dc80d312a47d24065809611ac08b911c80c70234133405f80aa09341aa805d000e09d4040824d2a1209bc0318827051203a402f828a80c707dc05780ff0a0632e202fc289040603a428193d3019a217a02ec055049a09d4072805d00b50156b508000809f08442a29122808b0844677402783ee02bc07f81b5063206c2000c05500360004208856b009e009c7d684af008a159c65b80cf26d6279c02f93d7181a113414a8f09067604c420d8068808b006c02780271f5a12bc0a3813f04820114027802700aa045c100404f80aa006c0008411028e013c1208411009e012c2b180830472106409f859b00c6201a022c045000d018eaac8010809f08149b54027804e0154000801b0c72159c60680cf082215ac0958ea707da0a0414a81f10e660f741b18e1d07b1009e02a8001082215ac0278567196e033c02f93d7181a3a9c14a80271e1214441ee83d906c6099470e833312ed009e00080550036013c067805f052a009c20884df08ae0f741ec817523a1013e02a801b028e09040038083009604fc108854522de01141008461243a0394075404581060192013c411028e163c9b5845900c618e405c875d1e32004e10880068013009c0ef400180aa006c0a38009008a183c1208567019e017c10293d7016e48549d792a303fa013c23b833b01aa004c86381eb0a2207241b1814f0001011602a801b008a18e406792150012081403692a31a124c42036c01b19ae015431c80cf06a24ebc90a856704a210440a38963009e001c3638d0904263d4c2d784af0392034c22b814902a6009c1b581ea808b051c00d813f00aa011403680cf254a017a036c25100da0084054404584a20154208801b008a033c09c806f028d011600d8055008a051c00d921504a201be09f806d800e0196025847b042215148b38e5312a611ac0754045a42a10449eb800708ee08442a2833b259a45bc8a58f37220e1224036401789ee0112004c0550822006c0a3936b0c72090400b858f0096158c90a806522124b3414d909308fa00240ef81e102ce27149f581e680cb4534032847d22d201b4004847f12be45c2036c2db03c1019606a80c301a64ef4872806312be3b840048f3905060782031c45908aa144498f401788224dac1208639229a051c025856304a204fc20c91cf0b3645a4403880b102221742f18fb1242a10ac06a84ab259a50f48b8910912f2434423f80ed00ca03ac0ed95fb002e1b5202ac01b0baa051c001855d00aa0044031949904de180c401877724e203a400c826c80c7051c2ea805500220176065800280ab000c2ae8261044a091471d90de80a301bc0e1403b824608fc074402783c201740f340178d221b4c29c80172619006e00d807300aa009c0fb86830d9200ec0ed884724b61c6c8f681bd033e001c001897d021a014200dc007099600ec293802700da0bd4341806300361b2402a86f10e1607442358eed009603d4826814711f204340014051871a0144025406d800e021401d81df004e006c1b480550a4e132c07b818d0de21f8c3f386590dea1e341ba838d07b20b4476f40638076020403181d70109018e04080630076140c341806c80c7009c02a81df0242))) (q (ReplayFast.packedGroup 6 0x109411d8c49207e3c748214011800208941748010802b000400686b500060014005849b044a0ba42438155079e001c36380d1017e034c1978247014e115c8d39615085619e41ef800f01be04540088015002e3c6c0d29010802f038c01f80770dfa1e942028f1d22ea416200ace851cb10036000849b001600140018487079e001c36392b100f211440ba84e5141a19dc00680d101a6091c23b800f01be004e08a8001044a0ba40a18011837207bc16f8018801f089485f82e9000e1b1c08a86410b5e01045f4803720c1003600084d50cf61ad4001849b0016089485f8487079e00140cd800d0a8a04549f381bf02860f0c50b87d0801b000400384d5033619ec33b90bf0d8e3b74006969f005604541128143008206e2006c34100624c5c2a3400b8002000c243849b079e001c363800520ce002c00484d509b2136c00692b100f201ec07d8f9f1ab60bb4945820f005e00cc0cd8d9f03420b44b2780411c6209c2006c17f02a6034c19783f48017000400186bd0ce6002c27183288007000424d83cf000e1b1c0028003235e1af4339869f001a002c1f283ff0896003c456814f02a2523405f928b0465003e4c480b50022038451f8aae801b0004001849b000200141748115044a005482840038002001424d80070d6a007400792b108a2009485f800d0b8e164c983806702de0cd450683af017e034c0e58477263e004c0df8fc9000500360008005004a0ba4007843f08a24ac400e849b079e001c00680d1017e034c91f922b141a139400f84770cf6090c1ae81f5286215140e28023002500360008025003a126c00386c7002e262400684e5023a0082006c001000a0094737849b05d2003c22892b1003a136c8c4822500863d8c0a1905920a6003478b40258002003c958849b000a009200bc001001e4ac424d8005002e00967cf80fb046a450200bc001002e136c007843f08a24ac400e800505d2008e00a8170802f0004007843f08a24ac400e800500121394174932b0186151c00a8e7b21f243cc8808f291f9e005c881401580020014079400f8002007435a800509360f3c00784db111e0024174802308ae0cbc7d6925d113a210c00a40238002007435a83cf0046065c03380d32c29008e000849b001e136c00490bf000a0ba435a888f023a00741e780070d8e39a421580d5113a210c010c0b500863c02007c001003a001424d83cf000e28342728677001e10ac06980c900ce367c5b880b50042086c7ef40218d8e01047ef400f800200742728677141a001424d83cf000e1b1c22b832f227e3eb419d806716e226240108f8f06ba02d4a18800f071a083c1438025095e008c2f8804104bd00964c482c7035a324c1a440239312001c36382871f5a12bc0f685f115b22b440c08ad480430004002801d08ae0cbc0338b710b7644fc24d813b044a000400280430b5a13ac27c401d80021ad4002849b079e001c36383ff09b2138c218844b00124c8485f801d0cfa156c0b4401d832e522c5b880148037259c0bf4019963a2cca009c2250086050c009401580020014174800e8027000c536400f8002001408340098002002400580070026121c007801500020014a468229237207ec0fe802f0d361a7435a854500320a849458f4f09e6054c1f5802480334eb498192b11f31005600080090016138c0098487001e005400383ff000a2d642ed8019275a4ac442a80c1017e030c0bf854702a627749fc83cf0ea21ad433e855b0aee17ac8a895370796006c4c18ec30fa239fa00cc0010012002c009848716b2176c271800f002a001c1ff80051f3e0a940bf82d1227e4a2c7a793f90a8e054c4ee83cf0ea21ad433e855b0aee17ac8a895370036007200ac001000a19d45f986b90452112c0bf811302a602fc9458e328027000424d8001000a0d740008009001600540098019032e171c20583cf000a001c2a2906707fe1a7c5f986b90cfa08a401a84430ab615dc5ac85ef00363f7a00ed01b04e1006e3638ef30dda0abc10d80028033138c00c8b70802b0004004800b000a419c271869b06ba2fcc163822916b209f400a89a9110a16c200ac0010d3609f4758840b1cd600d415381f50bd6067408d86e4802700540094019a456474c0354015879e0002009c001000a2624004800b20ce001c36380130d3e02d45f9840b045200d45ac830504b645441a484f5028a29ba009c087000100463418b1915a60c8c558400b80021394002800b25da003c89f807127520a92007c49b0001002e00080070d8e1394004800b041e126c11480331b3e0004002811d00823c044c7400b8002139400586c108be05d40c2400b800200245ac80070d8e139408e83cf0936003c9ae92b1018202fc06184570a8e10ac098848729be1ad41fb85a305e22d9c1be82771b3e18fc005400f80020f3c0048b59000e139400282a5057a51dc9458f4f08ae151c215800109360f3c363811d000a04c424394df0d6a0fdc2d182f116ce0df413b8d9f003a002e8dd874b001e002c07f400f986a325c8988c66801714a4b168bbb1bf10026000800500420f3c20984e5009a016402982a505460af49c28f4f21b9000e07c817b2102145c80940018002002400786cf0016000c008820b043a32dc106821f017a1a0c02580070bfe3e42008c00100ae000c00484110ad63a9cb508147001e) (q (ReplayFast.packedGroup 3 0x115c8d3800e8023003400184e3030d003600080030016126c24383cf000e1b1c35a800d09b2138c225844310e60974000800502fe4fe4009400d80021ad4001849b0016001424383cf000e003400a8017023a136c0b5825d25c604540aa80110002089400282e9234e115c2dd80190b5a4154829905d0aa6095a00cc001044a0014174870f17c5005e00d84e4802305540088001044a001417484370b76005c5f181b702d61c3a00bc00102aa415c7b185ad1e2e4154745803902d613aa008c001000a089417486c70022005c82b8e8b20b202ec82940178002089485f86c7000a2fa400b842501fd005e000800503ba) (ReplayFast.packedGroup 2 0x2143c00080030d82001c76686b90ce60014004849b0a8a045411282e920be035c84240038002001c36380050936000c243800b217e089400691af0d7a1514339800f08a2112c272811d022a049c45180fe801f000400686bd0ce246bc0058003090e126c1e780050022537c06880d3065e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36498 : (runProg 6 (evenMask 217) (s36498,get4 s36498 0) p36498).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1.H4 := by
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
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
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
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
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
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
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4337 := (m.poolC true [26, 44] [2] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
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
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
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
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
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
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6017 := (m.poolC false [3, 46] [57] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6049 := (m.poolC false [5, 18] [57] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6255 := (m.poolC false [12, 27] [60] 0 0 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 23] [57] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6641 := (m.poolC false [34, 46] [57] 0 0 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h16 h20 h28 h30 h52 h56 h64 h84 h90 h100 h106 h107 h110 h120
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u80 := (R u16 Z758 16)
  have u36 := (R u100 Z1818 100)
  have u42 := (R u106 Z2136 106)
  have u46 := (R u110 Z2348 110)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u110 Z3198 110) 126)
  have u128 := (R u126 (R u110 Z3202 110) 126)
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u118 := (R u126 (R u110 Z3207 110) 126)
  have u94 := (R u126 (R u110 Z3209 110) 126)
  have u109 := (R u126 (R u110 (R u106 Z2380 106) 110) 126)
  have u112 := (R u126 (R u110 (R u106 Z2386 106) 110) 126)
  have u102 := (R u126 (R u110 (R u106 Z2391 106) 110) 126)
  have u78 := (R u126 (R u110 (R u106 Z2393 106) 110) 126)
  have good : Claims4 f s36498 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3780,Z7287,(R u1 Z3 1)⟩,⟨(R u65 Z847 65),(R Z4626 u109 109),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1718,(R Z5283 u107 107),Z1718,Z1718⟩,⟨(R u62 Z2781 62),(R Z5849 u112 112),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4014 u107 107),Z7561,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1077,Z4778,Z1077,Z1077⟩,⟨Z1927,(R (R Z5397 u90 90) u112 112),Z1927,Z1927⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6760,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4254 u90 90),Z7723,(R u1 Z392 1)⟩,⟨(R u121 Z1274 121),(R Z4882 u109 109),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2248,(R Z5512 u107 107),Z2248,Z2248⟩,⟨Z3355,Z6918,Z3355,Z3355⟩⟩,⟨⟨(R Z595 u80 80),Z4399,(R Z595 u80 80),(R Z595 u80 80)⟩,⟨Z1490,(R (R (R Z5021 u78 78) u107 107) u109 109),Z1490,Z1490⟩,⟨(R Z2586 u52 52),Z5648,(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3579,Z7155,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3827,Z7346,(R u65 Z23 65)⟩,⟨Z909,(R Z4655 u112 112),Z909,Z909⟩,⟨(R Z1788 u36 36),(R Z5313 u90 90),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u56 Z2834 56),Z6057,(R u56 Z2834 56),(R u56 Z2834 56)⟩⟩,⟨⟨Z285,(R (R Z4060 u78 78) u90 90),(R Z7589 u28 28),Z285⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z4798 u90 90),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u7 Z1993 7),(R Z5422 u107 107),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z3055 121),Z6815,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z452,(R (R Z4285 u90 90) u112 112),(R Z7759 u28 28),Z452⟩,⟨(R Z1363 u28 28),(R (R Z4921 u78 78) u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2320 u46 46),(R Z5554 u107 107),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3415,(R Z6961 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R Z651 u109 109),(R Z4440 u109 109),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1574,(R (R Z5041 u78 78) u112 112),Z1574,Z1574⟩,⟨(R Z2638 u52 52),(R Z5741 u102 102),(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3620,(R Z7205 u28 28),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3864,Z7494,(R u1 Z40 1)⟩,⟨(R Z964 u84 84),Z4690,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u100 Z1855 100),(R Z5335 u90 90),(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R Z2876 u120 120),(R Z6455 u28 28),(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4095 u78 78) u112 112),Z7614,(R u71 Z321 71)⟩,⟨(R u71 Z1163 71),Z4820,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u56 Z2044 56),(R (R Z5457 u102 102) u112 112),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R (R Z3123 u122 122) u128 128),Z6849,(R (R Z3123 u122 122) u128 128),(R (R Z3123 u122 122) u128 128)⟩⟩,⟨⟨Z518,(R Z4328 u102 102),Z7793,Z518⟩,⟨Z1384,(R (R Z4950 u78 78) u90 90),Z1384,Z1384⟩,⟨Z2426,Z5580,Z2426,Z2426⟩,⟨Z3469,Z7041,Z3469,Z3469⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4527 u102 102) u112 112),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1600,(R (R Z5201 u90 90) u112 112),Z1600,Z1600⟩,⟨Z2660,(R (R Z5800 u107 107) u112 112),Z2660,Z2660⟩,⟨Z3672,Z7233,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3886,Z7521,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1032,(R (R Z4735 u78 78) u90 90),Z1032,Z1032⟩,⟨Z1871,(R (R Z5368 u90 90) u102 102),Z1871,Z1871⟩,⟨(R u57 Z2941 57),Z6726,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z338 7),Z4195,Z7678,(R u7 Z338 7)⟩,⟨(R u56 (R u20 Z1201 20) 56),(R Z4854 u102 102),(R u56 (R u20 Z1201 20) 56),(R u56 (R u20 Z1201 20) 56)⟩,⟨(R u106 Z2177 106),(R Z5487 u109 109),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z3257,(R Z6891 u28 28),Z3257,Z3257⟩⟩,⟨⟨(R u16 Z557 16),Z4355,(R Z7832 u52 52),(R u16 Z557 16)⟩,⟨(R Z1443 u90 90),(R Z4973 u78 78),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R u57 Z2515 57),(R (R Z5625 u109 109) u112 112),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3522,Z7082,Z3522,Z3522⟩⟩,⟨⟨(R u16 Z777 16),(R Z4599 u107 107),(R u16 Z777 16),(R u16 Z777 16)⟩,⟨(R u1 Z1663 1),(R Z5236 u102 102),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2740,(R Z5824 u109 109),Z2740,Z2740⟩,⟨Z3737,(R (R Z7255 u28 28) u52 52),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3787,Z7307,(R u1 Z9 1)⟩,⟨(R u65 Z854 65),(R Z4634 u109 109),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1736 u36 36) u42 42),(R Z5290 u109 109),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u62 Z2789 62),Z5856,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4022 u112 112),(R Z7568 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1088,Z4783,Z1088,Z1088⟩,⟨Z1937,(R (R Z5402 u90 90) u112 112),Z1937,Z1937⟩,⟨(R u57 Z3020 57),Z6793,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4259 u90 90),(R Z7732 u52 52),(R u65 Z415 65)⟩,⟨(R u121 Z1280 121),(R Z4887 u112 112),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2264 u36 36) u42 42),Z5516,(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,⟨Z3375,(R Z6922 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z599,Z4404,Z599,Z599⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z5027 u78 78) u107 107),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R (R Z2608 u118 118) u122 122),(R (R Z5721 u102 102) u107 107),(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,⟨Z3594,Z7166,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3831,Z7369,(R u65 Z28 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z4665 u112 112),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u100 Z1794 100),(R (R Z5319 u90 90) u109 109),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2851,Z6087,Z2851,Z2851⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),(R Z4067 u78 78),(R Z7593 u28 28),(R (R Z298 u78 78) u102 102)⟩,⟨(R u7 Z1132 7),(R Z4804 u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2007 71),Z5426,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3071,Z6820,Z3071,Z3071⟩⟩,⟨⟨(R u106 Z481 106),(R Z4294 u90 90),(R Z7765 u28 28),(R u106 Z481 106)⟩,⟨Z1368,(R (R Z4930 u78 78) u112 112),Z1368,Z1368⟩,⟨Z2404,(R Z5560 u109 109),Z2404,Z2404⟩,⟨Z3425,Z6988,Z3425,Z3425⟩⟩,⟨⟨(R u16 Z663 16),Z4450,(R u16 Z663 16),(R u16 Z663 16)⟩,⟨Z1581,(R Z5046 u78 78),Z1581,Z1581⟩,⟨Z2644,(R Z5748 u102 102),Z2644,Z2644⟩,⟨Z3637,Z7212,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3874,Z7501,(R u1 Z44 1)⟩,⟨Z969,Z4703,Z969,Z969⟩,⟨(R u100 Z1859 100),(R (R Z5341 u90 90) u102 102),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R (R u56 (R Z2899 u52 52) 56) u64 64),(R Z6559 u28 28),(R (R u56 (R Z2899 u52 52) 56) u64 64),(R (R u56 (R Z2899 u52 52) 56) u64 64)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4102 u78 78),Z7627,(R u71 Z326 71)⟩,⟨(R u71 Z1171 71),(R Z4827 u102 102),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2083,(R Z5462 u102 102),Z2083,Z2083⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6864,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z531,(R Z4337 u109 109),Z7811,Z531⟩,⟨Z1388,(R (R Z4957 u78 78) u107 107),Z1388,Z1388⟩,⟨(R (R (R Z2450 u107 107) u109 109) u112 112),(R (R Z5599 u102 102) u107 107),(R (R (R Z2450 u107 107) u109 109) u112 112),(R (R (R Z2450 u107 107) u109 109) u112 112)⟩,⟨Z3473,Z7048,Z3473,Z3473⟩⟩,⟨⟨(R u71 Z748 71),(R Z4539 u102 102),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1604,(R Z5206 u90 90),Z1604,Z1604⟩,⟨Z2664,(R Z5806 u107 107),Z2664,Z2664⟩,⟨Z3690,Z7240,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3966,(R Z7527 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1049,(R (R Z4742 u78 78) u107 107),Z1049,Z1049⟩,⟨Z1877,(R (R (R Z5382 u90 90) u107 107) u109 109),Z1877,Z1877⟩,⟨(R u57 Z2945 57),Z6735,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u16 (R u7 Z342 7) 16),Z4203,(R Z7692 u28 28),(R u16 (R u7 Z342 7) 16)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z4868 u107 107) u109 109),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2194,(R Z5492 u112 112),Z2194,Z2194⟩,⟨(R (R Z3261 u125 125) u128 128),Z6895,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨Z574,Z4366,(R Z7842 u52 52),Z574⟩,⟨Z1447,(R (R Z4983 u78 78) u109 109),Z1447,Z1447⟩,⟨(R u121 Z2541 121),(R Z5630 u109 109),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3530,Z7090,Z3530,Z3530⟩⟩,⟨⟨(R u16 Z782 16),(R Z4604 u107 107),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨(R u1 Z1678 1),Z5241,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2757,(R Z5830 u109 109),Z2757,Z2757⟩,⟨Z3754,Z7260,Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3803,Z7312,(R u1 Z15 1)⟩,⟨(R u20 Z866 20),(R Z4642 u109 109),(R u20 Z866 20),(R u20 Z866 20)⟩,⟨(R u106 (R u100 Z1752 100) 106),(R Z5296 u112 112),(R u106 (R u100 Z1752 100) 106),(R u106 (R u100 Z1752 100) 106)⟩,⟨(R u56 Z2826 56),Z5864,(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨Z263,Z4032,Z7580,Z263⟩,⟨(R Z1101 u30 30),(R (R Z4788 u90 90) u102 102),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R Z1950 u46 46),(R Z5407 u90 90),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u57 Z3030 57),Z6802,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4269 u90 90) u102 102),(R Z7744 u28 28),(R u65 Z424 65)⟩,⟨(R Z1312 u28 28),Z4892,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u106 (R u100 Z2283 100) 106),(R (R Z5535 u102 102) u112 112),(R u106 (R u100 Z2283 100) 106),(R u106 (R u100 Z2283 100) 106)⟩,⟨Z3384,Z6927,Z3384,Z3384⟩⟩,⟨⟨Z618,Z4419,Z618,Z618⟩,⟨Z1555,(R (R Z5031 u78 78) u109 109),Z1555,Z1555⟩,⟨Z2613,(R (R Z5730 u102 102) u109 109),Z2613,Z2613⟩,⟨Z3609,Z7175,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3839,Z7383,(R u65 Z32 65)⟩,⟨(R u20 Z919 20),(R Z4671 u112 112),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨(R u100 Z1847 100),(R Z5323 u90 90),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2865,(R Z6255 u28 28),Z2865,Z2865⟩⟩,⟨⟨(R u7 Z312 7),(R (R Z4079 u78 78) u102 102),Z7598,(R u7 Z312 7)⟩,⟨(R u7 Z1141 7),Z4808,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2016 71),(R Z5435 u109 109),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),Z6836,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z500,(R Z4308 u90 90),Z7778,Z500⟩,⟨Z1373,(R (R Z4937 u78 78) u90 90),Z1373,Z1373⟩,⟨Z2412,(R Z5565 u109 109),Z2412,Z2412⟩,⟨Z3441,Z7017,Z3441,Z3441⟩⟩,⟨⟨(R u16 (R u7 Z710 7) 16),Z4463,(R u16 (R u7 Z710 7) 16),(R u16 (R u7 Z710 7) 16)⟩,⟨Z1586,(R Z5053 u78 78),Z1586,Z1586⟩,⟨Z2648,(R (R Z5790 u107 107) u109 109),Z2648,Z2648⟩,⟨Z3645,Z7218,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3878,(R Z7512 u28 28),(R u65 Z65 65)⟩,⟨(R u20 Z982 20),Z4708,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u100 Z1863 100),(R Z5346 u90 90),(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R (R u56 (R Z2904 u52 52) 56) u64 64),Z6677,(R (R u56 (R Z2904 u52 52) 56) u64 64),(R (R u56 (R Z2904 u52 52) 56) u64 64)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4113 u78 78),(R Z7632 u52 52),(R u71 Z330 71)⟩,⟨Z1182,Z4832,Z1182,Z1182⟩,⟨(R u57 Z2100 57),(R Z5475 u107 107),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3231,Z6878,Z3231,Z3231⟩⟩,⟨⟨(R Z544 u107 107),(R Z4343 u112 112),Z7822,(R Z544 u107 107)⟩,⟨Z1392,(R Z4961 u78 78),Z1392,Z1392⟩,⟨Z2459,(R Z5606 u102 102),Z2459,Z2459⟩,⟨Z3505,Z7055,Z3505,Z3505⟩⟩,⟨⟨(R u16 Z762 16),(R Z4548 u102 102),(R u16 Z762 16),(R u16 Z762 16)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5216,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u100 Z2700 100),(R Z5812 u107 107),(R u100 Z2700 100),(R u100 Z2700 100)⟩,⟨Z3716,Z7245,Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z141,(R Z3986 u90 90),Z7543,Z141⟩,⟨Z1056,(R Z4746 u78 78),Z1056,Z1056⟩,⟨Z1895,(R (R Z5386 u90 90) u107 107),Z1895,Z1895⟩,⟨(R u121 Z2955 121),Z6745,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4223 u109 109),Z7705,(R u71 Z363 71)⟩,⟨Z1235,(R Z4872 u107 107),Z1235,Z1235⟩,⟨Z2202,Z5497,Z2202,Z2202⟩,⟨Z3326,(R Z6899 u52 52),Z3326,Z3326⟩⟩,⟨⟨Z581,(R Z4379 u102 102),(R Z7848 u52 52),Z581⟩,⟨Z1464,(R Z4990 u78 78),Z1464,Z1464⟩,⟨(R u121 Z2548 121),(R Z5636 u112 112),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3564,(R Z7097 u28 28),Z3564,Z3564⟩⟩,⟨⟨(R u1 Z817 1),(R Z4615 u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1695 65),(R (R Z5261 u102 102) u112 112),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z5837 u109 109),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,⟨Z3759,Z7266,Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3823,(R Z7330 u52 52),(R u65 Z19 65)⟩,⟨(R u20 Z877 20),(R Z4647 u109 109),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1765,Z5306,Z1765,Z1765⟩,⟨(R u56 Z2830 56),Z6017,(R u56 Z2830 56),(R u56 Z2830 56)⟩⟩,⟨⟨Z268,(R Z4055 u78 78),Z7585,Z268⟩,⟨Z1108,(R Z4793 u90 90),Z1108,Z1108⟩,⟨(R u7 Z1986 7),(R Z5413 u90 90),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3034 57),Z6807,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4279 u90 90) u107 107),(R Z7751 u28 28),(R u65 Z431 65)⟩,⟨Z1355,Z4897,Z1355,Z1355⟩,⟨Z2313,(R Z5541 u102 102),Z2313,Z2313⟩,⟨Z3390,(R Z6949 u28 28),Z3390,Z3390⟩⟩,⟨⟨Z625,(R Z4435 u107 107),Z625,Z625⟩,⟨Z1563,(R (R Z5036 u78 78) u112 112),Z1563,Z1563⟩,⟨Z2633,(R (R Z5736 u102 102) u112 112),Z2633,Z2633⟩,⟨Z3614,(R Z7186 u52 52),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3860,Z7490,(R u1 Z36 1)⟩,⟨Z935,Z4678,Z935,Z935⟩,⟨(R u100 Z1851 100),(R (R Z5331 u90 90) u107 107),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R Z2872 u120 120),(R Z6363 u28 28),(R Z2872 u120 120),(R Z2872 u120 120)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4088 u78 78) u107 107),Z7604,(R u7 Z317 7)⟩,⟨(R u7 Z1148 7),(R Z4815 u102 102),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2022 71),Z5439,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R Z3118 u122 122) u128 128),(R Z6842 u28 28),(R (R Z3118 u122 122) u128 128),(R (R Z3118 u122 122) u128 128)⟩⟩,⟨⟨Z512,Z4315,Z7787,Z512⟩,⟨Z1377,(R (R (R Z4944 u78 78) u90 90) u109 109),Z1377,Z1377⟩,⟨Z2418,Z5573,Z2418,Z2418⟩,⟨Z3447,(R Z7036 u52 52),Z3447,Z3447⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4518 u102 102) u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1591,(R Z5195 u90 90),Z1591,Z1591⟩,⟨Z2655,(R (R Z5795 u107 107) u109 109),Z2655,Z2655⟩,⟨Z3661,Z7224,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3882,Z7517,(R u65 Z69 65)⟩,⟨(R (R (R u20 Z996 20) u28 28) u52 52),Z4719,(R (R (R u20 Z996 20) u28 28) u52 52),(R (R (R u20 Z996 20) u28 28) u52 52)⟩,⟨(R u100 Z1867 100),(R (R (R Z5364 u90 90) u102 102) u107 107),(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R u57 Z2937 57),Z6717,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨Z334,(R Z4118 u78 78),(R Z7649 u28 28),Z334⟩,⟨(R u20 Z1193 20),Z4837,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u110 (R u106 Z2167 106) 110),(R (R Z5481 u109 109) u112 112),(R u110 (R u106 Z2167 106) 110),(R u110 (R u106 Z2167 106) 110)⟩,⟨(R Z3235 u64 64),Z6887,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z548,Z4348,Z7827,Z548⟩,⟨Z1430,(R Z4966 u78 78),Z1430,Z1430⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z5620 u107 107),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3515,Z7060,Z3515,Z3515⟩⟩,⟨⟨(R u16 Z772 16),(R (R Z4594 u107 107) u112 112),(R u16 Z772 16),(R u16 Z772 16)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),(R Z5227 u109 109),(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨Z2729,(R (R Z5819 u109 109) u112 112),Z2729,Z2729⟩,⟨Z3729,(R Z7251 u28 28),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3994,(R Z7550 u52 52),(R u100 Z182 100)⟩,⟨Z1072,(R Z4768 u90 90),Z1072,Z1072⟩,⟨(R (R Z1921 u102 102) u109 109),(R (R Z5392 u90 90) u109 109),(R (R Z1921 u102 102) u109 109),(R (R Z1921 u102 102) u109 109)⟩,⟨(R u121 Z2962 121),Z6752,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z370 71),Z4232,Z7714,(R u71 Z370 71)⟩,⟨(R u57 Z1245 57),(R Z4877 u109 109),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2210,Z5504,Z2210,Z2210⟩,⟨Z3341,(R Z6907 u28 28),Z3341,Z3341⟩⟩,⟨⟨Z588,(R Z4390 u109 109),Z588,Z588⟩,⟨(R Z1472 u30 30),(R (R Z5007 u78 78) u102 102),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2560,Z5641,Z2560,Z2560⟩,⟨Z3572,(R Z7134 u28 28),Z3572,Z3572⟩⟩,⟨⟨(R u1 Z827 1),(R Z4620 u107 107),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u65 Z1703 65),(R Z5267 u102 102),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2771 u125 125),(R Z5842 u112 112),(R Z2771 u125 125),(R Z2771 u125 125)⟩,⟨Z3763,Z7278,Z3763,Z3763⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3783,Z7289,(R u1 Z4 1)⟩,⟨(R u65 Z849 65),(R Z4627 u109 109),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1731,(R (R Z5285 u109 109) u112 112),Z1731,Z1731⟩,⟨(R u62 (R u56 Z2783 56) 62),(R Z5852 u112 112),(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4016 u107 107),Z7563,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1079,Z4779,Z1079,Z1079⟩,⟨Z1928,(R (R Z5398 u90 90) u112 112),Z1928,Z1928⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6761,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4255 u90 90),Z7727,(R u1 Z398 1)⟩,⟨(R u121 Z1276 121),(R Z4883 u112 112),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2249,(R Z5513 u109 109),Z2249,Z2249⟩,⟨Z3359,Z6919,Z3359,Z3359⟩⟩,⟨⟨Z596,Z4400,Z596,Z596⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R (R Z5022 u78 78) u107 107) u112 112),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2590,Z5652,Z2590,Z2590⟩,⟨Z3589,Z7157,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3828,Z7349,(R u65 Z25 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z4656 u112 112),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1790 u36 36),(R Z5314 u90 90),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2836,Z6059,Z2836,Z2836⟩⟩,⟨⟨(R Z294 u78 78),(R Z4062 u78 78),(R Z7590 u28 28),(R Z294 u78 78)⟩,⟨(R (R Z1127 u94 94) u118 118),Z4799,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u7 Z1995 7),(R Z5423 u109 109),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z3057 121),(R Z6816 u52 52),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z457,(R (R Z4286 u90 90) u112 112),(R Z7760 u28 28),Z457⟩,⟨(R Z1364 u28 28),(R Z4924 u78 78),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2321,(R Z5557 u107 107),Z2321,Z2321⟩,⟨Z3417,Z6967,Z3417,Z3417⟩⟩,⟨⟨(R u16 Z653 16),(R Z4442 u112 112),(R u16 Z653 16),(R u16 Z653 16)⟩,⟨Z1578,(R Z5042 u78 78),Z1578,Z1578⟩,⟨Z2640,(R Z5742 u102 102),Z2640,Z2640⟩,⟨Z3632,Z7208,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3866,Z7496,(R u1 Z41 1)⟩,⟨(R Z966 u84 84),Z4691,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u100 Z1856 100),(R Z5336 u90 90),(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨Z2877,(R Z6493 u28 28),Z2877,Z2877⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4096 u78 78) u112 112),Z7615,(R u71 Z322 71)⟩,⟨(R u71 Z1165 71),Z4821,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u56 Z2046 56),(R Z5458 u102 102),(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6853,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z519,(R Z4334 u107 107),(R Z7796 u52 52),Z519⟩,⟨Z1385,(R Z4952 u78 78),Z1385,Z1385⟩,⟨Z2427,Z5582,Z2427,Z2427⟩,⟨Z3470,Z7042,Z3470,Z3470⟩⟩,⟨⟨(R u71 Z742 71),(R Z4530 u102 102),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1601,(R Z5202 u90 90),Z1601,Z1601⟩,⟨Z2661,(R Z5802 u107 107),Z2661,Z2661⟩,⟨Z3675,Z7237,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3895,(R Z7524 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1044,(R Z4736 u78 78),Z1044,Z1044⟩,⟨Z1873,(R (R Z5369 u90 90) u102 102),Z1873,Z1873⟩,⟨(R u57 Z2942 57),Z6731,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u16 (R u7 Z339 7) 16),Z4196,Z7684,(R u16 (R u7 Z339 7) 16)⟩,⟨Z1210,(R Z4855 u102 102),Z1210,Z1210⟩,⟨(R u110 (R u106 Z2180 106) 110),(R Z5488 u112 112),(R u110 (R u106 Z2180 106) 110),(R u110 (R u106 Z2180 106) 110)⟩,⟨(R (R Z3258 u125 125) u128 128),Z6892,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u16 Z559 16),Z4356,Z7833,(R u16 Z559 16)⟩,⟨(R (R Z1444 u84 84) u90 90),(R Z4977 u78 78),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u57 Z2518 57),(R Z5626 u109 109),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3524,Z7084,Z3524,Z3524⟩⟩,⟨⟨(R u16 Z778 16),(R Z4600 u107 107),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u1 Z1666 1),(R Z5238 u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2741,(R Z5826 u109 109),Z2741,Z2741⟩,⟨Z3738,(R Z7256 u28 28),Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3789,Z7308,(R u1 Z12 1)⟩,⟨(R u65 Z856 65),(R Z4635 u109 109),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u106 (R u100 Z1740 100) 106),(R Z5291 u109 109),(R u106 (R u100 Z1740 100) 106),(R u106 (R u100 Z1740 100) 106)⟩,⟨(R u62 Z2790 62),Z5858,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4023 u112 112),(R Z7576 u52 52),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1097 u30 30),(R Z4784 u90 90),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R Z1945 u46 46),(R Z5403 u90 90),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u57 Z3021 57),Z6795,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4260 u90 90),(R Z7736 u28 28),(R u65 Z418 65)⟩,⟨(R Z1282 u90 90),(R Z4888 u112 112),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R (R Z2266 u36 36) u42 42),Z5519,(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,⟨Z3378,Z6923,Z3378,Z3378⟩⟩,⟨⟨Z606,Z4408,Z606,Z606⟩,⟨(R Z1499 u125 125),(R (R Z5028 u78 78) u107 107),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2610 u122 122),(R (R Z5723 u102 102) u107 107),(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3595,Z7167,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3833,Z7378,(R u65 Z29 65)⟩,⟨(R Z915 u90 90),(R Z4666 u112 112),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z1817 u107 107),(R (R Z5320 u90 90) u112 112),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2862,Z6089,Z2862,Z2862⟩⟩,⟨⟨(R u7 Z305 7),(R Z4068 u78 78),(R Z7594 u28 28),(R u7 Z305 7)⟩,⟨(R u7 Z1135 7),(R Z4805 u109 109),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2010 71),Z5429,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R Z3092 u52 52) u64 64),(R Z6829 u28 28),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z4295 u90 90),(R Z7767 u28 28),(R (R Z487 u78 78) u90 90)⟩,⟨Z1369,(R Z4931 u78 78),Z1369,Z1369⟩,⟨Z2407,(R Z5561 u109 109),Z2407,Z2407⟩,⟨Z3427,(R Z6997 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4451,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1582,(R Z5049 u78 78),Z1582,Z1582⟩,⟨Z2645,(R Z5749 u102 102),Z2645,Z2645⟩,⟨Z3641,(R Z7213 u52 52),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3875,(R Z7502 u28 28),(R u65 Z62 65)⟩,⟨(R u20 Z971 20),Z4704,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u100 Z1860 100),(R (R Z5343 u90 90) u107 107),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R (R u56 (R Z2900 u52 52) 56) u64 64),(R (R Z6563 u28 28) u52 52),(R (R u56 (R Z2900 u52 52) 56) u64 64),(R (R u56 (R Z2900 u52 52) 56) u64 64)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4103 u78 78),(R Z7628 u52 52),(R u71 Z327 71)⟩,⟨(R u71 Z1172 71),(R Z4829 u107 107),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2095 57),(R Z5463 u102 102),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u62 Z3181 62),Z6866,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z540,(R Z4338 u109 109),Z7816,Z540⟩,⟨Z1389,(R (R Z4958 u78 78) u109 109),Z1389,Z1389⟩,⟨(R (R Z2451 u109 109) u112 112),(R Z5602 u102 102),(R (R Z2451 u109 109) u112 112),(R (R Z2451 u109 109) u112 112)⟩,⟨Z3498,Z7049,Z3498,Z3498⟩⟩,⟨⟨(R u71 Z749 71),(R Z4540 u102 102),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1605,(R Z5207 u90 90),Z1605,Z1605⟩,⟨Z2665,(R Z5807 u107 107),Z2665,Z2665⟩,⟨Z3691,Z7241,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3967,(R Z7528 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1051,(R (R Z4743 u78 78) u109 109),Z1051,Z1051⟩,⟨Z1879,(R (R (R Z5383 u90 90) u107 107) u112 112),Z1879,Z1879⟩,⟨(R u57 Z2946 57),Z6737,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u16 (R u7 Z343 7) 16),(R Z4212 u102 102),(R Z7693 u28 28),(R u16 (R u7 Z343 7) 16)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z4869 u107 107) u112 112),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2196,(R Z5493 u112 112),Z2196,Z2196⟩,⟨(R Z3263 u125 125),Z6896,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z575,Z4368,Z7843,Z575⟩,⟨Z1458,(R Z4985 u78 78),Z1458,Z1458⟩,⟨(R u121 Z2542 121),(R Z5631 u109 109),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3531,Z7091,Z3531,Z3531⟩⟩,⟨⟨(R u16 Z783 16),(R Z4607 u107 107),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u65 Z1689 65),Z5245,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2758,(R Z5831 u109 109),Z2758,Z2758⟩,⟨Z3756,Z7261,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3805,Z7316,(R u1 Z16 1)⟩,⟨(R u20 Z868 20),(R Z4643 u109 109),(R u20 Z868 20),(R u20 Z868 20)⟩,⟨(R u106 (R u100 Z1753 100) 106),Z5301,(R u106 (R u100 Z1753 100) 106),(R u106 (R u100 Z1753 100) 106)⟩,⟨(R u56 Z2827 56),Z5865,(R u56 Z2827 56),(R u56 Z2827 56)⟩⟩,⟨⟨Z265,Z4042,Z7581,Z265⟩,⟨(R Z1102 u30 30),(R (R Z4790 u90 90) u107 107),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1977,(R Z5408 u90 90),Z1977,Z1977⟩,⟨(R u57 Z3031 57),Z6803,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4271 u90 90) u102 102),(R Z7745 u28 28),(R u65 Z427 65)⟩,⟨(R (R Z1314 u28 28) u30 30),Z4893,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u106 Z2284 106),(R Z5536 u102 102),(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨Z3385,Z6928,Z3385,Z3385⟩⟩,⟨⟨Z620,Z4420,Z620,Z620⟩,⟨Z1557,(R (R Z5032 u78 78) u109 109),Z1557,Z1557⟩,⟨Z2625,(R (R Z5731 u102 102) u109 109),Z2625,Z2625⟩,⟨Z3610,(R Z7178 u28 28),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3854,Z7389,(R u65 Z33 65)⟩,⟨(R u20 Z921 20),(R Z4672 u112 112),(R u20 Z921 20),(R u20 Z921 20)⟩,⟨(R u100 Z1848 100),(R Z5325 u90 90),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2866,Z6281,Z2866,Z2866⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4080 u78 78) u102 102),Z7601,(R u7 Z314 7)⟩,⟨(R u7 Z1143 7),Z4809,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2018 71),(R Z5436 u112 112),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3105,(R Z6837 u52 52),Z3105,Z3105⟩⟩,⟨⟨Z503,(R Z4310 u90 90),Z7779,Z503⟩,⟨Z1374,(R (R Z4939 u78 78) u90 90),Z1374,Z1374⟩,⟨Z2413,(R Z5566 u112 112),Z2413,Z2413⟩,⟨Z3443,Z7028,Z3443,Z3443⟩⟩,⟨⟨(R u16 (R u7 Z713 7) 16),Z4464,(R u16 (R u7 Z713 7) 16),(R u16 (R u7 Z713 7) 16)⟩,⟨Z1588,(R Z5056 u78 78),Z1588,Z1588⟩,⟨Z2649,(R (R Z5791 u107 107) u109 109),Z2649,Z2649⟩,⟨Z3647,Z7220,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3879,Z7514,(R u65 Z66 65)⟩,⟨(R (R (R u20 Z992 20) u28 28) u52 52),Z4713,(R (R (R u20 Z992 20) u28 28) u52 52),(R (R (R u20 Z992 20) u28 28) u52 52)⟩,⟨(R u100 Z1864 100),(R Z5347 u90 90),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u57 Z2933 57),Z6705,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4114 u78 78),Z7639,(R u71 Z331 71)⟩,⟨Z1184,Z4833,Z1184,Z1184⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z5476 u107 107),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R Z3232 u64 64),Z6882,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z545 u107 107),(R Z4344 u112 112),Z7823,(R Z545 u107 107)⟩,⟨Z1393,(R Z4962 u78 78),Z1393,Z1393⟩,⟨(R u16 Z2461 16),(R Z5607 u102 102),(R u16 Z2461 16),(R u16 Z2461 16)⟩,⟨Z3508,Z7056,Z3508,Z3508⟩⟩,⟨⟨(R u16 Z765 16),(R Z4551 u102 102),(R u16 Z765 16),(R u16 Z765 16)⟩,⟨Z1637,Z5218,Z1637,Z1637⟩,⟨(R u100 Z2706 100),(R Z5816 u107 107),(R u100 Z2706 100),(R u100 Z2706 100)⟩,⟨Z3718,Z7247,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u20 Z155 20),(R Z3988 u90 90),Z7547,(R u20 Z155 20)⟩,⟨Z1058,(R Z4747 u78 78),Z1058,Z1058⟩,⟨Z1897,(R (R Z5388 u90 90) u107 107),Z1897,Z1897⟩,⟨(R u121 Z2956 121),Z6748,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4224 u109 109),Z7708,(R u71 Z364 71)⟩,⟨(R u57 Z1239 57),(R Z4874 u107 107),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2204,Z5498,Z2204,Z2204⟩,⟨Z3328,Z6900,Z3328,Z3328⟩⟩,⟨⟨Z582,(R Z4386 u107 107),(R Z7849 u52 52),Z582⟩,⟨(R Z1469 u30 30),(R (R (R Z5003 u78 78) u102 102) u107 107),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u121 Z2550 121),(R Z5637 u112 112),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3566,Z7103,Z3566,Z3566⟩⟩,⟨⟨(R u1 Z821 1),(R Z4616 u107 107),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u65 Z1698 65),(R Z5262 u102 102),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z5838 u112 112),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,⟨Z3760,Z7267,Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3824,Z7332,(R u65 Z20 65)⟩,⟨(R u20 Z879 20),(R Z4648 u109 109),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1779,Z5308,Z1779,Z1779⟩,⟨(R u56 Z2831 56),Z6029,(R u56 Z2831 56),(R u56 Z2831 56)⟩⟩,⟨⟨Z269,(R Z4056 u78 78),(R Z7586 u52 52),Z269⟩,⟨Z1114,(R Z4794 u90 90),Z1114,Z1114⟩,⟨(R u7 Z1987 7),(R Z5414 u90 90),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z3045 121),(R Z6808 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z436,(R (R Z4280 u90 90) u107 107),(R Z7753 u28 28),Z436⟩,⟨Z1358,Z4899,Z1358,Z1358⟩,⟨(R Z2316 u46 46),(R (R Z5551 u107 107) u109 109),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3405,Z6951,Z3405,Z3405⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R Z4437 u109 109),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨Z1566,(R (R Z5037 u78 78) u112 112),Z1566,Z1566⟩,⟨(R Z2634 u52 52),(R (R Z5737 u102 102) u112 112),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3615,Z7202,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3861,(R Z7491 u28 28),(R u1 Z37 1)⟩,⟨Z943,Z4679,Z943,Z943⟩,⟨(R u100 Z1852 100),(R (R Z5332 u90 90) u109 109),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R Z2873 u120 120),(R Z6395 u52 52),(R Z2873 u120 120),(R Z2873 u120 120)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4091 u78 78) u109 109),Z7608,(R u71 Z318 71)⟩,⟨(R u7 Z1149 7),(R Z4817 u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2023 71),Z5441,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z3119 u122 122) u128 128),(R Z6844 u28 28),(R (R Z3119 u122 122) u128 128),(R (R Z3119 u122 122) u128 128)⟩⟩,⟨⟨Z514,Z4316,Z7788,Z514⟩,⟨Z1378,(R (R (R Z4945 u78 78) u90 90) u112 112),Z1378,Z1378⟩,⟨Z2420,Z5575,Z2420,Z2420⟩,⟨Z3449,Z7037,Z3449,Z3449⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4523 u102 102) u109 109),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1592,(R (R Z5197 u90 90) u102 102),Z1592,Z1592⟩,⟨Z2656,(R (R Z5796 u107 107) u112 112),Z2656,Z2656⟩,⟨Z3663,(R Z7225 u52 52),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3883,Z7518,(R u65 Z71 65)⟩,⟨Z1023,Z4720,Z1023,Z1023⟩,⟨(R u100 Z1868 100),(R (R (R Z5365 u90 90) u102 102) u109 109),(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R u57 Z2938 57),Z6719,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4119 u78 78),(R (R Z7650 u28 28) u52 52),(R u7 Z335 7)⟩,⟨(R u56 (R u20 Z1195 20) 56),(R (R Z4850 u102 102) u107 107),(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨(R u110 (R u106 Z2169 106) 110),(R Z5482 u109 109),(R u110 (R u106 Z2169 106) 110),(R u110 (R u106 Z2169 106) 110)⟩,⟨Z3254,Z6888,Z3254,Z3254⟩⟩,⟨⟨(R u16 Z551 16),Z4350,Z7829,(R u16 Z551 16)⟩,⟨Z1439,(R (R Z4968 u78 78) u102 102),Z1439,Z1439⟩,⟨Z2507,(R Z5621 u107 107),Z2507,Z2507⟩,⟨Z3517,Z7061,Z3517,Z3517⟩⟩,⟨⟨(R u16 Z773 16),(R (R Z4595 u107 107) u112 112),(R u16 Z773 16),(R u16 Z773 16)⟩,⟨(R (R Z1657 u80 80) u128 128),Z5229,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨Z2731,(R (R Z5821 u109 109) u112 112),Z2731,Z2731⟩,⟨Z3732,(R Z7252 u28 28),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3996,Z7553,(R u100 Z185 100)⟩,⟨Z1073,Z4771,Z1073,Z1073⟩,⟨(R (R Z1922 u102 102) u109 109),(R (R Z5393 u90 90) u109 109),(R (R Z1922 u102 102) u109 109),(R (R Z1922 u102 102) u109 109)⟩,⟨(R u121 Z2963 121),Z6753,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z386 u80 80),Z4240,Z7715,(R Z386 u80 80)⟩,⟨(R u57 Z1248 57),(R Z4878 u109 109),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2212,Z5505,Z2212,Z2212⟩,⟨Z3351,Z6909,Z3351,Z3351⟩⟩,⟨⟨Z592,(R Z4391 u109 109),Z592,Z592⟩,⟨Z1473,(R (R Z5008 u78 78) u102 102),Z1473,Z1473⟩,⟨(R Z2581 u52 52),Z5642,(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3574,Z7144,Z3574,Z3574⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4621 u109 109) u112 112),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1704 65),(R (R Z5277 u107 107) u109 109),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u62 (R u56 Z2774 56) 62),(R Z5845 u112 112),(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,⟨Z3775,Z7283,Z3775,Z3775⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3784,Z7291,(R u1 Z5 1)⟩,⟨(R u65 Z851 65),(R Z4630 u109 109),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1734 u36 36) u42 42),(R Z5286 u109 109),(R (R Z1734 u36 36) u42 42),(R (R Z1734 u36 36) u42 42)⟩,⟨(R u62 (R u56 Z2786 56) 62),Z5853,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4018 u109 109),(R Z7564 u52 52),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1082,Z4780,Z1082,Z1082⟩,⟨Z1931,(R (R Z5399 u90 90) u112 112),Z1931,Z1931⟩,⟨Z3018,Z6765,Z3018,Z3018⟩⟩,⟨⟨(R u1 Z401 1),(R Z4256 u90 90),Z7729,(R u1 Z401 1)⟩,⟨(R u121 Z1277 121),(R Z4884 u112 112),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2252,(R Z5514 u112 112),Z2252,Z2252⟩,⟨Z3372,Z6920,Z3372,Z3372⟩⟩,⟨⟨(R Z597 u80 80),Z4402,(R Z597 u80 80),(R Z597 u80 80)⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R Z5023 u78 78) u107 107),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2602,(R (R Z5719 u102 102) u107 107),Z2602,Z2602⟩,⟨Z3591,Z7158,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3829,(R Z7359 u28 28),(R u65 Z26 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z4658 u112 112),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1791,(R (R Z5316 u90 90) u102 102),Z1791,Z1791⟩,⟨Z2838,Z6081,Z2838,Z2838⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),(R Z4063 u78 78),(R Z7591 u28 28),(R (R Z295 u78 78) u102 102)⟩,⟨(R (R Z1128 u94 94) u118 118),Z4800,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u7 Z1996 7),(R Z5424 u112 112),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z3059 121),Z6817,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z462 u42 42),(R (R Z4288 u90 90) u112 112),(R Z7762 u28 28),(R Z462 u42 42)⟩,⟨(R Z1365 u28 28),(R (R Z4926 u78 78) u102 102),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2401,(R Z5558 u107 107),Z2401,Z2401⟩,⟨Z3422,(R Z6972 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R u16 Z654 16),(R Z4443 u112 112),(R u16 Z654 16),(R u16 Z654 16)⟩,⟨Z1579,(R Z5043 u78 78),Z1579,Z1579⟩,⟨Z2642,(R Z5745 u102 102),Z2642,Z2642⟩,⟨Z3633,Z7210,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3868,Z7497,(R u1 Z42 1)⟩,⟨(R Z967 u84 84),Z4696,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u100 Z1857 100),(R Z5338 u90 90),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u56 Z2881 56),(R Z6495 u28 28),(R u56 Z2881 56),(R u56 Z2881 56)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4097 u78 78),Z7623,(R u71 Z324 71)⟩,⟨(R u71 Z1167 71),Z4824,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2052 u36 36),(R Z5459 u102 102),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6857,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z522,(R Z4335 u107 107),Z7798,Z522⟩,⟨Z1386,(R Z4953 u78 78),Z1386,Z1386⟩,⟨(R (R (R Z2448 u107 107) u109 109) u112 112),Z5583,(R (R (R Z2448 u107 107) u109 109) u112 112),(R (R (R Z2448 u107 107) u109 109) u112 112)⟩,⟨Z3471,(R Z7043 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R u71 Z745 71),(R Z4532 u102 102),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1602,(R Z5203 u90 90),Z1602,Z1602⟩,⟨Z2662,(R Z5803 u107 107),Z2662,Z2662⟩,⟨Z3677,(R Z7238 u28 28),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3939 u107 107),(R Z7525 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1046,(R Z4737 u78 78),Z1046,Z1046⟩,⟨Z1874,(R (R Z5371 u90 90) u102 102),Z1874,Z1874⟩,⟨(R u57 Z2943 57),Z6732,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u7 Z340 7),Z4199,(R Z7687 u52 52),(R u7 Z340 7)⟩,⟨Z1222,(R Z4857 u102 102),Z1222,Z1222⟩,⟨(R (R u106 Z2186 106) u122 122),(R Z5489 u112 112),(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,⟨(R (R Z3259 u125 125) u128 128),Z6893,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨Z561,Z4362,Z7837,Z561⟩,⟨(R Z1445 u84 84),(R Z4978 u78 78),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u121 Z2535 121),(R Z5627 u109 109),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3527,Z7087,Z3527,Z3527⟩⟩,⟨⟨(R u16 Z779 16),(R Z4602 u107 107),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨(R u1 Z1672 1),(R Z5239 u109 109),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2743,(R Z5827 u109 109),Z2743,Z2743⟩,⟨Z3739,Z7257,Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3792,Z7309,(R u1 Z13 1)⟩,⟨Z859,(R Z4636 u109 109),Z859,Z859⟩,⟨(R u100 Z1741 100),(R Z5292 u112 112),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R u62 Z2792 62),Z5859,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4026,Z7577,(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1098 u30 30),(R Z4785 u90 90),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R Z1948 u46 46),(R Z5404 u90 90),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u57 Z3022 57),(R Z6796 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4262 u90 90),(R Z7737 u28 28),(R u65 Z421 65)⟩,⟨(R (R Z1310 u28 28) u30 30),Z4889,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R Z2267 u36 36),(R (R Z5533 u102 102) u107 107),(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨Z3380,Z6924,Z3380,Z3380⟩⟩,⟨⟨Z609,Z4416,Z609,Z609⟩,⟨Z1553,(R (R (R Z5029 u78 78) u109 109) u112 112),Z1553,Z1553⟩,⟨(R (R Z2611 u118 118) u122 122),(R (R (R Z5725 u102 102) u109 109) u112 112),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,⟨Z3596,Z7169,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3835,Z7380,(R u65 Z30 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z4667 u112 112),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u100 Z1845 100),(R Z5321 u90 90),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2863,(R Z6195 u28 28),Z2863,Z2863⟩⟩,⟨⟨(R u7 Z306 7),(R Z4070 u78 78),(R (R Z7595 u28 28) u52 52),(R u7 Z306 7)⟩,⟨(R u7 Z1137 7),(R Z4806 u112 112),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2012 71),(R Z5432 u102 102),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z6832,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z493,(R Z4296 u90 90),(R (R Z7768 u28 28) u52 52),Z493⟩,⟨Z1370,(R Z4933 u78 78),Z1370,Z1370⟩,⟨Z2409,(R Z5562 u109 109),Z2409,Z2409⟩,⟨Z3428,(R Z6998 u28 28),Z3428,Z3428⟩⟩,⟨⟨Z705,Z4455,Z705,Z705⟩,⟨Z1583,(R Z5050 u78 78),Z1583,Z1583⟩,⟨Z2646,(R Z5752 u102 102),Z2646,Z2646⟩,⟨Z3642,Z7216,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3876,Z7503,(R u65 Z63 65)⟩,⟨(R u20 Z973 20),Z4706,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u100 Z1861 100),(R (R Z5344 u90 90) u109 109),(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨(R (R u56 Z2902 56) u64 64),Z6641,(R (R u56 Z2902 56) u64 64),(R (R u56 Z2902 56) u64 64)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4107 u78 78),(R Z7630 u52 52),(R u71 Z328 71)⟩,⟨(R u71 Z1174 71),(R Z4830 u109 109),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2097 57),(R (R Z5473 u107 107) u109 109),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),Z6869,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨(R Z541 u107 107),(R Z4340 u109 109),(R Z7817 u52 52),(R Z541 u107 107)⟩,⟨Z1390,(R (R Z4959 u78 78) u112 112),Z1390,Z1390⟩,⟨(R (R Z2452 u107 107) u112 112),(R Z5603 u102 102),(R (R Z2452 u107 107) u112 112),(R (R Z2452 u107 107) u112 112)⟩,⟨Z3501,Z7050,Z3501,Z3501⟩⟩,⟨⟨(R u71 Z751 71),(R Z4546 u102 102),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1606,(R Z5211 u102 102),Z1606,Z1606⟩,⟨Z2694,(R Z5809 u107 107),Z2694,Z2694⟩,⟨Z3692,Z7243,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3975 u78 78),(R Z7530 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1053,(R (R Z4744 u78 78) u112 112),Z1053,Z1053⟩,⟨Z1893,(R (R Z5384 u90 90) u107 107),Z1893,Z1893⟩,⟨(R u57 Z2947 57),(R Z6738 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4219 u107 107),Z7698,(R u7 Z344 7)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z4870 u107 107),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2198,Z5494,Z2198,Z2198⟩,⟨Z3319,Z6897,Z3319,Z3319⟩⟩,⟨⟨Z576,Z4370,Z7845,Z576⟩,⟨Z1459,(R Z4987 u78 78),Z1459,Z1459⟩,⟨(R u121 Z2544 121),(R Z5632 u112 112),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3534,Z7092,Z3534,Z3534⟩⟩,⟨⟨Z811,(R Z4608 u107 107),Z811,Z811⟩,⟨(R u65 Z1692 65),Z5246,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2761,(R Z5833 u109 109),Z2761,Z2761⟩,⟨Z3757,Z7262,Z3757,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3806,(R Z7322 u28 28),(R u1 Z17 1)⟩,⟨Z873,(R Z4644 u109 109),Z873,Z873⟩,⟨(R u100 Z1754 100),Z5302,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u56 Z2828 56),Z5868,(R u56 Z2828 56),(R u56 Z2828 56)⟩⟩,⟨⟨Z266,Z4044,Z7582,Z266⟩,⟨Z1103,(R (R Z4791 u90 90) u109 109),Z1103,Z1103⟩,⟨(R u7 Z1981 7),(R Z5410 u90 90),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3032 57),(R Z6804 u52 52),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4277 u90 90) u107 107),(R Z7749 u28 28),(R u65 Z428 65)⟩,⟨Z1341,Z4894,Z1341,Z1341⟩,⟨(R u100 Z2288 100),(R Z5538 u102 102),(R u100 Z2288 100),(R u100 Z2288 100)⟩,⟨Z3386,Z6947,Z3386,Z3386⟩⟩,⟨⟨Z621,(R Z4427 u102 102),Z621,Z621⟩,⟨Z1560,(R (R Z5034 u78 78) u109 109),Z1560,Z1560⟩,⟨Z2629,(R (R Z5732 u102 102) u112 112),Z2629,Z2629⟩,⟨Z3611,Z7179,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3858,Z7392,(R u65 Z34 65)⟩,⟨(R u20 Z924 20),Z4674,(R u20 Z924 20),(R u20 Z924 20)⟩,⟨(R u100 Z1849 100),(R Z5326 u90 90),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨Z2868,Z6357,Z2868,Z2868⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4086 u78 78) u107 107),Z7602,(R u7 Z315 7)⟩,⟨(R u7 Z1145 7),Z4811,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2019 71),Z5437,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3106,Z6838,Z3106,Z3106⟩⟩,⟨⟨Z506,(R Z4311 u90 90),(R Z7780 u52 52),Z506⟩,⟨Z1375,(R (R (R Z4941 u78 78) u90 90) u102 102),Z1375,Z1375⟩,⟨Z2415,(R Z5570 u112 112),Z2415,Z2415⟩,⟨Z3445,Z7031,Z3445,Z3445⟩⟩,⟨⟨(R u16 (R u7 Z714 7) 16),Z4466,(R u16 (R u7 Z714 7) 16),(R u16 (R u7 Z714 7) 16)⟩,⟨Z1589,(R Z5193 u90 90),Z1589,Z1589⟩,⟨Z2651,(R (R Z5792 u107 107) u109 109),Z2651,Z2651⟩,⟨Z3649,Z7222,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3880,Z7515,(R u65 Z67 65)⟩,⟨(R (R (R u20 Z994 20) u28 28) u52 52),Z4714,(R (R (R u20 Z994 20) u28 28) u52 52),(R (R (R u20 Z994 20) u28 28) u52 52)⟩,⟨(R u100 Z1865 100),(R Z5348 u90 90),(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨(R u57 Z2935 57),Z6713,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4115 u78 78),(R Z7646 u28 28),(R u71 Z332 71)⟩,⟨(R u56 (R u20 Z1189 20) 56),Z4834,(R u56 (R u20 Z1189 20) 56),(R u56 (R u20 Z1189 20) 56)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z5479 u107 107),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R Z3233 u64 64),Z6884,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z546,Z4346,Z7824,Z546⟩,⟨Z1426,(R Z4964 u78 78),Z1426,Z1426⟩,⟨(R u16 Z2463 16),(R (R Z5617 u107 107) u109 109),(R u16 Z2463 16),(R u16 Z2463 16)⟩,⟨Z3509,(R Z7058 u28 28),Z3509,Z3509⟩⟩,⟨⟨(R u16 Z770 16),(R (R Z4590 u107 107) u109 109),(R u16 Z770 16),(R u16 Z770 16)⟩,⟨(R (R Z1654 u94 94) u128 128),Z5220,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R (R Z2714 u84 84) u120 120),(R (R Z5817 u109 109) u112 112),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3719,(R Z7248 u28 28),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3990,Z7548,(R u20 Z158 20)⟩,⟨Z1067,(R Z4749 u78 78),Z1067,Z1067⟩,⟨Z1909,(R (R Z5389 u90 90) u107 107),Z1909,Z1909⟩,⟨(R u121 Z2957 121),Z6750,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4226 u112 112),Z7711,(R u71 Z366 71)⟩,⟨(R u57 Z1242 57),(R Z4875 u107 107),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2206,Z5501,Z2206,Z2206⟩,⟨Z3335,Z6901,Z3335,Z3335⟩⟩,⟨⟨Z586,(R Z4387 u107 107),Z7850,Z586⟩,⟨(R Z1470 u30 30),(R (R (R Z5004 u78 78) u102 102) u109 109),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u121 Z2551 121),Z5638,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3568,Z7104,Z3568,Z3568⟩⟩,⟨⟨(R u1 Z823 1),(R Z4618 u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1700 65),(R Z5264 u102 102),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z5839 u112 112),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,⟨Z3761,Z7273,Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3825,(R Z7333 u28 28),(R u65 Z21 65)⟩,⟨Z882,(R Z4650 u112 112),Z882,Z882⟩,⟨Z1782,Z5309,Z1782,Z1782⟩,⟨(R u56 Z2832 56),Z6031,(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨Z270,(R (R Z4058 u78 78) u90 90),Z7587,Z270⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z4795 u90 90),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u7 Z1990 7),(R Z5417 u90 90),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z3046 121),Z6811,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z440,(R (R Z4282 u90 90) u109 109),(R Z7756 u28 28),Z440⟩,⟨Z1359,Z4900,Z1359,Z1359⟩,⟨(R Z2318 u46 46),(R (R Z5552 u107 107) u112 112),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3412,Z6953,Z3412,Z3412⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R Z4438 u109 109),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨Z1569,(R (R Z5038 u78 78) u112 112),Z1569,Z1569⟩,⟨(R Z2635 u52 52),(R Z5738 u102 102),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3616,Z7203,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3862,Z7492,(R u1 Z38 1)⟩,⟨Z958,Z4686,Z958,Z958⟩,⟨(R u100 Z1853 100),(R (R Z5333 u90 90) u112 112),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R Z2874 u120 120),(R Z6409 u28 28),(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4092 u78 78) u109 109),Z7609,(R u71 Z319 71)⟩,⟨(R u71 Z1158 71),(R Z4818 u109 109),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2030,(R (R Z5455 u102 102) u107 107),Z2030,Z2030⟩,⟨(R (R Z3120 u122 122) u128 128),(R Z6845 u28 28),(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩,⟨⟨Z515,Z4318,Z7791,Z515⟩,⟨Z1379,(R (R Z4946 u78 78) u90 90),Z1379,Z1379⟩,⟨Z2423,Z5576,Z2423,Z2423⟩,⟨Z3456,Z7039,Z3456,Z3456⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4524 u102 102) u109 109),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1594,(R (R Z5199 u90 90) u107 107),Z1594,Z1594⟩,⟨Z2657,(R (R Z5797 u107 107) u112 112),Z2657,Z2657⟩,⟨Z3666,Z7227,Z3666,Z3666⟩⟩⟩,⟨⟨⟨Z87,Z3884,Z7519,Z87⟩,⟨Z1025,Z4730,Z1025,Z1025⟩,⟨(R u100 Z1869 100),(R (R (R Z5366 u90 90) u102 102) u112 112),(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨(R u57 Z2939 57),Z6723,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u16 (R u7 Z336 7) 16),(R Z4120 u78 78),Z7666,(R u16 (R u7 Z336 7) 16)⟩,⟨(R u56 Z1197 56),(R (R Z4852 u102 102) u112 112),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u106 Z2171 106),(R Z5484 u109 109),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3255,Z6889,Z3255,Z3255⟩⟩,⟨⟨(R u16 Z553 16),Z4352,(R Z7830 u52 52),(R u16 Z553 16)⟩,⟨(R (R Z1441 u84 84) u90 90),(R (R Z4970 u78 78) u107 107),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨(R u57 Z2509 57),(R Z5623 u107 107),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3519,Z7063,Z3519,Z3519⟩⟩,⟨⟨(R u16 Z774 16),(R (R Z4596 u107 107) u112 112),(R u16 Z774 16),(R u16 Z774 16)⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),Z5231,(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩,⟨Z2735,(R (R Z5822 u109 109) u112 112),Z2735,Z2735⟩,⟨Z3733,(R Z7253 u28 28),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3998,Z7554,(R Z188 u84 84)⟩,⟨Z1075,(R Z4773 u102 102),Z1075,Z1075⟩,⟨(R Z1923 u109 109),(R (R Z5395 u90 90) u109 109),(R Z1923 u109 109),(R Z1923 u109 109)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z6754 u28 28),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z387,Z4248,(R Z7716 u52 52),Z387⟩,⟨(R u57 Z1253 57),(R Z4879 u109 109),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2215,Z5508,Z2215,Z2215⟩,⟨Z3352,Z6911,Z3352,Z3352⟩⟩,⟨⟨(R Z593 u80 80),(R Z4394 u112 112),(R Z593 u80 80),(R Z593 u80 80)⟩,⟨Z1484,(R (R Z5010 u78 78) u102 102),Z1484,Z1484⟩,⟨(R Z2582 u52 52),Z5645,(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3575,Z7146,Z3575,Z3575⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4623 u109 109) u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1706,(R Z5279 u107 107),Z1706,Z1706⟩,⟨(R u62 Z2777 62),(R Z5846 u112 112),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3776,Z7284,Z3776,Z3776⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3786,(R Z7292 u52 52),(R u1 Z7 1)⟩,⟨(R u65 Z853 65),(R Z4631 u109 109),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1735 u36 36),(R Z5288 u109 109),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u62 (R u56 Z2787 56) 62),Z5855,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4020 u109 109),Z7567,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1086,Z4782,Z1086,Z1086⟩,⟨Z1936,(R (R Z5401 u90 90) u112 112),Z1936,Z1936⟩,⟨(R u57 Z3019 57),Z6776,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z410,(R Z4258 u90 90),Z7731,Z410⟩,⟨(R u121 Z1279 121),(R Z4885 u112 112),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2261,Z5515,Z2261,Z2261⟩,⟨Z3373,Z6921,Z3373,Z3373⟩⟩,⟨⟨(R Z598 u80 80),Z4403,(R Z598 u80 80),(R Z598 u80 80)⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R Z5024 u78 78) u107 107),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R (R Z2607 u118 118) u122 122),(R (R Z5720 u102 102) u107 107),(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩,⟨Z3593,Z7163,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3830,(R (R Z7360 u28 28) u52 52),(R u65 Z27 65)⟩,⟨(R Z913 u84 84),(R Z4659 u112 112),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u100 Z1792 100),(R (R Z5318 u90 90) u107 107),(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨Z2842,Z6083,Z2842,Z2842⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),(R Z4064 u78 78),(R Z7592 u28 28),(R (R Z297 u78 78) u102 102)⟩,⟨Z1129,(R Z4802 u102 102),Z1129,Z1129⟩,⟨(R u7 Z1997 7),Z5425,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z3069 u107 107),Z6818,(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨(R u106 Z470 106),(R Z4291 u90 90),(R Z7763 u28 28),(R u106 Z470 106)⟩,⟨(R Z1366 u28 28),(R (R Z4929 u78 78) u109 109),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2402,(R (R Z5559 u109 109) u112 112),Z2402,Z2402⟩,⟨Z3424,(R Z6982 u28 28),Z3424,Z3424⟩⟩,⟨⟨Z657,Z4447,Z657,Z657⟩,⟨Z1580,(R Z5045 u78 78),Z1580,Z1580⟩,⟨Z2643,(R Z5746 u102 102),Z2643,Z2643⟩,⟨Z3635,Z7211,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3873,(R Z7499 u52 52),(R u1 Z43 1)⟩,⟨(R Z968 u84 84),Z4702,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u100 Z1858 100),(R Z5339 u90 90),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R u56 Z2888 56),Z6521,(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4100 u78 78),Z7624,(R u71 Z325 71)⟩,⟨(R u71 Z1169 71),Z4825,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R (R Z2080 u102 102) u112 112) u120 120),(R Z5460 u102 102),(R (R (R Z2080 u102 102) u112 112) u120 120),(R (R (R Z2080 u102 102) u112 112) u120 120)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6858,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z525,(R Z4336 u107 107),Z7802,Z525⟩,⟨Z1387,(R (R Z4955 u78 78) u102 102),Z1387,Z1387⟩,⟨(R (R (R Z2449 u107 107) u109 109) u112 112),Z5586,(R (R (R Z2449 u107 107) u109 109) u112 112),(R (R (R Z2449 u107 107) u109 109) u112 112)⟩,⟨Z3472,Z7044,Z3472,Z3472⟩⟩,⟨⟨(R u71 Z746 71),(R Z4535 u102 102),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1603,(R Z5204 u90 90),Z1603,Z1603⟩,⟨Z2663,(R Z5805 u107 107),Z2663,Z2663⟩,⟨Z3689,Z7239,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3947 u112 112),(R Z7526 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1047,(R (R Z4740 u78 78) u102 102),Z1047,Z1047⟩,⟨Z1876,(R (R Z5372 u90 90) u102 102),Z1876,Z1876⟩,⟨(R u57 Z2944 57),Z6734,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u7 Z341 7),Z4200,(R Z7688 u28 28),(R u7 Z341 7)⟩,⟨(R Z1229 u84 84),(R Z4858 u102 102),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2191,(R Z5490 u112 112),Z2191,Z2191⟩,⟨(R (R Z3260 u125 125) u128 128),Z6894,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u16 Z564 16),Z4364,Z7841,(R u16 Z564 16)⟩,⟨(R (R Z1446 u84 84) u90 90),(R (R Z4982 u78 78) u107 107),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u121 Z2538 121),(R Z5628 u109 109),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3528,Z7088,Z3528,Z3528⟩⟩,⟨⟨(R u16 Z780 16),(R Z4603 u107 107),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u1 Z1675 1),(R Z5240 u112 112),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2744,(R Z5828 u109 109),Z2744,Z2744⟩,⟨Z3741,Z7258,Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3801,(R Z7310 u28 28),(R u1 Z14 1)⟩,⟨Z864,(R Z4641 u109 109),Z864,Z864⟩,⟨(R u106 Z1746 106),(R Z5294 u112 112),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2825,Z5862,Z2825,Z2825⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4030,(R Z7578 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1100 u30 30),(R Z4786 u90 90),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R Z1949 u46 46),(R Z5406 u90 90),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u57 Z3029 57),Z6799,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4263 u90 90),(R Z7738 u28 28),(R u65 Z422 65)⟩,⟨(R (R Z1311 u28 28) u30 30),Z4890,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u106 (R u100 Z2282 100) 106),(R (R Z5534 u102 102) u109 109),(R u106 (R u100 Z2282 100) 106),(R u106 (R u100 Z2282 100) 106)⟩,⟨Z3382,Z6925,Z3382,Z3382⟩⟩,⟨⟨Z615,Z4418,Z615,Z615⟩,⟨Z1554,(R (R Z5030 u78 78) u109 109),Z1554,Z1554⟩,⟨(R (R Z2612 u118 118) u122 122),(R (R Z5726 u102 102) u109 109),(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩,⟨Z3608,Z7174,Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3837,Z7382,(R u65 Z31 65)⟩,⟨Z917,(R Z4670 u112 112),Z917,Z917⟩,⟨(R u100 Z1846 100),(R Z5322 u90 90),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2864,Z6245,Z2864,Z2864⟩⟩,⟨⟨(R u7 Z309 7),(R Z4071 u78 78),(R Z7596 u28 28),(R u7 Z309 7)⟩,⟨(R u7 Z1139 7),Z4807,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2013 71),(R Z5434 u107 107),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R Z3094 u28 28) u64 64),Z6835,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z497,(R Z4306 u90 90),Z7775,Z497⟩,⟨Z1372,(R Z4935 u78 78),Z1372,Z1372⟩,⟨Z2411,(R Z5564 u109 109),Z2411,Z2411⟩,⟨Z3430,(R (R Z6999 u28 28) u52 52),Z3430,Z3430⟩⟩,⟨⟨(R u16 (R u7 Z707 7) 16),Z4462,(R u16 (R u7 Z707 7) 16),(R u16 (R u7 Z707 7) 16)⟩,⟨Z1584,(R Z5052 u78 78),Z1584,Z1584⟩,⟨Z2647,(R (R (R Z5789 u107 107) u109 109) u112 112),Z2647,Z2647⟩,⟨Z3644,(R Z7217 u28 28),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3877,Z7508,(R u65 Z64 65)⟩,⟨(R u20 Z976 20),Z4707,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u100 Z1862 100),(R (R Z5345 u90 90) u112 112),(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R (R u56 (R Z2903 u52 52) 56) u64 64),Z6661,(R (R u56 (R Z2903 u52 52) 56) u64 64),(R (R u56 (R Z2903 u52 52) 56) u64 64)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4108 u78 78),Z7631,(R u71 Z329 71)⟩,⟨(R u71 Z1175 71),(R Z4831 u112 112),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2099 57),(R (R Z5474 u107 107) u112 112),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3211,Z6875,Z3211,Z3211⟩⟩,⟨⟨(R Z543 u107 107),(R Z4342 u112 112),Z7818,(R Z543 u107 107)⟩,⟨Z1391,(R Z4960 u78 78),Z1391,Z1391⟩,⟨(R (R Z2453 u107 107) u109 109),(R Z5604 u102 102),(R (R Z2453 u107 107) u109 109),(R (R Z2453 u107 107) u109 109)⟩,⟨Z3503,Z7054,Z3503,Z3503⟩⟩,⟨⟨(R u16 Z761 16),(R Z4547 u102 102),(R u16 Z761 16),(R u16 Z761 16)⟩,⟨(R u16 Z1614 16),(R Z5214 u109 109),(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨(R u100 Z2695 100),(R Z5810 u107 107),(R u100 Z2695 100),(R u100 Z2695 100)⟩,⟨Z3696,Z7244,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z3976 u78 78),Z7536,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1054,(R Z4745 u78 78),Z1054,Z1054⟩,⟨Z1894,(R (R Z5385 u90 90) u107 107),Z1894,Z1894⟩,⟨(R u57 Z2948 57),Z6744,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4222 u109 109),Z7701,(R u71 Z361 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z4871 u107 107),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2200,Z5495,Z2200,Z2200⟩,⟨Z3321,Z6898,Z3321,Z3321⟩⟩,⟨⟨Z580,Z4371,Z7847,Z580⟩,⟨Z1461,(R Z4989 u78 78),Z1461,Z1461⟩,⟨(R u121 Z2547 121),(R Z5634 u112 112),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3563,Z7096,Z3563,Z3563⟩⟩,⟨⟨(R u1 Z814 1),(R Z4614 u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1694 65),(R (R Z5260 u102 102) u109 109),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2764,(R Z5834 u109 109),Z2764,Z2764⟩,⟨Z3758,Z7264,Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3822,Z7325,(R u1 Z18 1)⟩,⟨(R u20 Z875 20),(R Z4646 u109 109),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R u106 Z1758 106),Z5305,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u56 Z2829 56),Z5871,(R u56 Z2829 56),(R u56 Z2829 56)⟩⟩,⟨⟨Z267,Z4046,Z7584,Z267⟩,⟨Z1105,(R (R Z4792 u90 90) u112 112),Z1105,Z1105⟩,⟨(R u7 Z1984 7),(R Z5411 u90 90),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3033 57),Z6806,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4278 u90 90) u107 107),(R Z7750 u28 28),(R u65 Z430 65)⟩,⟨Z1352,Z4896,Z1352,Z1352⟩,⟨Z2310,(R Z5540 u102 102),Z2310,Z2310⟩,⟨Z3388,Z6948,Z3388,Z3388⟩⟩,⟨⟨Z623,(R Z4434 u107 107),Z623,Z623⟩,⟨Z1562,(R (R Z5035 u78 78) u109 109),Z1562,Z1562⟩,⟨Z2632,(R (R Z5734 u102 102) u112 112),Z2632,Z2632⟩,⟨Z3613,Z7183,Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z35,Z3859,Z7489,Z35⟩,⟨(R u20 Z926 20),Z4676,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u100 Z1850 100),(R (R Z5329 u90 90) u102 102),(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨Z2869,Z6359,Z2869,Z2869⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4087 u78 78) u107 107),(R Z7603 u52 52),(R u7 Z316 7)⟩,⟨(R u7 Z1146 7),Z4812,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2021 71),Z5438,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3117,(R Z6841 u28 28),Z3117,Z3117⟩⟩,⟨⟨Z509,Z4314,Z7781,Z509⟩,⟨Z1376,(R (R (R Z4943 u78 78) u90 90) u107 107),Z1376,Z1376⟩,⟨Z2417,(R Z5571 u112 112),Z2417,Z2417⟩,⟨Z3446,Z7035,Z3446,Z3446⟩⟩,⟨⟨(R u7 Z716 7),Z4467,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1590,(R Z5194 u90 90),Z1590,Z1590⟩,⟨Z2652,(R (R Z5794 u107 107) u109 109),Z2652,Z2652⟩,⟨Z3651,Z7223,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3881,Z7516,(R u65 Z68 65)⟩,⟨(R (R (R u20 Z995 20) u28 28) u52 52),Z4716,(R (R (R u20 Z995 20) u28 28) u52 52),(R (R (R u20 Z995 20) u28 28) u52 52)⟩,⟨(R u100 Z1866 100),(R Z5350 u90 90),(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R u57 Z2936 57),Z6715,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4116 u78 78),(R Z7648 u28 28),(R u71 Z333 71)⟩,⟨(R u56 Z1191 56),Z4836,(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u106 Z2164 106),(R Z5480 u107 107),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R Z3234 u64 64),Z6885,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u16 Z547 16),Z4347,Z7826,(R u16 Z547 16)⟩,⟨Z1427,(R Z4965 u78 78),Z1427,Z1427⟩,⟨(R u16 Z2472 16),(R Z5619 u107 107),(R u16 Z2472 16),(R u16 Z2472 16)⟩,⟨Z3512,Z7059,Z3512,Z3512⟩⟩,⟨⟨(R u16 Z771 16),(R (R Z4592 u107 107) u109 109),(R u16 Z771 16),(R u16 Z771 16)⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),(R Z5224 u102 102),(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,⟨Z2719,(R (R Z5818 u109 109) u112 112),Z2719,Z2719⟩,⟨Z3725,(R Z7250 u28 28),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3992,Z7549,(R Z163 u36 36)⟩,⟨Z1070,(R Z4750 u78 78),Z1070,Z1070⟩,⟨(R (R Z1919 u102 102) u109 109),(R (R (R Z5390 u90 90) u109 109) u112 112),(R (R Z1919 u102 102) u109 109),(R (R Z1919 u102 102) u109 109)⟩,⟨(R u121 Z2961 121),Z6751,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z367 71),Z4231,Z7713,(R u71 Z367 71)⟩,⟨(R u57 Z1244 57),(R (R Z4876 u109 109) u112 112),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2207,Z5502,Z2207,Z2207⟩,⟨Z3339,Z6906,Z3339,Z3339⟩⟩,⟨⟨Z587,(R Z4388 u107 107),(R Z7852 u52 52),Z587⟩,⟨(R Z1471 u30 30),(R (R Z5006 u78 78) u102 102),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2556,Z5639,Z2556,Z2556⟩,⟨Z3570,Z7124,Z3570,Z3570⟩⟩,⟨⟨(R u1 Z825 1),(R Z4619 u107 107),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u65 Z1701 65),(R Z5266 u102 102),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z5841 u112 112),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,⟨Z3762,Z7275,Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3826,Z7342,(R u65 Z22 65)⟩,⟨Z897,(R Z4654 u112 112),Z897,Z897⟩,⟨(R Z1787 u36 36),Z5312,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u56 Z2833 56),Z6049,(R u56 Z2833 56),(R u56 Z2833 56)⟩⟩,⟨⟨Z271,(R (R Z4059 u78 78) u90 90),(R Z7588 u28 28),Z271⟩,⟨(R Z1125 u118 118),(R Z4797 u90 90),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u7 Z1992 7),(R Z5420 u102 102),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z3048 121),Z6814,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z446,(R (R Z4284 u90 90) u109 109),(R (R Z7757 u28 28) u52 52),Z446⟩,⟨(R Z1362 u28 28),Z4903,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R Z2319 u46 46),(R Z5553 u107 107),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3413,Z6956,Z3413,Z3413⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z4439 u109 109),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1571,(R (R Z5040 u78 78) u112 112),Z1571,Z1571⟩,⟨(R Z2637 u52 52),(R Z5739 u102 102),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3619,Z7204,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3863,Z7493,(R u1 Z39 1)⟩,⟨Z961,Z4688,Z961,Z961⟩,⟨(R u100 Z1854 100),(R Z5334 u90 90),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R Z2875 u120 120),(R Z6411 u28 28),(R Z2875 u120 120),(R Z2875 u120 120)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4094 u78 78) u112 112),Z7613,(R u71 Z320 71)⟩,⟨(R u71 Z1161 71),(R Z4819 u112 112),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u56 Z2038 56),(R (R Z5456 u102 102) u109 109),(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R Z3121 u122 122),(R Z6847 u28 28),(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨Z517,Z4319,(R Z7792 u52 52),Z517⟩,⟨Z1381,(R (R Z4947 u78 78) u90 90),Z1381,Z1381⟩,⟨Z2425,Z5579,Z2425,Z2425⟩,⟨Z3458,Z7040,Z3458,Z3458⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4526 u102 102) u112 112),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1598,(R (R Z5200 u90 90) u109 109),Z1598,Z1598⟩,⟨Z2658,(R (R Z5798 u107 107) u112 112),Z2658,Z2658⟩,⟨Z3670,(R Z7228 u28 28),Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z88,Z3885,(R Z7520 u52 52),Z88⟩,⟨Z1028,(R Z4734 u78 78),Z1028,Z1028⟩,⟨(R u100 Z1870 100),(R (R Z5367 u90 90) u102 102),(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨(R u57 Z2940 57),Z6725,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4191 u90 90),Z7672,(R u7 Z337 7)⟩,⟨(R u56 (R u20 Z1200 20) 56),(R Z4853 u102 102),(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨(R u110 (R u106 Z2175 106) 110),(R Z5486 u109 109),(R u110 (R u106 Z2175 106) 110),(R u110 (R u106 Z2175 106) 110)⟩,⟨Z3256,Z6890,Z3256,Z3256⟩⟩,⟨⟨Z555,Z4354,Z7831,Z555⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z4971 u78 78) u109 109),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u57 Z2512 57),(R Z5624 u107 107),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3521,Z7064,Z3521,Z3521⟩⟩,⟨⟨(R u16 Z776 16),(R Z4598 u107 107),(R u16 Z776 16),(R u16 Z776 16)⟩,⟨Z1659,Z5233,Z1659,Z1659⟩,⟨Z2738,(R Z5823 u109 109),Z2738,Z2738⟩,⟨Z3735,(R Z7254 u28 28),Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z194,(R Z4006 u102 102),Z7558,Z194⟩,⟨Z1076,(R Z4777 u112 112),Z1076,Z1076⟩,⟨Z1925,(R (R Z5396 u90 90) u109 109),Z1925,Z1925⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6759,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u1 Z389 1),Z4251,Z7717,(R u1 Z389 1)⟩,⟨(R u57 Z1254 57),(R Z4881 u109 109),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2242,(R Z5510 u102 102),Z2242,Z2242⟩,⟨Z3353,Z6912,Z3353,Z3353⟩⟩,⟨⟨(R Z594 u80 80),(R Z4396 u112 112),(R Z594 u80 80),(R Z594 u80 80)⟩,⟨Z1487,(R (R Z5011 u78 78) u102 102),Z1487,Z1487⟩,⟨(R Z2584 u52 52),Z5646,(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3577,Z7147,Z3577,Z3577⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4624 u109 109) u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1712,(R Z5280 u107 107),Z1712,Z1712⟩,⟨(R u62 Z2780 62),(R Z5848 u112 112),(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3778,Z7286,Z3778,Z3778⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36498 ok36498)
