import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1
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
private def s25850 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1035922481624170540) (lf 57349) (lf 57349)) (node (lf 16040468655) (lf 954857684640104492) (lf 16040468655) (lf 16040468655)) (node (lf 117112149942421) (lf 6051225685288554807304) (lf 117112149942421) (lf 117112149942421)) (lf 140754603065566)) (node (node (lf 1155085) (lf 16643981336) (lf 1155085) (lf 1155085)) (node (lf 12685107373) (lf 1035953265466703924) (lf 12685107373) (lf 12685107373)) (node (lf 6241869901) (lf 7969786150348663422988) (lf 6241869901) (lf 6241869901)) (lf 3326247)) (node (node (lf 50031738740763) (lf 16643981352) (lf 50031738740763) (lf 50031738740763)) (node (lf 117111747322053) (lf 9371981940512506298464) (lf 117111747322053) (lf 117111747322053)) (node (lf 107598678076773038304280644) (lf 882806692772347936) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3178841)) (node (node (lf 10847144907794593103878) (lf 139652204838996) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 112713566560397) (lf 855777395943653418) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040911055) (lf 101166479114282) (lf 16040911055) (lf 16040911055)) (lf 102263909990424))) (node (node (node (lf 1597579) (lf 900822189384204346) (lf 1597579) (lf 1597579)) (node (lf 11879702701) (lf 8043699245025388494892) (lf 11879702701) (lf 11879702701)) (node (lf 1728711) (lf 6272640657369000624136) (lf 1728711) (lf 1728711)) (lf 3195139)) (node (node (lf 647215) (lf 109955995041816) (lf 647215) (lf 647215)) (node (lf 1144019871287689390) (lf 9150611983537613340730) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 12913153249393756454942) (lf 6051252713483388846100) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3244337)) (node (node (lf 35736342700049) (lf 13422362676) (lf 35736342700049) (lf 35736342700049)) (node (lf 12027628456416746422278) (lf 1103500665089097736) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 108203214782563847118798886) (lf 828753601907441700) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3539297)) (node (node (lf 10920940892388331913224) (lf 94561490010152) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 1827023) (lf 1071953476592713776) (lf 1827023) (lf 1827023)) (node (lf 679987) (lf 7969885249331675054128) (lf 679987) (lf 679987)) (lf 13422362635))) (node (node (node (lf 13221568645) (lf 1144024264971190283) (lf 13221568645) (lf 13221568645)) (node (lf 1387172460461703204) (lf 918836583665713204) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 12691900407449987383320) (lf 101164197412872) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 3244301)) (node (node (lf 9731940489) (lf 1035937872303685656) (lf 9731940489) (lf 9731940489)) (node (lf 9445602264933595480224) (lf 8486511190180933402696) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1585320401457348696) (lf 747678908983590932) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3277119)) (node (node (lf 11208532131) (lf 126456320278586) (lf 11208532131) (lf 11208532131)) (node (lf 57730333745221) (lf 1103500665894404116) (lf 57730333745221) (lf 57730333745221)) (node (lf 66527500738633) (lf 8781623046772594769956) (lf 66527500738633) (lf 66527500738633)) (lf 3482023)) (node (node (lf 24741897609229) (lf 981886979388424232) (lf 24741897609229) (lf 24741897609229)) (node (lf 15101173905) (lf 134702925938750) (lf 15101173905) (lf 15101173905)) (node (lf 8523817079) (lf 111063023288394) (lf 8523817079) (lf 8523817079)) (lf 15435874315))) (node (node (node (lf 79791760605869319544422404) (lf 1144039658134208523) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 34638576115739) (lf 954875276826345524) (lf 34638576115739) (lf 34638576115739)) (node (lf 104576584825608357357961242) (lf 7231790286609372577804) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3522841)) (node (node (lf 46732801122309) (lf 1117018059967332376) (lf 46732801122309) (lf 46732801122309)) (node (lf 46734143692867) (lf 9371927890719907987540) (lf 46734143692867) (lf 46734143692867)) (node (lf 6913040483) (lf 972858890352525332) (lf 6913040483) (lf 6913040483)) (lf 3227975)) (node (node (lf 55528894341157) (lf 125357748158536) (lf 55528894341157) (lf 55528894341157)) (node (lf 120410416455883) (lf 855774097408770084) (lf 120410416455883) (lf 120410416455883)) (node (lf 7315693613) (lf 7305766428382346068006) (lf 7315693613) (lf 7315693613)) (lf 3375485)) (node (node (lf 846771849111306380) (lf 1026937269984591912) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14698569923) (lf 5460866824533992112136) (lf 14698569923) (lf 14698569923)) (node (lf 1007709) (lf 909835983359918150) (lf 1007709) (lf 1007709)) (lf 116557561364520)))) (node (node (node (node (lf 548869) (lf 105562444922932) (lf 548869) (lf 548869)) (node (lf 12819226791) (lf 7379535393577343860780) (lf 12819226791) (lf 12819226791)) (node (lf 121510330671253) (lf 6493974564656153624584) (lf 121510330671253) (lf 121510330671253)) (lf 17249067257)) (node (node (lf 95117487743109) (lf 109955994943512) (lf 95117487743109) (lf 95117487743109)) (node (lf 69823350956091) (lf 1144050653250650164) (lf 69823350956091) (lf 69823350956091)) (node (lf 15101305051) (lf 101164465848332) (lf 15101305051) (lf 15101305051)) (lf 3162411)) (node (node (lf 12483518602) (lf 105564659515436) (lf 12483518602) (lf 12483518602)) (node (lf 125907571875973) (lf 9372063007504822370404) (lf 125907571875973) (lf 125907571875973)) (node (lf 107598678076773038304034852) (lf 999900283084193824) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3490139)) (node (node (lf 26940786663461) (lf 136354072559706) (lf 26940786663461) (lf 26940786663461)) (node (lf 14832738445) (lf 1071950178057830442) (lf 14832738445) (lf 14832738445)) (node (lf 1958065) (lf 7969885246033140170794) (lf 1958065) (lf 1958065)) (lf 1138728))) (node (node (node (lf 872488965) (lf 1008908580441292858) (lf 872488965) (lf 872488965)) (node (lf 11879686289) (lf 8265096202707324796972) (lf 11879686289) (lf 11879686289)) (node (lf 53332287332425) (lf 7305658325498614562824) (lf 53332287332425) (lf 53332287332425)) (lf 3318163)) (node (node (lf 1695889) (lf 123151745187864) (lf 1695889) (lf 1695889)) (node (lf 175926223028256) (lf 9150503900445091135552) (lf 175926223028256) (lf 175926223028256)) (node (lf 123710025195727) (lf 720657311219318804) (lf 123710025195727) (lf 123710025195727)) (lf 3424565)) (node (node (lf 10625756950164884619280) (lf 15033172020) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 12027736546106338197510) (lf 1103463281961631756) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 131407143526567) (lf 828759099465662500) (lf 131407143526567) (lf 131407143526567)) (lf 3457381)) (node (node (lf 10994466657705893576714) (lf 1008900880973791272) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 16040714443) (lf 111063023444042) (lf 16040714443) (lf 16040714443)) (node (lf 2007219) (lf 972874283515314224) (lf 2007219) (lf 2007219)) (lf 13691347020))) (node (node (node (lf 11074183301) (lf 1026937269984591883) (lf 11074183301) (lf 11074183301)) (node (lf 12819308723) (lf 900825483422728244) (lf 12819308723) (lf 12819308723)) (node (lf 15101272265) (lf 7969885227341442498568) (lf 15101272265) (lf 15101272265)) (lf 3162383)) (node (node (lf 10805715081) (lf 981896874993221656) (lf 10805715081) (lf 10805715081)) (node (lf 5033730115) (lf 9150620998433449492552) (lf 5033730115) (lf 5033730115)) (node (lf 15101321437) (lf 792714905257377812) (lf 15101321437) (lf 15101321437)) (lf 3408193)) (node (node (lf 11476983971) (lf 112163071557696) (lf 11476983971) (lf 11476983971)) (node (lf 12101532535098123517960) (lf 1103472079396962336) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 13282128667113555558440) (lf 7305703377987562766374) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3506547)) (node (node (lf 11068532857727317475340) (lf 918844280247222312) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1646737) (lf 1103503967650562116) (lf 1646737) (lf 1646737)) (node (lf 2039929) (lf 7453376422963449479230) (lf 2039929) (lf 2039929)) (lf 17046683655))) (node (node (node (lf 109960827576452) (lf 327704) (lf 109960827576452) (lf 109960827576452)) (node (lf 11585104751532957843482) (lf 1144026463994478644) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 122610379350171) (lf 8191020978444014092300) (lf 122610379350171) (lf 122610379350171)) (lf 3277083)) (node (node (lf 1220740) (lf 1144050653250650136) (lf 1220740) (lf 1220740)) (node (lf 55530505183301) (lf 8486529211176512684116) (lf 55530505183301) (lf 55530505183301)) (node (lf 15369789635) (lf 828753601236353050) (lf 15369789635) (lf 15369789635)) (lf 3424585)) (node (node (lf 125905692565637) (lf 116561923440716) (lf 125905692565637) (lf 125905692565637)) (node (lf 14698537163) (lf 1071946879522947108) (lf 14698537163) (lf 14698537163)) (node (lf 69826438291535) (lf 891803992664358950) (lf 69826438291535) (lf 69826438291535)) (lf 3473789)) (node (node (lf 3288719399) (lf 1008926169741606952) (lf 3288719399) (lf 3288719399)) (node (lf 51132995624981) (lf 828739306377019400) (lf 51132995624981) (lf 51132995624981)) (node (lf 2105565) (lf 999907975907491910) (lf 2105565) (lf 2105565)) (lf 126453166161960)))) (node (node (node (node (lf 286739) (lf 123154631229492) (lf 286739) (lf 286739)) (node (lf 35737416622125) (lf 9150449846254446313516) (lf 35737416622125) (lf 35737416622125)) (node (lf 9003002017000365523092) (lf 720650714149552136) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 2105593)) (node (node (lf 918813498284261508) (lf 94561490010136) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12953575611) (lf 9150449853951027707962) (lf 12953575611) (lf 12953575611)) (node (lf 15101305037) (lf 7969885229540465754124) (lf 15101305037) (lf 15101305037)) (lf 3309867)) (node (node (lf 4228128799) (lf 119858310889516) (lf 4228128799) (lf 4228128799)) (node (lf 125908377182341) (lf 1103469878763061256) (lf 125908377182341) (lf 125908377182341)) (node (lf 1099004218327990436) (lf 7305793446681575456800) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3277151)) (node (node (lf 57727649128487) (lf 136354475212896) (lf 57727649128487) (lf 57727649128487)) (node (lf 5302214727) (lf 1103486374122078256) (lf 5302214727) (lf 5302214727)) (node (lf 974947) (lf 8781623050071129653290) (lf 974947) (lf 974947)) (lf 425995))) (node (node (node (lf 1409392645) (lf 1116994971498381370) (lf 1409392645) (lf 1409392645)) (node (lf 3959857203) (lf 8412697176895033917484) (lf 3959857203) (lf 3959857203)) (node (lf 48933972287513) (lf 7453250292487068925960) (lf 48933972287513) (lf 48933972287513)) (lf 3178761)) (node (node (lf 113261375783050) (lf 139646432870424) (lf 113261375783050) (lf 113261375783050)) (node (lf 141300197744817) (lf 9371864833728054919240) (lf 141300197744817) (lf 141300197744817)) (node (lf 17114587355) (lf 7969732111551181389844) (lf 17114587355) (lf 17114587355)) (lf 3359035)) (node (node (lf 15033958561) (lf 17046683700) (lf 15033958561) (lf 15033958561)) (node (lf 1035941177416278210) (lf 134702523580428) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 127008761233574) (lf 972878685588357156) (lf 127008761233574) (lf 127008761233574)) (lf 3457383)) (node (node (lf 11611234467) (lf 109955995041832) (lf 11611234467) (lf 11611234467)) (node (lf 1695949) (lf 134705074077790) (lf 1695949) (lf 1695949)) (node (lf 134155586912434) (lf 972885284000301124) (lf 134155586912434) (lf 134155586912434)) (lf 14630469639))) (node (node (node (lf 73735) (lf 1008926172627337306) (lf 73735) (lf 73735)) (node (lf 1515687) (lf 1026926274868150324) (lf 1515687) (lf 1515687)) (node (lf 136904298930389) (lf 5682263784414951669772) (lf 136904298930389) (lf 136904298930389)) (lf 3293455)) (node (node (lf 1319057) (lf 1117009263874179096) (lf 1319057) (lf 1319057)) (node (lf 14161584323) (lf 9371927886321861476428) (lf 14161584323) (lf 14161584323)) (node (lf 15101321377) (lf 7231979442191768993812) (lf 15101321377) (lf 15101321377)) (lf 3547567)) (node (node (lf 15235113123) (lf 125357211287616) (lf 15235113123) (lf 15235113123)) (node (lf 13490512009) (lf 1103489671583268896) (lf 13490512009) (lf 13490512009)) (node (lf 16040878251) (lf 855785095410728998) (lf 16040878251) (lf 16040878251)) (lf 3408249)) (node (node (lf 95119232770189) (lf 1035937872303685672) (lf 95119232770189) (lf 95119232770189)) (node (lf 6107603027) (lf 1103503967784779846) (lf 6107603027) (lf 6107603027)) (node (lf 1693419988130267224) (lf 972881980096708670) (lf 1693419988130267224) (lf 1693419988130267224)) (lf 94567328481320))) (node (node (node (lf 106507) (lf 12885426200) (lf 106507) (lf 106507)) (node (lf 105015911276699) (lf 1035944469373550644) (lf 105015911276699) (lf 105015911276699)) (node (lf 999920078253867210) (lf 7969714092754625363980) (lf 999920078253867210) (lf 999920078253867210)) (lf 3244321)) (node (node (lf 14228299908) (lf 12885426216) (lf 14228299908) (lf 14228299908)) (node (lf 97926090784102505085681668) (lf 9372062998708729348180) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15504007331) (lf 7453376403172240179226) (lf 15504007331) (lf 15504007331)) (lf 3457357)) (node (node (lf 125355399856260) (lf 126457528238156) (lf 125355399856260) (lf 125355399856260)) (node (lf 42336231399437) (lf 134702523793446) (lf 42336231399437) (lf 42336231399437)) (node (lf 1958095) (lf 8781623047872106397734) (lf 1958095) (lf 1958095)) (lf 3383707)) (node (node (lf 4228243499) (lf 1117015860944044072) (lf 4228243499) (lf 4228243499)) (node (lf 51132995510293) (lf 6124985639985762959368) (lf 51132995510293) (lf 51132995510293)) (node (lf 1810621) (lf 8781623067663315697738) (lf 1810621) (lf 1810621)) (lf 94561490010123)))) (node (node (node (node (lf 1138821) (lf 136348770959412) (lf 1138821) (lf 1138821)) (node (lf 91880723694654925561987088) (lf 8486403088396713525292) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14967054535) (lf 828752500516749320) (lf 14967054535) (lf 14967054535)) (lf 2105537)) (node (node (lf 385041) (lf 1026915279751708696) (lf 385041) (lf 385041)) (node (lf 140200686117039) (lf 7822338323837052616762) (lf 140200686117039) (lf 140200686117039)) (node (lf 53332690034767) (lf 8781623033578455236620) (lf 53332690034767) (lf 53332690034767)) (lf 3457325)) (node (node (lf 6375858207) (lf 136350985551916) (lf 6375858207) (lf 6375858207)) (node (lf 8412670170696942895236) (lf 134702523547656) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 61029942616103) (lf 8781541979780278698016) (lf 61029942616103) (lf 61029942616103)) (lf 3408225)) (node (node (lf 57727112224777) (lf 139653278580836) (lf 57727112224777) (lf 57727112224777)) (node (lf 7449731143) (lf 909823890007081008) (lf 7449731143) (lf 7449731143)) (node (lf 1007699) (lf 101166881767472) (lf 1007699) (lf 1007699)) (lf 12483387450))) (node (node (node (lf 4630683653) (lf 1035933476740448320) (lf 4630683653) (lf 4630683653)) (node (lf 1532083) (lf 9371954890327439704108) (lf 1532083) (lf 1532083)) (node (lf 66526963769369) (lf 792708308187611144) (lf 66526963769369) (lf 66526963769369)) (lf 3293449)) (node (node (lf 3288473613) (lf 954873077803057176) (lf 3288473613) (lf 3288473613)) (node (lf 141300197695665) (lf 9150539933640156676168) (lf 141300197695665) (lf 141300197695665)) (node (lf 53332690051161) (lf 6272640663966070390804) (lf 53332690051161) (lf 53332690051161)) (lf 3522875)) (node (node (lf 2885984291) (lf 116560715481146) (lf 2885984291) (lf 2885984291)) (node (lf 40136939708425) (lf 1103472078591655956) (lf 40136939708425) (lf 40136939708425)) (node (lf 57731273498665) (lf 7969885242734605287460) (lf 57731273498665) (lf 57731273498665)) (lf 3162479)) (node (node (lf 6862972516324592599178) (lf 126450682724392) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 15101173961) (lf 1103490773108179006) (lf 15101173961) (lf 15101173961)) (node (lf 958517) (lf 909835988728627270) (lf 958517) (lf 958517)) (lf 15033171979))) (node (node (node (lf 40134926082057) (lf 1026943867054456843) (lf 40134926082057) (lf 40134926082057)) (node (lf 104465954128038) (lf 1026930672914726964) (lf 104465954128038) (lf 104465954128038)) (node (lf 1794139) (lf 6272559594774731063308) (lf 1794139) (lf 1794139)) (lf 3227925)) (node (node (lf 5570207763) (lf 1144034160575987736) (lf 5570207763) (lf 5570207763)) (node (lf 14161633475) (lf 9150611993433217990732) (lf 14161633475) (lf 14161633475)) (node (lf 15101272225) (lf 7453376399873705295892) (lf 15101272225) (lf 15101272225)) (lf 3260741)) (node (node (lf 55528894275619) (lf 112163608428616) (lf 55528894275619) (lf 55528894275619)) (node (lf 972888033719779464) (lf 134700912672800) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 15973761194) (lf 972878685722574886) (lf 15973761194) (lf 15973761194)) (lf 3506553)) (node (node (lf 103915460010125) (lf 1026932871938015272) (lf 103915460010125) (lf 103915460010125)) (node (lf 14698586323) (lf 1103503968992739416) (lf 14698586323) (lf 14698586323)) (node (lf 1040507) (lf 972885278631592004) (lf 1040507) (lf 1040507)) (lf 102263909990440))) (node (node (node (lf 1155211) (lf 14630469656) (lf 1155211) (lf 1155211)) (node (lf 855787295844221082) (lf 1144034160575987764) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 999919527894007962) (lf 828755799320117260) (lf 999919527894007962) (lf 999919527894007962)) (lf 3162407)) (node (node (lf 48930482233353) (lf 14630469672) (lf 48930482233353) (lf 48930482233353)) (node (lf 125907571876035) (lf 9371981937213971415130) (lf 125907571876035) (lf 125907571876035)) (node (lf 59930430971973) (lf 738678306798600224) (lf 59930430971973) (lf 59930430971973)) (lf 3424597)) (node (node (lf 56627600613411) (lf 123159530176596) (lf 56627600613411) (lf 56627600613411)) (node (lf 100344827939107644646129676) (lf 1071947979034574886) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16040911023) (lf 7969786166841337839658) (lf 16040911023) (lf 16040911023)) (lf 196615)) (node (node (lf 7449600047) (lf 1117019159478976552) (lf 7449600047) (lf 7449600047)) (node (lf 102762974726246480931749908) (lf 7010429355525432049672) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 14093884496544902529118) (lf 981879282806915083))))) (node (node (node (node (node (lf 90117) (lf 1144008871808172043) (lf 90117) (lf 90117)) (node (lf 11745452199) (lf 1008900880973856812) (lf 11745452199) (lf 11745452199)) (node (lf 121510599237829) (lf 6125012661583527231496) (lf 121510599237829) (lf 121510599237829)) (lf 140754603065534)) (node (node (lf 9887652990688889487364) (lf 17046683672) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 12953559213) (lf 1117018059967332404) (lf 12953559213) (lf 12953559213)) (node (lf 6510321749) (lf 792710507210866700) (lf 6510321749) (lf 6510321749)) (lf 3408169)) (node (node (lf 50031738707987) (lf 17046683688) (lf 50031738707987) (lf 50031738707987)) (node (lf 125907840344261) (lf 9372063005305799114848) (lf 125907840344261) (lf 125907840344261)) (node (lf 107598678076773038304280612) (lf 891813892027105312) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3277145)) (node (node (lf 15503515811) (lf 123159932829786) (lf 15503515811) (lf 15503515811)) (node (lf 121509793849485) (lf 1103489672254357546) (lf 121509793849485) (lf 121509793849485)) (node (lf 16040911023) (lf 7305766430581369323562) (lf 16040911023) (lf 16040911023)) (lf 125351036649483))) (node (node (node (lf 1597603) (lf 918836583665713163) (lf 1597603) (lf 1597603)) (node (lf 12953460911) (lf 8265060173910305767468) (lf 12953460911) (lf 12953460911)) (node (lf 1827015) (lf 6494001586253917896712) (lf 1827015) (lf 1827015)) (lf 3227907)) (node (node (lf 81605370723245044590002182) (lf 112155286732824) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1581121) (lf 9372062984415078187066) (lf 1581121) (lf 1581121)) (node (lf 12913288357932668928030) (lf 828750302298767380) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3309873)) (node (node (lf 53330676293657) (lf 13690830900) (lf 53330676293657) (lf 53330676293657)) (node (lf 98531217785703672605851654) (lf 1103503963624030216) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 108202919607636519910162470) (lf 747687705076613156) (lf 108202919607636519910162470) (lf 108202919607636519910162470)) (lf 3162467)) (node (node (lf 1400875) (lf 900814488306286632) (lf 1400875) (lf 1400875)) (node (lf 1958095) (lf 134702926594110) (lf 1958095) (lf 1958095)) (node (lf 111830139851395718072385586) (lf 891809490222497840) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 13422911560))) (node (node (node (lf 10000375941) (lf 981896874993221643) (lf 10000375941) (lf 10000375941)) (node (lf 1387172460461703188) (lf 981886979388424244) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 15101272277) (lf 7305793433487435923464) (lf 15101272277) (lf 15101272277)) (lf 3260685)) (node (node (lf 10805715085) (lf 1117002666804314136) (lf 10805715085) (lf 10805715085)) (node (lf 9445602263833815416992) (lf 9150593976835685220424) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 12986944728738600517664) (lf 7231889370199221420052) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3309887)) (node (node (lf 11476967587) (lf 136351925076026) (lf 11476967587) (lf 11476967587)) (node (lf 48933166948361) (lf 134700107366420) (lf 48933166948361) (lf 48933166948361)) (node (lf 66527500738601) (lf 6494019617145101828134) (lf 66527500738601) (lf 66527500738601)) (lf 3359091)) (node (node (lf 26941055082509) (lf 1026926274868150312) (lf 26941055082509) (lf 26941055082509)) (node (lf 1679505) (lf 1071961173174108222) (lf 1679505) (lf 1679505)) (node (lf 8121147495) (lf 118759604682840) (lf 8121147495) (lf 8121147495)) (lf 15436177510))) (node (node (node (lf 79791760605869320014209030) (lf 1144039659006836836) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 34638576050203) (lf 981896874993221684) (lf 34638576050203) (lf 34638576050203)) (node (lf 104576584825608357357895706) (lf 7305577262904345001996) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3162395)) (node (node (lf 10182836929063844724740) (lf 1144039658134208536) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 46734412128323) (lf 8412724220483030745172) (lf 46734412128323) (lf 46734412128323)) (node (lf 13060754226330580041762) (lf 8781623037976501747732) (lf 13060754226330580041762) (lf 13060754226330580041762)) (lf 3260743)) (node (node (lf 55528894275589) (lf 126457259802696) (lf 55528894275589) (lf 55528894275589)) (node (lf 13893214411) (lf 1103490771363348516) (lf 13893214411) (lf 13893214411)) (node (lf 7315497005) (lf 7969849215037097885734) (lf 7315497005) (lf 7315497005)) (lf 3391869)) (node (node (lf 846773498580074636) (lf 1035944469373550632) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1744981) (lf 5903588682303826657288) (lf 1744981) (lf 1744981)) (node (lf 893021) (lf 8781560015069509140550) (lf 893021) (lf 893021)) (lf 119852807553035)))) (node (node (node (node (lf 155655) (lf 116553870114827) (lf 155655) (lf 155655)) (node (lf 16040452263) (lf 7527109346167288709164) (lf 16040452263) (lf 16040452263)) (node (lf 9003002018649834406084) (lf 828750301493461000) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 2105599)) (node (node (lf 112711552868493) (lf 116553870016536) (lf 112711552868493) (lf 112711552868493)) (node (lf 69823350956079) (lf 7379562422871689527354) (lf 69823350956079) (lf 69823350956079)) (node (lf 14832853205) (lf 7305766414088694906892) (lf 14832853205) (lf 14832853205)) (lf 3195179)) (node (node (lf 14631002250) (lf 109962706092076) (lf 14631002250) (lf 14631002250)) (node (lf 125908377247941) (lf 9372063008604333998182) (lf 125908377247941) (lf 125908377247941)) (node (lf 125909316706469) (lf 101165808025632) (lf 125909316706469) (lf 125909316706469)) (lf 3539291)) (node (node (lf 22542605918217) (lf 139652607492186) (lf 22542605918217) (lf 22542605918217)) (node (lf 121509793800333) (lf 101166881873968) (lf 121509793800333) (lf 121509793800333)) (node (lf 2105521) (lf 8781541985277836836906) (lf 2105521) (lf 2105521)) (lf 11543085063))) (node (node (node (lf 1409359877) (lf 1026922976333217803) (lf 1409359877) (lf 1409359877)) (node (lf 12953460881) (lf 8412670155297269645356) (lf 12953460881) (lf 12953460881)) (node (lf 66526963769429) (lf 8191102041038283653128) (lf 66526963769429) (lf 66526963769429)) (lf 3449251)) (node (node (lf 1433739) (lf 125351036878872) (lf 1433739) (lf 1433739)) (node (lf 175926222913568) (lf 8486529200181396406336) (lf 175926222913568) (lf 175926222913568)) (node (lf 140202833862875) (lf 6493992585651732906004) (lf 140202833862875) (lf 140202833862875)) (lf 3473717)) (node (node (lf 87046201075363972919787536) (lf 15301640244) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 15503794375) (lf 1103472078054785036) (lf 15503794375) (lf 15503794375)) (node (lf 127008828350631) (lf 7969786163542802956324) (lf 127008828350631) (lf 127008828350631)) (lf 3506533)) (node (node (lf 10994520702000933650442) (lf 1026915279751708712) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 16040714439) (lf 118759604789336) (lf 16040714439) (lf 16040714439)) (node (lf 1859795) (lf 8781623053369664536624) (lf 1859795) (lf 1859795)) (lf 14227767303))) (node (node (node (lf 13221666949) (lf 1026937272601968724) (lf 13221666949) (lf 13221666949)) (node (lf 12416606375) (lf 918839882200645684) (lf 12416606375) (lf 12416606375)) (node (lf 16711950553) (lf 891787499989942280) (lf 16711950553) (lf 16711950553)) (lf 3211535)) (node (node (lf 11879456905) (lf 1008922871206674456) (lf 11879456905) (lf 11879456905)) (node (lf 5033746499) (lf 9371981927318366765128) (lf 5033746499) (lf 5033746499)) (node (lf 15101321433) (lf 855785094202769428) (lf 15101321433) (lf 15101321433)) (lf 3440961)) (node (node (lf 12013854883) (lf 116561118134336) (lf 12013854883) (lf 12013854883)) (node (lf 13490512069) (lf 1103478676466827296) (lf 13490512069) (lf 13490512069)) (node (lf 13282196222757367775272) (lf 7969786164642314584102) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3162487)) (node (node (lf 11068532859376786243596) (lf 954873077803057192) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1843345) (lf 134703328591940) (lf 1843345) (lf 1843345)) (node (lf 13872496543863466164312) (lf 891817186803892286) (lf 13872496543863466164312) (lf 13872496543863466164312)) (lf 17046683659))) (node (node (node (lf 13422895236) (lf 11543085080) (lf 13422895236) (lf 13422895236)) (node (lf 11585104749883086422042) (lf 981901273039798324) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 121510733373595) (lf 666609717644263436) (lf 121510733373595) (lf 121510733373595)) (lf 3293467)) (node (node (lf 14228299908) (lf 11543085096) (lf 14228299908) (lf 14228299908)) (node (lf 55531042054213) (lf 9150611997831264501844) (lf 55531042054213) (lf 55531042054213)) (node (lf 15369789603) (lf 891813891624452122) (lf 15369789603) (lf 15369789603)) (lf 3162443)) (node (node (lf 94569074278532) (lf 119860458373196) (lf 94569074278532) (lf 94569074278532)) (node (lf 14698504387) (lf 1103478676869480486) (lf 14698504387) (lf 14698504387)) (node (lf 1648378493358686254) (lf 8781541983078813581350) (lf 1648378493358686254) (lf 1648378493358686254)) (lf 3506557)) (node (node (lf 4228259887) (lf 1026940568519524392) (lf 4228259887) (lf 4228259887)) (node (lf 46734814781461) (lf 5682263782215928414216) (lf 46734814781461) (lf 46734814781461)) (node (lf 2105533) (lf 8781650087062056714310) (lf 2105533) (lf 2105533)) (lf 136348770959400)))) (node (node (node (node (lf 548883) (lf 125351036878859) (lf 548883) (lf 548883)) (node (lf 35737416622121) (lf 9371810775139363586092) (lf 35737416622121) (lf 35737416622121)) (node (lf 9003002018649834291348) (lf 6125057697579801018376) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 17249018081)) (node (node (lf 7527046280383705464964) (lf 900814488306286616) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 106115691405487) (lf 7527172404258653405242) (lf 106115691405487) (lf 106115691405487)) (node (lf 14832804045) (lf 8781541968785162420236) (lf 14832804045) (lf 14832804045)) (lf 3326251)) (node (node (lf 6375612447) (lf 123156845821996) (lf 6375612447) (lf 6375612447)) (node (lf 8412670172896167502018) (lf 1103472077786349576) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 134155788124324) (lf 882793494874718240) (lf 134155788124324) (lf 134155788124324)) (lf 3293535)) (node (node (lf 57727112241161) (lf 139653010145376) (lf 57727112241161) (lf 57727112241161)) (node (lf 6375989323) (lf 855780694478536752) (lf 6375989323) (lf 6375989323)) (node (lf 974931) (lf 891813893100847152) (lf 974931) (lf 974931)) (lf 1138740))) (node (node (node (lf 2483134469) (lf 1144016568389681163) (lf 2483134469) (lf 2483134469)) (node (lf 3557187619) (lf 9371927868729675431980) (lf 3557187619) (lf 3557187619)) (node (lf 66526426865689) (lf 8191120055436793167880) (lf 66526426865689) (lf 66526426865689)) (lf 3211529)) (node (node (lf 1187857) (lf 900822184887795736) (lf 1187857) (lf 1187857)) (node (lf 106115557171377) (lf 8265096218100487585864) (lf 106115557171377) (lf 106115557171377)) (node (lf 17114587343) (lf 8191093040436098662420) (lf 17114587343) (lf 17114587343)) (lf 3391803)) (node (node (lf 123158188531856) (lf 105565599039546) (lf 123158188531856) (lf 123158188531856)) (node (lf 1646665) (lf 1103490769752735756) (lf 1646665) (lf 1646665)) (node (lf 130857387475110) (lf 101166076461092) (lf 130857387475110) (lf 130857387475110)) (lf 3309929)) (node (node (lf 12550774955) (lf 116553870114856) (lf 12550774955) (lf 12550774955)) (node (lf 15101190345) (lf 16443179112) (lf 15101190345) (lf 15101190345)) (node (lf 991349) (lf 999906881764573252) (lf 991349) (lf 991349)) (lf 14630469643))) (node (node (node (lf 319495) (lf 1026940568519524363) (lf 319495) (lf 319495)) (node (lf 1564851) (lf 918844280247222324) (lf 1564851) (lf 1564851)) (node (lf 136903762026697) (lf 5903624713299868942348) (lf 136903762026697) (lf 136903762026697)) (lf 3326223)) (node (node (lf 1450129) (lf 1144030862041055256) (lf 1450129) (lf 1450129)) (node (lf 15235326147) (lf 8412724216084984234060) (lf 15235326147) (lf 15235326147)) (node (lf 15101305049) (lf 7969849205141493235732) (lf 15101305049) (lf 15101305049)) (lf 3178821)) (node (node (lf 8338730055520019054755) (lf 126456722931776) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14564270277) (lf 1103490771094913056) (lf 14564270277) (lf 14564270277)) (node (lf 16040681643) (lf 882806693175001126) (lf 16040681643) (lf 16040681643)) (lf 3424633)) (node (node (lf 103915728511141) (lf 1117002666804314152) (lf 103915728511141) (lf 103915728511141)) (node (lf 6107586627) (lf 134703462809670) (lf 6107586627) (lf 6107586627)) (node (lf 140754200461528) (lf 7969885260326791331908) (lf 140754200461528) (lf 140754200461528)) (lf 3489988619))) (node (node (node (lf 221195) (lf 13422362648) (lf 221195) (lf 221195)) (node (lf 105015911211163) (lf 1117009263874179124) (lf 105015911211163) (lf 105015911211163)) (node (lf 999920078253867162) (lf 7969732107153134878732) (lf 999920078253867162) (lf 999920078253867162)) (lf 3277089)) (node (node (lf 18143619751945) (lf 13422362664) (lf 18143619751945) (lf 18143619751945)) (node (lf 97926681079912863791333380) (lf 8486511200076538052698) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1859779) (lf 972862188887408666) (lf 1859779) (lf 1859779)) (lf 3490125)) (node (node (lf 1026915284114751620) (lf 136353133035596) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 59928551661581) (lf 101166210834470) (lf 59928551661581) (lf 59928551661581)) (node (lf 1958063) (lf 999890383721447462) (lf 1958063) (lf 1958063)) (lf 3408255)) (node (node (lf 7449468971) (lf 1035953265466703912) (lf 7449468971) (lf 7449468971)) (node (lf 102762974726248130400632900) (lf 6272559592575707807752) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 140753864720572) (lf 1071975465952804952) (lf 140753864720572) (lf 140753864720572)) (lf 837764092583575563)))) (node (node (node (node (lf 1335429) (lf 139646432870411) (lf 1335429) (lf 1335429)) (node (lf 11215841098488869093392) (lf 9150485875051465343020) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1827033) (lf 7010501413119470108680) (lf 1827033) (lf 1827033)) (lf 17248821441)) (node (node (lf 647185) (lf 1116987273641295896) (lf 647185) (lf 647185)) (node (lf 12819325103) (lf 8043699252721969889338) (lf 12819325103) (lf 12819325103)) (node (lf 69825498701915) (lf 6125012668180596998164) (lf 69825498701915) (lf 69825498701915)) (lf 3522861)) (node (node (lf 1318945) (lf 139649520484396) (lf 1318945) (lf 1318945)) (node (lf 8412670172895966150788) (lf 1103486371437723656) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 57731273252903) (lf 7969903254934091546656) (lf 57731273252903) (lf 57731273252903)) (lf 3440993)) (node (node (lf 57727649128457) (lf 136354877866086) (lf 57727649128457) (lf 57727649128457)) (node (lf 7449862223) (lf 1103500667773452336) (lf 7449862223) (lf 7449862223)) (node (lf 1007667) (lf 1071957878195994672) (lf 1007667) (lf 1007667)) (lf 12885426187))) (node (node (node (lf 9463472261) (lf 1116998270033264704) (lf 9463472261) (lf 9463472261)) (node (lf 1466531) (lf 9150611975841031946284) (lf 1466531) (lf 1466531)) (node (lf 66526426767385) (lf 855785093397463048) (lf 66526426767385) (lf 66526426767385)) (lf 3326217)) (node (node (lf 2214731785) (lf 981894675969933336) (lf 2214731785) (lf 2214731785)) (node (lf 141300197630113) (lf 9371900862525073948744) (lf 141300197630113) (lf 141300197630113)) (node (lf 53332690051105) (lf 6494001592850987663380) (lf 53332690051105) (lf 53332690051105)) (lf 3162431)) (node (node (lf 6644080675) (lf 119859250413626) (lf 6644080675) (lf 6644080675)) (node (lf 57730333745223) (lf 738671711003901972) (lf 57730333745223) (lf 57730333745223)) (node (lf 66527500755017) (lf 8781541981979301953572) (lf 66527500755017) (lf 66527500755017)) (lf 3285391)) (node (node (lf 1417261) (lf 136347495333928) (lf 1417261) (lf 1417261)) (node (lf 1679561) (lf 909831586588475454) (lf 1679561) (lf 1679561)) (node (lf 2040053) (lf 108864000032838) (lf 2040053) (lf 2040053)) (lf 15033524320))) (node (node (node (lf 79790579942186610048679940) (lf 1144037459110920203) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 16711688377) (lf 1035937872303685684) (lf 16711688377) (lf 16711688377)) (node (lf 52232909905947) (lf 6493920523659648335884) (lf 52232909905947) (lf 52232909905947)) (lf 3277077)) (node (node (lf 1220629) (lf 1026943867054456856) (lf 1220629) (lf 1220629)) (node (lf 15235375299) (lf 9371972922318135263308) (lf 15235375299) (lf 15235375299)) (node (lf 17248821409) (lf 7969885233938512265236) (lf 17248821409) (lf 17248821409)) (lf 3342661)) (node (node (lf 29140078370853) (lf 116561655005256) (lf 29140078370853) (lf 29140078370853)) (node (lf 1663051) (lf 1103475378200330276) (lf 1663051) (lf 1663051)) (node (lf 15973564586) (lf 999900283486847014) (lf 15973564586) (lf 15973564586)) (lf 3539321)) (node (node (lf 846773498580123812) (lf 1117004865827602472) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 14295916739) (lf 134704670769240) (lf 14295916739) (lf 14295916739)) (node (lf 1007707) (lf 8781623064364780814404) (lf 1007707) (lf 1007707)) (lf 105562444922920))) (node (node (node (lf 1269899) (lf 15033171992) (lf 1269899) (lf 1269899)) (node (lf 846779546229620890) (lf 1026943867054456884) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1810525) (lf 7453250294686092181516) (lf 1810525) (lf 1810525)) (lf 3227943)) (node (node (lf 1261056276323049492) (lf 15033172008) (lf 1261056276323049492) (lf 1261056276323049492)) (node (lf 117111747289283) (lf 8486529217773582450784) (lf 117111747289283) (lf 117111747289283)) (node (lf 59930430971941) (lf 828753601639006240) (lf 59930430971941) (lf 59930430971941)) (lf 3473749)) (node (node (lf 10846892702916925472774) (lf 125358553464916) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 13758980293) (lf 1103478677137915946) (lf 13758980293) (lf 13758980293)) (node (lf 17114718415) (lf 792726999885283370) (lf 17114718415) (lf 17114718415)) (lf 196619)) (node (node (lf 11879702699) (lf 1144050653250650152) (lf 11879702699) (lf 11879702699)) (node (lf 102762974726248130400518164) (lf 7231790284410349322248) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 14093884496544902529086) (lf 1008900880973791243))))) (node (node (node (node (node (lf 155653) (lf 102258474123275) (lf 155653) (lf 155653)) (node (lf 12819226795) (lf 1116987273641361452) (lf 12819226795) (lf 12819226795)) (node (lf 121510599237781) (lf 6272586614173472079880) (lf 121510599237781) (lf 121510599237781)) (lf 140754602934462)) (node (node (lf 9887797105876965343236) (lf 94560953106456) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 105565801365676) (lf 1144039658134208564) (lf 105565801365676) (lf 105565801365676)) (node (lf 6510321741) (lf 891813890684928012) (lf 6510321741) (lf 6510321741)) (lf 3457321)) (node (node (lf 10404224882845061103626) (lf 11543150636) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 125908377215173) (lf 9150621013826612281444) (lf 125908377215173) (lf 125908377215173)) (node (lf 107598678058756990325784612) (lf 909828290536620064) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3391835)) (node (node (lf 15503581351) (lf 125358956118106) (lf 15503581351) (lf 15503581351)) (node (lf 14832738501) (lf 1103490771766001706) (lf 14832738501) (lf 14832738501)) (node (lf 17114718415) (lf 7969876238833885413418) (lf 17114718415) (lf 17114718415)) (lf 139646432641035))) (node (node (node (lf 106663500660868) (lf 954865381221548043) (lf 106663500660868) (lf 106663500660868)) (node (lf 106114751766673) (lf 9150503889449974857772) (lf 106114751766673) (lf 106114751766673)) (node (lf 122060287918278) (lf 828753600028393480) (lf 122060287918278) (lf 122060287918278)) (lf 3260675)) (node (node (lf 1187979) (lf 116553870114840) (lf 1187979) (lf 1187979)) (node (lf 35738356162593) (lf 8486403099391829803072) (lf 35738356162593) (lf 35738356162593)) (node (lf 12913288357382577569822) (lf 7231844334202947633172) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3375413)) (node (node (lf 53330676293649) (lf 14227767348) (lf 53330676293649) (lf 53330676293649)) (node (lf 12027736542807803314182) (lf 134699302060040) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 108203214782563847118569510) (lf 7969759141945038684196) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3391845)) (node (node (lf 32438747504683) (lf 918828887084204072) (lf 32438747504683) (lf 32438747504683)) (node (lf 13893198023) (lf 134703329247300) (lf 13893198023) (lf 13893198023)) (node (lf 2007267) (lf 8781541988576371720240) (lf 2007267) (lf 2007267)) (lf 13690830855))) (node (node (node (lf 11074117765) (lf 1026932871938015243) (lf 11074117765) (lf 11074117765)) (node (lf 11363716796102272647188) (lf 1008908577555300404) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 14564368585) (lf 7969876220142187741192) (lf 14564368585) (lf 14564368585)) (lf 3293453)) (node (node (lf 11879456909) (lf 1144024264971190296) (lf 11879456909) (lf 11879456909)) (node (lf 1597507) (lf 8486529204579442917448) (lf 1597507) (lf 1597507)) (node (lf 1585320401457348640) (lf 7231916391796985692180) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3350935)) (node (node (lf 12013838499) (lf 139650460008506) (lf 12013838499) (lf 12013838499)) (node (lf 57729259970569) (lf 909811795379175450) (lf 57729259970569) (lf 57729259970569)) (node (lf 57731139051561) (lf 828755801064947750) (lf 57731139051561) (lf 57731139051561)) (lf 3391859)) (node (node (lf 11068262641749675245580) (lf 1035933474257109032) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1843401) (lf 1103490773510832196) (lf 1843401) (lf 1843401)) (node (lf 8523800679) (lf 1071975470918910040) (lf 8523800679) (lf 8523800679)) (lf 16643981323))) (node (node (node (lf 9664798852) (lf 1117019160754192486) (lf 9664798852) (lf 9664798852)) (node (lf 11585104751532957909034) (lf 1008918473160097844) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 104576584816600607743361050) (lf 7453151215494289850380) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3195163)) (node (node (lf 10182981044251920580612) (lf 1117019159478976536) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 55531042021443) (lf 8486511196778003169364) (lf 55531042021443) (lf 55531042021443)) (node (lf 15504023779) (lf 6125039693076896153626) (lf 15504023779) (lf 15504023779)) (lf 3293511)) (node (node (lf 88255274414891845003001860) (lf 136352864600136) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13758980291) (lf 1103500666968145956) (lf 13758980291) (lf 13758980291)) (node (lf 1639370194458083372) (lf 855775195645329446) (lf 1639370194458083372) (lf 1639370194458083372)) (lf 3416479)) (node (node (lf 1433647) (lf 1117009263874179112) (lf 1433647) (lf 1433647)) (node (lf 48933972369429) (lf 6124949611188743929864) (lf 48933972369429) (lf 48933972369429)) (node (lf 1711434936395595868) (lf 972886378143219782) (lf 1711434936395595868) (lf 1711434936395595868)) (lf 123151745089547)))) (node (node (node (node (lf 286731) (lf 119852807651339) (lf 286731) (lf 286731)) (node (lf 16040583343) (lf 8043618180232095678508) (lf 16040583343) (lf 16040583343)) (node (lf 9003002018649834406036) (lf 7231844327605877866504) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 17249067233)) (node (node (lf 112711552835717) (lf 123151745089560) (lf 112711552835717) (lf 112711552835717)) (node (lf 69823350956063) (lf 7527136375461634375738) (lf 69823350956063) (lf 69823350956063)) (node (lf 14832853197) (lf 7969849200743446724620) (lf 14832853197) (lf 14832853197)) (lf 3244331)) (node (node (lf 119859250946186) (lf 112161729380396) (lf 119859250946186) (lf 119859250946186)) (node (lf 117111747289221) (lf 1103458883646619656) (lf 117111747289221) (lf 117111747289221)) (node (lf 134155788370116) (lf 1071957877122252832) (lf 134155788370116) (lf 134155788370116)) (lf 3162463)) (node (node (lf 57727112241189) (lf 125359358771296) (lf 57727112241189) (lf 57727112241189)) (node (lf 990904631520952460) (lf 134702523875376) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 17181819056) (lf 7969903260431649685546) (lf 17181819056) (lf 17181819056)) (lf 11543085067))) (node (node (node (lf 2483101701) (lf 1026922978950807610) (lf 2483101701) (lf 2483101701)) (node (lf 864788446912544912) (lf 9150539918246993887276) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 53332287332377) (lf 747672311913824264) (lf 53332287332377) (lf 53332287332377)) (lf 3514795)) (node (node (lf 1695883) (lf 126450682724376) (lf 1695883) (lf 1695883)) (node (lf 106115691421873) (lf 9150611986836148224064) (lf 106115691421873) (lf 106115691421873)) (node (lf 17114603743) (lf 7010501419716539875348) (lf 17114603743) (lf 17114603743)) (lf 3506485)) (node (node (lf 12886220944) (lf 15435874356) (lf 12886220944) (lf 12886220944)) (node (lf 15503777987) (lf 1103475376589717516) (lf 15503777987) (lf 15503777987)) (node (lf 130857387704518) (lf 792723701350400036) (lf 130857387704518) (lf 130857387704518)) (lf 3539301)) (node (node (lf 102816082665643) (lf 1116987273641295912) (lf 102816082665643) (lf 102816082665643)) (node (lf 16040845519) (lf 134704671424600) (lf 16040845519) (lf 16040845519)) (node (lf 1859763) (lf 882809992917844030) (lf 1859763) (lf 1859763)) (lf 14227767307))) (node (node (node (lf 13221798021) (lf 1117009265149542484) (lf 13221798021) (lf 13221798021)) (node (lf 1515699) (lf 954868679756480564) (lf 1515699) (lf 1515699)) (node (lf 16711885001) (lf 7969903241739952013320) (lf 16711885001) (lf 16711885001)) (lf 3244303)) (node (node (lf 1187977) (lf 1026937269984591896) (lf 1187977) (lf 1187977)) (node (lf 13356277955) (lf 8412670172889455689804) (lf 13356277955) (lf 13356277955)) (node (lf 123710025179297) (lf 972878684514615316) (lf 123710025179297) (lf 123710025179297)) (lf 3506497)) (node (node (lf 15235080355) (lf 119859653066816) (lf 15235080355) (lf 15235080355)) (node (lf 110514274869385) (lf 134702523744288) (lf 110514274869385) (lf 110514274869385)) (node (lf 13282196222757233557544) (lf 792724800862027814) (lf 13282196222757233557544) (lf 13282196222757233557544)) (lf 3252619)) (node (node (lf 97318390292645) (lf 1008916274136809512) (lf 97318390292645) (lf 97318390292645)) (node (lf 1008919579920498832) (lf 1103492972668338246) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 1693419988264583272) (lf 8781541996272953114686) (lf 1693419988264583272) (lf 1693419988264583272)) (lf 17046790270))) (node (node (node (lf 13422952585) (lf 426008) (lf 13422952585) (lf 13422952585)) (node (lf 103916399648939) (lf 1008922871206674484) (lf 103916399648939) (lf 103916399648939)) (node (lf 122610245066955) (lf 8781316788803793485836) (lf 122610245066955) (lf 122610245066955)) (lf 3178785)) (node (node (lf 1736853) (lf 426024) (lf 1736853) (lf 1736853)) (node (lf 55531042086981) (lf 9371972926716181774420) (lf 55531042086981) (lf 55531042086981)) (node (lf 1892579) (lf 972878684917268506) (lf 1892579) (lf 1892579)) (lf 3195211)) (node (node (lf 125355869642914) (lf 123158993305676) (lf 125355869642914) (lf 125355869642914)) (node (lf 8043708269824413548682) (lf 792724802137096230) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1958119) (lf 7969903258232626429990) (lf 1958119) (lf 1958119)) (lf 3539325)) (node (node (lf 7449485359) (lf 1144034160575987752) (lf 7449485359) (lf 7449485359)) (node (lf 51133264076821) (lf 5903624711100845686792) (lf 51133264076821) (lf 51133264076821)) (node (lf 2007261) (lf 1071965570348154950) (lf 2007261) (lf 2007261)) (lf 139646432772107)))) (node (node (node (node (lf 548899) (lf 125353654517812) (lf 548899) (lf 548899)) (node (lf 35737416605737) (lf 7822320301741961707564) (lf 35737416605737) (lf 35737416605737)) (node (lf 14564352199) (lf 6272631650169745866760) (lf 14564352199) (lf 14564352199)) (lf 17249018049)) (node (node (lf 918828891648401546) (lf 954857684640038936) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 12953575599) (lf 8486403096093294919738) (lf 12953575599) (lf 12953575599)) (node (lf 1008927827197329612) (lf 7969903243938975268876) (lf 1008927827197329612) (lf 1008927827197329612)) (lf 3391789)) (node (node (lf 4228112411) (lf 125355869110316) (lf 4228112411) (lf 4228112411)) (node (lf 7822338331541218279556) (lf 1103473177297993736) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892455) (lf 7453376406470775062560) (lf 1892455) (lf 1892455)) (lf 3318163)) (node (node (lf 26940786647049) (lf 126459138850916) (lf 26940786647049) (lf 26940786647049)) (node (lf 7449731147) (lf 1103489672657010736) (lf 7449731147) (lf 7449731147)) (node (lf 974899) (lf 909828291610361904) (lf 974899) (lf 974899)) (lf 12482723847))) (node (node (node (lf 4630618117) (lf 1144016569262653498) (lf 4630618117) (lf 4630618117)) (node (lf 3557187603) (lf 8412724198492798189612) (lf 3557187603) (lf 3557187603)) (node (lf 66526963769417) (lf 828759097586614280) (lf 66526963769417) (lf 66526963769417)) (lf 3227913)) (node (node (lf 1140957193) (lf 954865381221548056) (lf 1140957193) (lf 1140957193)) (node (lf 106115557105825) (lf 8412670170690432434248) (lf 106115557105825) (lf 106115557105825)) (node (lf 1144037465621479630) (lf 738671709728833556) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 3440955)) (node (node (lf 123158188531856) (lf 109963645616186) (lf 123158188531856) (lf 123158188531856)) (node (lf 48933166964805) (lf 1103500665357533196) (lf 48933166964805) (lf 48933166964805)) (node (lf 66527500755045) (lf 7305766427282834440228) (lf 66527500755045) (lf 66527500755045)) (lf 3342697)) (node (node (lf 12550791339) (lf 123151745187880) (lf 12550791339) (lf 12550791339)) (node (lf 1695945) (lf 130854232744046) (lf 1695945) (lf 1695945)) (node (lf 958565) (lf 107764488405060) (lf 958565) (lf 958565)) (lf 14630871130))) (node (node (node (lf 581639) (lf 1117012563684425818) (lf 581639) (lf 581639)) (node (lf 1466535) (lf 954873077803057204) (lf 1466535) (lf 1466535)) (node (lf 136904298930377) (lf 6051198665889813790732) (lf 136904298930377) (lf 136904298930377)) (lf 3178773)) (node (node (lf 1812111379) (lf 1008926169741606936) (lf 1812111379) (lf 1812111379)) (node (lf 13624729795) (lf 9150593979034708475980) (lf 13624729795) (lf 13624729795)) (node (lf 15101304993) (lf 7969876226739257507860) (lf 15101304993) (lf 15101304993)) (lf 3195205)) (node (node (lf 1351717) (lf 136352327729216) (lf 1351717) (lf 1351717)) (node (lf 13490495625) (lf 1103500666699710496) (lf 13490495625) (lf 13490495625)) (node (lf 15235375275) (lf 891813892429758502) (lf 15235375275) (lf 15235375275)) (lf 3449251)) (node (node (lf 97318390243469) (lf 954875276826345512) (lf 97318390243469) (lf 97318390243469)) (node (lf 6107586579) (lf 1103512763877933126) (lf 6107586579) (lf 6107586579)) (node (lf 140754200461496) (lf 891820485338775620) (lf 140754200461496) (lf 140754200461496)) (lf 9328558120))) (node (node (node (lf 352267) (lf 13690830872) (lf 352267) (lf 352267)) (node (lf 102816351084699) (lf 1144030862041055284) (lf 102816351084699) (lf 102816351084699)) (node (lf 999920078253801626) (lf 738667311682322444) (lf 999920078253801626) (lf 999920078253801626)) (lf 3359011)) (node (node (lf 48930482233365) (lf 13690830888) (lf 48930482233365) (lf 48930482233365)) (node (lf 97926681115941660810297348) (lf 9371954915616207143002) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1859747) (lf 8781623041275036631066) (lf 1859747) (lf 1859747)) (lf 3375445)) (node (node (lf 125355869642884) (lf 139651667968076) (lf 125355869642884) (lf 125355869642884)) (node (lf 12249124504285601153092) (lf 1103489671985922086) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 17114718439) (lf 8781650069469870669862) (lf 17114718439) (lf 17114718439)) (lf 3441023)) (node (node (lf 4228243495) (lf 1117018059967332392) (lf 4228243495) (lf 4228243495)) (node (lf 102762974726248130400632852) (lf 6493920521460625080328) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2089087) (lf 1071978764487688286) (lf 2089087) (lf 2089087)) (lf 918828887084204043)))) (node (node (node (node (lf 1597573) (lf 139647305891892) (lf 1597573) (lf 1597573)) (node (lf 11215908654132681310224) (lf 9371846803936382615596) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 1777863) (lf 7305649318299359805448) (lf 1777863) (lf 1777863)) (lf 3162371)) (node (node (lf 385055) (lf 1144008871808172056) (lf 385055) (lf 385055)) (node (lf 17114325179) (lf 8412670162993851039802) (lf 17114325179) (lf 17114325179)) (node (lf 69825498701903) (lf 7231817312605183361044) (lf 69825498701903) (lf 69825498701903)) (lf 3178801)) (node (node (lf 35736342749209) (lf 12482723892) (lf 35736342749209) (lf 35736342749209)) (node (lf 8412670172896167501956) (lf 1103489669972656136) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 61029808136231) (lf 8781623044573571514400) (lf 61029808136231) (lf 61029808136231)) (lf 3490145)) (node (node (lf 10920940892388331929636) (lf 139653412798566) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 1695947) (lf 1103503966308384816) (lf 1695947) (lf 1695947)) (node (lf 811091) (lf 7969876242132420296752) (lf 811091) (lf 811091)) (lf 12886040640))) (node (node (node (lf 10000343173) (lf 1144019867797536832) (lf 10000343173) (lf 10000343173)) (node (lf 12550824099) (lf 9371972904725949218860) (lf 12550824099) (lf 12550824099)) (node (lf 12691792317210304249880) (lf 891813890416492552) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 3178765)) (node (node (lf 3288473609) (lf 1008916274136809496) (lf 3288473609) (lf 3288473609)) (node (lf 9445602264933595545776) (lf 9371927884122838220872) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 53332690018337) (lf 828753600833699860) (lf 53332690018337) (lf 53332690018337)) (lf 3211583)) (node (node (lf 2886000675) (lf 123157785346106) (lf 2886000675) (lf 2886000675)) (node (lf 48933166964745) (lf 1103478675661520916) (lf 48933166964745) (lf 48933166964745)) (node (lf 66527500754985) (lf 7969903257133114802212) (lf 66527500754985) (lf 66527500754985)) (lf 3309935)) (node (node (lf 26941055131685) (lf 139646432870440) (lf 26941055131685) (lf 26941055131685)) (node (lf 13758963857) (lf 1103500668712976446) (lf 13758963857) (lf 13758963857)) (node (lf 2007269) (lf 1071965575314260038) (lf 2007269) (lf 2007269)) (lf 15301640203))) (node (node (node (lf 79791760533807327459983364) (lf 1035953267949748324) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 16644571321) (lf 1117002666804314164) (lf 16644571321) (lf 16644571321)) (node (lf 52232909840411) (lf 828743704692031500) (lf 52232909840411) (lf 52232909840411)) (lf 3408153)) (node (node (lf 46732801122323) (lf 1035951066443415576) (lf 46732801122323) (lf 46732801122323)) (node (lf 8338874188302428700867) (lf 9372062994310682837068) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9445746397716005191840) (lf 8781541973183208931348) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3162439)) (node (node (lf 55528357437477) (lf 119860189937736) (lf 55528357437477) (lf 55528357437477)) (node (lf 99739700883462732043010058) (lf 1103478676735262756) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15168258218) (lf 101166210678822) (lf 15168258218) (lf 15168258218)) (lf 3187075)) (node (node (lf 792728653582860428) (lf 1144026463994478632) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1794259) (lf 1103512765085892696) (lf 1794259) (lf 1794259)) (node (lf 1007675) (lf 7969903275824812474438) (lf 1007675) (lf 1007675)) (lf 112155286634507))) (node (node (node (lf 1400971) (lf 15301640216) (lf 1400971) (lf 1400971)) (node (lf 855786745484361882) (lf 1117015860944044084) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 6510321755) (lf 7969759128750899150860) (lf 6510321755) (lf 6510321755)) (lf 3260711)) (node (node (lf 10330573015638421438472) (lf 15301640232) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 125907840311491) (lf 9150612004428334268512) (lf 125907840311491) (lf 125907840311491)) (node (lf 57731139018789) (lf 7969786161343779700768) (lf 57731139018789) (lf 57731139018789)) (lf 3490133)) (node (node (lf 88859811084653856798556166) (lf 126458065109076) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14832738507) (lf 792727001160351786) (lf 14832738507) (lf 14832738507)) (node (lf 17114718383) (lf 891813892698193962) (lf 17114718383) (lf 17114718383)) (lf 1138712)) (node (node (lf 11879702695) (lf 900814488306352172) (lf 11879702695) (lf 11879702695)) (node (lf 119311307530437) (lf 7969660047360073564168) (lf 119311307530437) (lf 119311307530437)) (lf 14093884496544902398014) (lf 1026915279751708683))))) (node (node (node (node (node (lf 286725) (lf 102263909990452) (lf 286725) (lf 286725)) (node (lf 16040452267) (lf 1144008871808237612) (lf 16040452267) (lf 16040452267)) (node (lf 119311307415701) (lf 6051252706886319079432) (lf 119311307415701) (lf 119311307415701)) (lf 140203706269886)) (node (node (lf 81000834017446539126980612) (lf 3489988632) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1564735) (lf 1117019159478976564) (lf 1564735) (lf 1564735)) (node (lf 6241820749) (lf 972878683977744396) (lf 6241820749) (lf 6241820749)) (lf 3522857)) (node (node (lf 10404368998033136959498) (lf 102266124582956) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 117111478853765) (lf 9371981942711529554020) (lf 117111478853765) (lf 117111478853765)) (node (lf 107598678076771388835266596) (lf 972878685319921696) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3440987)) (node (node (lf 126455515504802) (lf 126458467762266) (lf 126455515504802) (lf 126455515504802)) (node (lf 13758931085) (lf 1103500667370799146) (lf 13758931085) (lf 13758931085)) (node (lf 2105583) (lf 7453376411968333201450) (lf 2105583) (lf 2105583)) (lf 327691))) (node (node (node (lf 1089541) (lf 981886979388424203) (lf 1089541) (lf 1089541)) (node (lf 12953460909) (lf 9371864818334892130348) (lf 12953460909) (lf 12953460909)) (node (lf 1777753) (lf 7010510420318724866056) (lf 1777753) (lf 1777753)) (lf 3293443)) (node (node (lf 1433745) (lf 119852807651352) (lf 1433745) (lf 1433745)) (node (lf 175926223028272) (lf 8265060184905422045248) (lf 175926223028272) (lf 175926223028272)) (node (lf 15101321435) (lf 7969714097152671875092) (lf 15101321435) (lf 15101321435)) (lf 3391797)) (node (node (lf 10625612834976808763408) (lf 14630469684) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 12027736546106405347334) (lf 1103512759717183496) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 131407143526599) (lf 765702103586127908) (lf 131407143526599) (lf 131407143526599)) (lf 3424613)) (node (node (lf 90067113590792198824411146) (lf 954857684640038952) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14966972619) (lf 134703463465030) (lf 14966972619) (lf 14966972619)) (node (lf 2007251) (lf 7969903263730184568880) (lf 2007251) (lf 2007251)) (lf 13690830859))) (node (node (node (lf 13221601413) (lf 1144026463994478603) (lf 13221601413) (lf 13221601413)) (node (lf 1387172460461588500) (lf 1026922976333217844) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 16711885013) (lf 882780300735184904) (lf 16711885013) (lf 16711885013)) (lf 3326221)) (node (node (lf 1187981) (lf 954875276826345496) (lf 1187981) (lf 1187981)) (node (lf 4765294659) (lf 9150611991234194735176) (lf 4765294659) (lf 4765294659)) (node (lf 1585320401323098144) (lf 7969786154746709934100) (lf 1585320401323098144) (lf 1585320401323098144)) (lf 3375425)) (node (node (lf 15235063971) (lf 109964048269376) (lf 15235063971) (lf 15235063971)) (node (lf 57730333745161) (lf 1071941381964808218) (lf 57730333745161) (lf 57730333745161)) (node (lf 66527500509225) (lf 828759099599880230) (lf 66527500509225) (lf 66527500509225)) (lf 3424627)) (node (node (lf 11068532859376786292772) (lf 1116998268757737512) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 15101141137) (lf 1103500669115629636) (lf 15101141137) (lf 15101141137)) (node (lf 1684415537923154022) (lf 130854232637544) (lf 1684415537923154022) (lf 1684415537923154022)) (lf 16644137080))) (node (node (node (lf 109960827576452) (lf 1144040758518464614) (lf 109960827576452) (lf 109960827576452)) (node (lf 11585104751532957909018) (lf 1035940071326974004) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 104576584825607806998102042) (lf 7969660049559096819724) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3244315)) (node (node (lf 10182981059645284720644) (lf 1144040757645852696) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 46734412161093) (lf 9150593983432754987092) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876195) (lf 828750302701420570) (lf 1876195) (lf 1876195)) (lf 3342663)) (node (node (lf 125905692565667) (lf 139651399532616) (lf 125905692565667) (lf 125905692565667)) (node (lf 14698520779) (lf 134701181108260) (lf 14698520779) (lf 14698520779)) (node (lf 1957999) (lf 8191246172719034187814) (lf 1957999) (lf 1957999)) (lf 3441021)) (node (node (lf 3288719403) (lf 1144030862041055272) (lf 3288719403) (lf 3288719403)) (node (lf 51132995625029) (lf 6493884492663606050824) (lf 51132995625029) (lf 51132995625029)) (node (lf 2105589) (lf 8781623065464292442182) (lf 2105589) (lf 2105589)) (lf 125353654517800)))) (node (node (node (node (lf 548875) (lf 119856096297012) (lf 548875) (lf 548875)) (node (lf 1450033) (lf 9150422824656682041388) (lf 1450033) (lf 1450033)) (node (lf 9002984002601856041108) (lf 7305631303900850290696) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 17249067201)) (node (node (lf 774698310208405636) (lf 125351036780568) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11732696719070832476190) (lf 8412580091001303466042) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 15101305045) (lf 7453376395475658784780) (lf 15101305045) (lf 15101305045)) (lf 3260715)) (node (node (lf 2214846491) (lf 116559775957036) (lf 2214846491) (lf 2214846491)) (node (lf 125907840311429) (lf 1103463281693196296) (lf 125907840311429) (lf 125907840311429)) (node (lf 134155788370084) (lf 7969849211738563002400) (lf 134155788370084) (lf 134155788370084)) (lf 3211615)) (node (node (lf 26940786663433) (lf 126458870415456) (lf 26940786663433) (lf 26940786663433)) (node (lf 1695823) (lf 101166881923120) (lf 1695823) (lf 1695823)) (node (lf 1007735) (lf 972870984980430890) (lf 1007735) (lf 1007735)) (lf 425991))) (node (node (node (lf 4630585349) (lf 1035930178205564986) (lf 4630585349) (lf 4630585349)) (node (lf 1466419) (lf 9371900847131911159852) (lf 1466419) (lf 1466419)) (node (lf 66526426865737) (lf 828755799051681800) (lf 66526426865737) (lf 66526426865737)) (lf 3383707)) (node (node (lf 1695919) (lf 136347495333912) (lf 1695919) (lf 1695919)) (node (lf 106115691389105) (lf 8412634141893413404744) (lf 106115691389105) (lf 106115691389105)) (node (lf 14967070927) (lf 7231862348601457147924) (lf 14967070927) (lf 14967070927)) (lf 3522869)) (node (node (lf 15033704592) (lf 16643981364) (lf 15033704592) (lf 15033704592)) (node (lf 15503843527) (lf 1103478675124649996) (lf 15503843527) (lf 15503843527)) (node (lf 130857387704486) (lf 891813892295540772) (lf 130857387704486) (lf 130857387704486)) (lf 3359079)) (node (node (lf 11745468587) (lf 1144008871808172072) (lf 11745468587) (lf 11745468587)) (node (lf 15101190349) (lf 118759604838488) (lf 15101190349) (lf 15101190349)) (node (lf 1728691) (lf 104465953521726) (lf 1728691) (lf 1728691)) (lf 14228217940))) (node (node (node (lf 7231862348606289805445) (lf 1144030862041055243) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1564857) (lf 1008911876090232884) (lf 1564857) (lf 1564857)) (node (lf 123709622493385) (lf 972852293282758664) (lf 123709622493385) (lf 123709622493385)) (lf 3260687)) (node (node (lf 11879587985) (lf 1035944469373550616) (lf 11879587985) (lf 11879587985)) (node (lf 13624713411) (lf 8412697194487219961932) (lf 13624713411) (lf 13624713411)) (node (lf 17248821471) (lf 101165002719252) (lf 17248821471) (lf 17248821471)) (lf 3522881)) (node (node (lf 12013887651) (lf 123158187999296) (lf 12013887651) (lf 12013887651)) (node (lf 14564270279) (lf 1103486373048336416) (lf 14564270279) (lf 14564270279)) (node (lf 16040878283) (lf 8781442903887011250214) (lf 16040878283) (lf 16040878283)) (lf 3375481)) (node (node (lf 103915460059301) (lf 1026930672914726952) (lf 103915460059301) (lf 103915460059301)) (node (lf 1728595) (lf 1103500669249847366) (lf 1728595) (lf 1728595)) (node (lf 1693419988264583256) (lf 7969903271426765963326) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 94560953106443))) (node (node (node (lf 1138699) (lf 12482723864) (lf 1138699) (lf 1138699)) (node (lf 103916399583387) (lf 1026937269984591924) (lf 103916399583387) (lf 103916399583387)) (node (lf 122610245001371) (lf 828750301761896460) (lf 122610245001371) (lf 122610245001371)) (lf 3211553)) (node (node (lf 14228299908) (lf 12482723880) (lf 14228299908) (lf 14228299908)) (node (lf 55531042021381) (lf 9150621005030519259220) (lf 55531042021381) (lf 55531042021381)) (node (lf 15504007363) (lf 101165405372442) (lf 15504007363) (lf 15504007363)) (lf 3391821)) (node (node (lf 1026915284114751620) (lf 125358016593996) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1679437) (lf 101166210785318) (lf 1679437) (lf 1679437)) (node (lf 2089199) (lf 972868785957175334) (lf 2089199) (lf 2089199)) (lf 3359103)) (node (node (lf 3154468903) (lf 1026943867054456872) (lf 3154468903) (lf 3154468903)) (node (lf 48933972254741) (lf 6051198663690790535176) (lf 48933972254741) (lf 48933972254741)) (node (lf 2007229) (lf 8191327257303536304202) (lf 2007229) (lf 2007229)) (lf 139647305891880)))) (node (node (node (node (lf 77978150488493595035746308) (lf 126453166161972) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 35737416572945) (lf 8265042159511796252716) (lf 35737416572945) (lf 35737416572945)) (node (lf 1777875) (lf 6493992579054663139336) (lf 1777875) (lf 1777875)) (lf 2105569)) (node (node (lf 918828891447050372) (lf 1008900880973791256) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 17114341567) (lf 9371846811632964010042) (lf 17114341567) (lf 17114341567)) (node (lf 1826911) (lf 972854492306014220) (lf 1826911) (lf 1826911)) (lf 3440941)) (node (node (lf 6375596059) (lf 126455380754476) (lf 6375596059) (lf 6375596059)) (node (lf 8412634141899923931268) (lf 1103478674856214536) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 61029942616135) (lf 891800694129475616) (lf 61029942616135) (lf 61029942616135)) (lf 3375457)) (node (node (lf 57727649128485) (lf 136354743648356) (lf 57727649128485) (lf 57727649128485)) (node (lf 6375989319) (lf 1103490772168654896) (lf 6375989319) (lf 6375989319)) (node (lf 1007715) (lf 972878686393663536) (lf 1007715) (lf 1007715)) (lf 12482723851))) (node (node (node (lf 2483200005) (lf 1026926277485690944) (lf 2483200005) (lf 2483200005)) (node (lf 3959840803) (lf 9150593961442522431532) (lf 3959840803) (lf 3959840803)) (node (lf 53332287234073) (lf 7305703361494888349704) (lf 53332287234073) (lf 53332287234073)) (lf 3260681)) (node (node (lf 2214731789) (lf 954868679756480536) (lf 2214731789) (lf 2214731789)) (node (lf 106115288670369) (lf 8486457146985404858440) (lf 106115288670369) (lf 106115288670369)) (node (lf 1843297) (lf 8781388850795878055956) (lf 1843297) (lf 1843297)) (lf 3506491)) (node (node (lf 2617548835) (lf 112162668904506) (lf 2617548835) (lf 2617548835)) (node (lf 57729259987013) (lf 720657312494387220) (lf 57729259987013) (lf 57729259987013)) (node (lf 57731273498697) (lf 7453376408669798318116) (lf 57731273498697) (lf 57731273498697)) (lf 3195245)) (node (node (lf 12550758563) (lf 125351036878888) (lf 12550758563) (lf 12550758563)) (node (lf 1843407) (lf 1103489673596534846) (lf 1843407) (lf 1843407)) (node (lf 958549) (lf 1071964475802632260) (lf 958549) (lf 958549)) (lf 15033171975))) (node (node (node (lf 1122313) (lf 1144034161448697946) (lf 1122313) (lf 1122313)) (node (lf 1564839) (lf 1008916274136809524) (lf 1564839) (lf 1564839)) (node (lf 1117015867454554312) (lf 6124985642184786214924) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3195157)) (node (node (lf 3422724115) (lf 1117012562409111576) (lf 3422724115) (lf 3422724115)) (node (lf 15235342531) (lf 9371954907919625748556) (lf 15235342531) (lf 15235342531)) (node (lf 17248821465) (lf 882786897804951572) (lf 17248821465) (lf 17248821465)) (lf 3227973)) (node (node (lf 29140078338083) (lf 139650862661696) (lf 29140078338083) (lf 29140078338083)) (node (lf 14564270217) (lf 1103503965234642976) (lf 14564270217) (lf 14564270217)) (node (lf 15973761226) (lf 909828290939273254) (lf 15973761226) (lf 15973761226)) (lf 3473785)) (node (node (lf 103915728511117) (lf 1008918473160097832) (lf 103915728511117) (lf 103915728511117)) (node (lf 1745107) (lf 1103500669518282826) (lf 1745107) (lf 1745107)) (node (lf 1153058410180837560) (lf 8781541999571487998020) (lf 1153058410180837560) (lf 1153058410180837560)) (lf 102258474024971))) (node (node (node (lf 614411) (lf 14227767320) (lf 614411) (lf 614411)) (node (lf 855787295844221098) (lf 1008926169741606964) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 990912328639266970) (lf 828753600296828940) (lf 990912328639266970) (lf 990912328639266970)) (lf 3195173)) (node (node (lf 48929945329673) (lf 14227767336) (lf 48929945329673) (lf 48929945329673)) (node (lf 117111478853827) (lf 9371972930014716657754) (lf 117111478853827) (lf 117111478853827)) (node (lf 1876069) (lf 828752502127362080) (lf 1876069) (lf 1876069)) (lf 3391829)) (node (node (lf 1368103) (lf 119860995244116) (lf 1368103) (lf 1368103)) (node (lf 12249124504285601153036) (lf 134701315325990) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16040911055) (lf 828759099868315690) (lf 16040911055) (lf 16040911055)) (lf 3539327)) (node (node (lf 7449468967) (lf 1144039658134208552) (lf 7449468967) (lf 7449468967)) (node (lf 102762974708232082422267924) (lf 828743704423596040) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 69826438225983) (lf 954857684640038923)))) (node (node (node (node (lf 1335435) (lf 864793392365174842) (lf 1335435) (lf 1335435)) (node (lf 106114751783085) (lf 7822338316140471222316) (lf 106114751783085) (lf 106114751783085)) (node (lf 1827027) (lf 738665112659066888) (lf 1827027) (lf 1827027)) (lf 3187075)) (node (node (lf 647199) (lf 102258474123288) (lf 647199) (lf 647199)) (node (lf 17114325167) (lf 9371927876426256826426) (lf 17114325167) (lf 17114325167)) (node (lf 69825364451407) (lf 7969687075554907602964) (lf 69825364451407) (lf 69825364451407)) (lf 3211569)) (node (node (lf 53330676293663) (lf 12885426228) (lf 53330676293663) (lf 53330676293663)) (node (lf 56629748359235) (lf 1103490769484300296) (lf 56629748359235) (lf 56629748359235)) (node (lf 108203214782563847118798918) (lf 6494001601647080685604) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3514795)) (node (node (lf 10920940888539839889416) (lf 139654620758136) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 1695943) (lf 134701986414640) (lf 1695943) (lf 1695943)) (node (lf 811059) (lf 7453376415266868084784) (lf 811059) (lf 811059)) (lf 13422362631))) (node (node (node (lf 11074084997) (lf 918844280247222279) (lf 11074084997) (lf 11074084997)) (node (lf 29140480991253) (lf 9371981911925203976236) (lf 29140480991253) (lf 29140480991253)) (node (lf 12691900403601361141784) (lf 909828288926007304) (lf 12691900403601361141784) (lf 12691900403601361141784)) (lf 3195149)) (node (node (lf 3288604689) (lf 1026930672914726936) (lf 3288604689) (lf 3288604689)) (node (lf 9445602264933595545760) (lf 8412724213885960978504) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 53332555800609) (lf 7010510426915794632724) (lf 53332555800609) (lf 53332555800609)) (lf 3244351)) (node (node (lf 87650737709102135901454371) (lf 125356808634426) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 57729259986953) (lf 134702523645972) (lf 57729259986953) (lf 57729259986953)) (node (lf 57731273269289) (lf 972867686445547556) (lf 57731273269289) (lf 57731273269289)) (lf 3342703)) (node (node (lf 26941055131661) (lf 918836583665713192) (lf 26941055131661) (lf 26941055131661)) (node (lf 1843405) (lf 1103503967247908926) (lf 1843405) (lf 1843405)) (node (lf 2007253) (lf 972888582535184458) (lf 2007253) (lf 2007253)) (lf 15301959780))) (node (node (node (lf 79791760605864921497911300) (lf 1117018061242564708) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1531963) (lf 1144024264971190324) (lf 1531963) (lf 1531963)) (node (lf 104576584825608357357961290) (lf 7010429357724455305228) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3490073)) (node (node (lf 46732801155093) (lf 1117015860944044056) (lf 46732801155093) (lf 46732801155093)) (node (lf 1613893) (lf 8412697198885266473044) (lf 1613893) (lf 1613893)) (node (lf 1859683) (lf 7969903248337021779988) (lf 1859683) (lf 1859683)) (lf 3211591)) (node (node (lf 55528894308389) (lf 123158724870216) (lf 55528894308389) (lf 55528894308389)) (node (lf 12175256455500754599946) (lf 134702523777060) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7315693645) (lf 1071957877524906022) (lf 7315693645) (lf 7315693645)) (lf 3219847)) (node (node (lf 846773498580123788) (lf 1008922871206674472) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 1728707) (lf 134705073422430) (lf 1728707) (lf 1728707)) (node (lf 1007725) (lf 8191264204709729747014) (lf 1007725) (lf 1007725)) (lf 116553870016523))) (node (node (node (lf 1663115) (lf 15435874328) (lf 1663115) (lf 1663115)) (node (lf 12953559227) (lf 1144037459110920244) (lf 12953559227) (lf 12953559227)) (node (lf 6241869909) (lf 765688909446594572) (lf 6241869909) (lf 6241869909)) (lf 3309863)) (node (node (lf 1269787) (lf 15435874344) (lf 1269787) (lf 1269787)) (node (lf 125908377182403) (lf 9371972933313251541088) (lf 125908377182403) (lf 125908377182403)) (node (lf 59930162274341) (lf 855785095008075808) (lf 59930162274341) (lf 59930162274341)) (lf 3539285)) (node (node (lf 10847144907794660253702) (lf 136353669906516) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 13758980237) (lf 101166479269930) (lf 13758980237) (lf 13758980237)) (node (lf 17114718439) (lf 972878685991010346) (lf 17114718439) (lf 17114718439)) (lf 94560952975371)) (node (node (lf 12819243183) (lf 918828887084269612) (lf 12819243183) (lf 12819243183)) (node (lf 119311307530389) (lf 666607518621007880) (lf 119311307530389) (lf 119311307530389)) (lf 140203773386943) (lf 1026915282369413164))))))
set_option maxRecDepth 524288 in
private def p25850 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1cbe3b8872e8d8b1b1439f47358d8a1cd236dc6c50db51c5638a873c8e671c5439947118e761c42381c73b0e0519ce39d86728acb1d7c2b246218ebe188236ac75f0da919de3af86768bcb1db42f247438ed6179239bc7630bc91c8e3b485e48ceb1d9c2f245c78e96171a2d1c7490b4518963a185a28acb1cdc2b244e38e46138a09fc675027d005e31280168c47188c00b46218c42005a30ec61d002d3b0e05d80511d853b9e0298ee69dfb043c77e4ea98b723aa271fc07d1c7d38e62dd8e389c6f01f471b436d80fe0db204bc079012d024e03c80928a1f16f428741b980fa06e2703c07d1c0d10362df840c812301e4048408f80f2023a04ac079012914362de850c8a2716f428945118b7a1442209c5bf0825103e2df840e881716fc20544118b7e10422eac5bb0ba9042e03d810a821301ec0844e1b807e386a10cc21903513b0e761805a9dfb01cc06a81049df713cc01246998d561d0434c4e758506076a2e9c44d0ba519a603a811504c6041433481aa8d8712d4347c3dd08ed19a634786688d7f1c54361467b83ea04541318e75051e19ec3a686be9c6b00fc71a4ef9807a0192331c75d0cc519fe03880b9038600cc0414627802e189c33f4ef780f63bba327c0230635028e051864f0e761c442504a9180762a4277ac64f01453bce01f8a909de3034c1cf80b09ddf034c76e4ea180763a8232dc73b0cb53bb615281269dd71b743184ee9841a3a9a718c0511c6139b60258e6c9dcf07bc73a4ee581f204a2376c75f0dd93b8e03e81fb0161192602880a30c921d74318805f000e05b2770c22901613b7e067812e9dbb0e840584edb81a63b660fe80b09c63063c7188e748c9b19340514ed7878602c2326c64d0c6a017a329c65301453b562fb84a49da717dc1474ed18c92028a767c263051d05b60b6817c9c6338c410e47458eca1d142d14ecd80a2062c016805a9d9718d43504ec9854a0872360c73b0d8139fe00b80a31cfe1882348c7150d211b5e3a686d68dcf1b143734ec7808a0744762c14302d5192e32580a29d03028c74081049d873a640934ec180a202d4041805d1d7f18d432041a784c6069a75ec1ff05413aee03a81a69c5f16cc71742ab842a0aaa75cc289054d1ace3b286b28d1f1cec3474eb7807a2a4275ac03d1c693ace02480e88c8b1a4438a86449cf701e406281d51cf53ac63a986ca9d5f010403546278e2a189a756c5cd1d5717943a887650ec51a163a086848b9f16cc1e8843308fe173a71dce3b098538be2e085cc8e0b1d9438247538eaa1d4a37bc7650ded1a262dc8231048508663448e2f04313aa611882408edf1dc43b78e5c8caf195c3af86329d4f0e8c0584ea5875a12d2345c1a9014639fc3454ea38eba1a22750c0c100c93a7e1a8806c9ccb00ec7324e9d8e9a19ea74dc0f310d13a6633886358e9a18d2358c7710d613a5e06884d902693a4e2dc82411cb6173234fc68b0d3e086a31fc75f0c7d39ce739821a9c13168c2f28e090e85398e2d98e631cb918be317876f0bf93a2e3af868a8cf3014c74946298172070c10d461f8cf219fc30f86290c621b947454e958c9a028a745ce8b00bd1b863a686e09d2704f40be4e918c7e1a7e3af869e9d1f01fc746c39d01611a8e31486a29d1700241914e6f80f239ba744c05b1ce3028c73886309d0f1cec3344e8586960c5a73cce790cf13a0e3ae86788ccb1d7c33246dd8eba1b72740c6651cff1d7c3254e7d8cda04a273dc045011d39e63ae86309cef1d7c32b465186a210920bac6290cfd05b633f80a30c52194200dc16d003605d273ac13d02f539ce051869d1ce31d743244e6f8086023a736c40701dd39ae0a081869cd3126c2604e67803a008c0b54e0f8082383a732c0c100d1398e3b7862f0ec31d842f2410d80f60432700c5c11c0139863058e4d8aea180a316c5bf0602124c20545d79c9a1ac20a6c5bf088e175a0a5c14b029a16c22e7c3f50dfa173c31687589cbf170c29d85ca9cbb17042fe4e479c8e1ac272dc7510d4f1d94353462b8ea618ac36582a69cb316ec30a825b0bad395e2dd86110ba5395671180249ca7048c1544e5189821bdc3b287188bfb17642fe46a98d520aa431586ca9c9f1dbc726c7710d49392e1218e258bca38943544e498b66173a3a3c7470b451be63aa86f88cbf18b432f4e478ee21d3a722c5bb0ba5390e3aa86a89c8308ac11180b09c7f08140dc43d587a20f5417880170da61d7430e4e3d898238ee3a987550e3538e630485d4828b05140a1827a9c6f050c0e781b89c6b032c0324e33850609fc5054e1985aa3862718c6791c5f1d7434e4e2d850209ea35dc75d0d7538ae14185f29c5302a40974e278bca1c9c712c7550ecd388e0a281470b6138861d680b09c3f03240974a9181920192386c75d0e1928465088281152138762dd85d69c37032c0344e1980fe0e941b644db89b613542f944cf899e13242f94e0d80fe0b3c7064e17873e0d2c70ac2cd0661384e1d084b49c230e7c1a883309c1f03341aa80669c1b0dec1ce836c9c17179415387630eca1b22704c7710ec1381e0a481b89c0b16cc2e685030ea21c963b287249c07071c2f286990e821da21e3c4910be50ece1d983c7016138062e685fb1bff1d3c6fec7710edd37ee2d98547086a17426fcc3db004937de2d985cf0b2a09022e5c5b30b95) (q (ReplayFast.packedGroup 6 0x1ce43ba50178506089c16150159f820fca809c7250e6e165c2814149840605240c35011868a066427e89cea01f07f4735500d93c2275417489ca829f053c0a885b0a017033c15b822ca0131474193500780ee0e4c38f500583363572801c1f502323a525f1c0b9017e2f8a800c27302113ffe2e285fa9ffb3834239840309a6115a7fdc0cf01613fe60fd81cd1fef050c0dc4df785521b2436586a70ea637da3b7c76f0e9d3fd67f680b100f609ea7f9c3ab0c013fc622e835c8c8b06fc3224ebb809203ba322c0830c8a3aea7f7c1ff04591d0e38e87429e0300e47804fed80fa08140584feb86863fa61f7843c8caf0d0c1f7805d0cae0392310c6210c653f9e319863f01053f9602680249fc704e40e08eba9fc31834300408b844a0a0c04581de9fbf0e6428b83229f8f0e947e34fdd84e638fa049c0c501253f6e72186ca9fb30a4411c82769faf37f42fc4fd589c2140a7e9c6150be53f4624785f29f9f123c2054fcd8c2217527e5c3d908153f261038e369f8f0b54198431d848a167c28343138626007418e4fc58c2217ca7e1c2cf06293f0637e87429f7f126c23e84c29f7b122c1ec840c9f771bdc39285010b3a0fca1bcc48705da0de27dcc3d7088610327dbc3d9082109a614482689f5f12342e084e706ce11c47d785569f6b0c2c2084fb3860a3ec61eb840e9f5f159c24b85f885a316ac287850d009a0b4418a4fad87ae10327d5c30b0a213ea61b38f4e9f4f1ad472186889f4b06cc7164fa389ce155a7d0c28704f13e7e246836708e13e7638c84c09f3713ac0124f998dfa1d64724470780e601dc7b883d10df31c1c37c83f49f2f17047244f95840a0a827c9c123098d3e3e7c782429f2313ac27480249f1f16547244f8d87b211c27c5c3dd08e53b861108ee09f130a042f94f7188fe3dc27c3c57d01613e1675882a89f0706cc2ac47618ec208c4358826a9f033aac2e54f7f836609da7bec23104d53dee2298e569ef33aac7244f778e0e3dd63a98e489ee70f2c0584f7187a211927b7c0530dca1b840ba8e95001a05f27b6c079018602c27b5c48d08ed3da60238090826703440994f678c7e1b7a7b2c3231dd6017a7b1c0d11db93d862de81709ebf00bc05e819b068a017a7aec4ed0aad3d6e05c8371006a021a7acc48902153d5e01d80909eab12bc7a9c3dd08e13c8e0418f2302513d4615281111d853d3e1ee8489094e11c27a6c1bd0ec93d2e1ab806c9e9300b402f4efb89ea3bea293c5270b6139e6067812c857739e40be42b585760ad42f94f47873e0cc27a2c3d708153b3672b825c9d9304dc7648ecc9e8707d409b817a9e830acc2f94f3f8c1a12b43024f3d80ba3afe75f80849e7716143004c3f849e30fa79cc4e70a193cde2b7855a9e6b162c2f94f3383e63a52798c0af079904ce26881329e5f124c2f94f2d828e139c0b84f2b83fe3bba00bc1290ce6005a794c44507ae18b2793c2c706413c9609480851e4718fc3374f21890e179278fc2530b613c760f485190ad53c6e1068e209e33139c2ae46418cb2190278bc41d1b7137be6f8839b1bdd3c5611882649e273aa42eb82649e23008c0b84f0f8d920a9a786ce831dcd3c2e1cf83cc9e13031c1c480909e0f0b3418a4f058e3e194c31886e700be00241904f0382fa1a0437383249cfb1c7c73e4f0187de039234fc0bf0d3d3bfe71181729dab017c768ce791dcd38561d58e149d9318c4741817a8d7b1af434644db89b604d2760c4e11c09398e1068e31875602c2700c031010507660b581470ab9023e02280c303b2023a34fc1e70d3d1dc671385068edb043c0158ec28ed7031c1c380928ed30b3418c421980ea06f409c82188ecf0344097476583ce04e434fc69f03511d8e2f286cf05511d7e16982d10b611d7630684ad0c011d563a1874d8e3a13023a5c6f30e851af674e8ee68cd33a2c35e43d581aa19a210cc1e7043105b6029816c87a70f4c1ea474983d238c230fc0550c3d19a60f886688cf7014c33d41a780ea069a3a3c1eb1d910d7e03b835e8e830e6c76a473f8bb2398a39ec0711d811cee2ec8e0080bf014402f405b80a2016a030c05100c10176028805c80c7014403144678bb6119a231c5db08c5117e2ed845e8a0b16d428245078b6a141a082c073020905ee029817a810f01c404341a980ea06a2083c073020d0c9602a832486470154191408380e2020a190c05506410ca602a8328864f0154193418180a606020bec05302f905fe029817e86bb01dc1ae408580e20212122c5b90489090e2dc8242848f16e412343f78b6e0fda1fdc5b707f50fe62db83f887eb16dc1fa42418b7209020d5c075035517362d985cc8bf317642fc42658bba0992232c5db08c911862ed846084d7177413542698bba09a2133c5dd04cd17462d985d087e716dc1f945fb8bb217ea284c5b50a1114062da85008a0716d428145d38b76174a39cc7550e8d1ba63aa86e88e4f1d5439347378eca1cda377c7650ddd1a563b286948c471d3431146598e9a19622e3c75d0b8d138e3ae84e28e3f1d74768461d8eba1872375c75d0e711b463ae86ea8d9f1b4436746b98da21ae2357c6d10d5d1a6e368869a8d0f1b4434346618da2198238ec71f0e391c2638f87088dfb1c7c37e46f38e3e1bca398c7410e611bc63a086f08e531d0439446258ee2189209fc771027d) (ReplayFast.packedGroup 6 0x3f041fc514b81be220a8a4d0af0ea1451e1e89064a28b0a1c85d514381be21c28a0c49b217544fe02681709f8b16ec7e2513d803a05c289dc60b0c0944e61d88ed69f333e641fd4fd38b763f4a7becf7d0bae3aa23b7c76f1c9144de1448aa0a26b05a428851338ea638ba898c5b30b6e29ca897c7370ea238ba896c0df10f544ae214842b12c944a6214842b158d172e3a885caa05b0fec8168246a24f0fd42d082428ec317743b050dd8bb217047bc4eab9d561742866c42908562972457c42b085a22ba082c1eb020941fe21c907e9e4702dc79150778a6a41da862c0bf2199400e05b90dc8c8b01c432246f385d21bca7a0c05320053b9605d8ee49d9f07c47674749817a1d22060c0790181376606a90c4806700cc7a04dd39bb2374a81cc47f207141a62469068a0db16fc8365009873240227fdc1ff1ff5406e306901a8edb03cc3b641a783e2069a3a3c0bf0e8d0d7e1ca835e8e8304643a0473d80521cf239dc5b30e7541162479044a02f186480b4be3817a2f8a892c0c701211c1e23f8706a22b183c88a50738c1641ca784c0431e11381e1018e06a247147430f4f45888a3d12890c07300ea3df288fc3ad223b081c058511b8bb21c8a88cc1610391445e22783d91f9d445614b8602a22714e40ae85611fa944463928682a21f16b4298510d89ce143a885c2c706493d9606380948c3f3d9430f5109875a17fc25a4181827a0602883c4b11f1544163068604a20711fc243896aa20321dc439842f110143fe247840ca1fb139429649c985da0bac4e44fe780523f9a060c0c11e3543ee1ab8e64a1f303047ab40eb807a03aa0b7c14302dd43de1ec8472a1eb16c43af90f389e200927f3c0b51fce016a878c3a708de12d2877c4f306ca155a876d0ed21de24140af8914a1df056c0ae892aa1db23ac47e816111d943ae00e80e8a1d306cc0ed50e7825e186c09650e58abe140283bc5c309c241dc2e650e389c214d42e687510e4a1d142ef8500a1c3124c20850df88fe0f441f945f98bf237fc72450dd80623c9286dc0db1f711d0e3a184c6a1b315b429944d788de042a269c4d309ad435e0b5851089af135c2f950d58c1617ca869c71d0d9943460898128a19f0dec7068fbd062943360e18082a1970d145e250c987c603927a7cf4f0215431e01880b70109431601880e4a18719643334641806202dc32050c18b56104285fc49307ae10427a0c1c3010d0ae615c8f409bcb1abc1234dd58b9a396c1214c4386760d046214dd39bca374c1a38dd49bcb0d0c1a28de49bb30ce419f833d1bb142f609e816c8cf307bc33c4ec983163b2285dc76f1c5d311e6258335188d42e61eb8fcea06f11fc81b504ba0961a2285bc4931e8942d62ca8242a167112c3098e44987313942874c2d987230b2858c4e10a0141d630c9074a15f1a9c12350ad80523a22855cd7d037e364a854c5bd0be53ed61eb84931f69429e2e085f8a14b0d9c2ab50a385123972850c751213f1a9c120509d82be3aa284dd04f0ba11906042864101c9426624184c29ecb00540038f6485e70bcc84bc6d50c6541662b090589faf140c2cb86749beb18c436e83209bd33d9c042461584b618526bac0df07f535ce820824084373b2c10d4d679bd235cc6b385171ae937a66fa8de90a3237aa6fac51b0a3a37d238bcfd70e2d30e60c48c38982f064460b4cc999922fd40c98cbaa12b40b4344509389ca14c2848c46b06d9423e2a985550a59187e30f817ca11b0b1c19a8320a11704dc0fb817ca1130eac19850878c163cea842c58109da14b2348c3810cd70b3c1b6464583da02e474a410584c606fc3358105000a0044322466b8cd63a1c3488643034e001c0414ed3823207e4769464583ce1912841c46f1c3106060f7818086c312341b08f548d2706a434986c50ad5420618880490a2141fe0918f859f0a1742293c4ad0eba3cfc221825307ae16fc212840b0a4e385a7ecc27f1fb141f6495887d01be25ea83dc3bf062d41e60c3801f016141de3a887250a0141d613f85f2a0e715d430050718ac60dd2836c3d70b6138ae2af906c8c37186c715506f807a01aa18ec2eb063a0fdc2ce85a10a0e4104121431d8df61bfc39486af063940c62c985952061409614b9024a0db0ba42a08500a0d717042e543eb8b3a0fac2834fc989ce3c647e48556a0d30d9c1c6506789ca1432379c53709c2157c28083750de61caa7e1c50f0a1a01347e1506588fa126c22f42f985f20c2401250638ac2057410a81ca9c4b16e47125061984a354c19c8d54a0bf139482ec32b0a61185630a85d4a0b7390c12042bb8576017a82cc15d0a11415e1658e7e8b47168c82ac6fd07e5414e2b385faa0a315b42c6503b891240ea827c7510d4e1a22826c24320971abc3ad8e48a09301e400c807d003e05c40f0504780f201f40ef5045889e102a821c50320831ca4355503f850601e403e822703bd3ee62478fb89c4b3894754503d8ea21a9c7544815902a056c0b087e6902b1f540ae8814a07701fc03d84ab08e940e6216903787a20fd281ac4471c8940ae03f807b091640aa819c77d0f26037c3d7503187ea40be121902d8d5e1bfa815c3d908ed40a600c801f02d5409e014805aa04b183c30250238e461ca4280502189ca16c280fc019003e05c280ec07f00fa3cda80dc4ad09b940661188e4a8e73))) (q (q (ReplayFast.packedGroup 6 0x237a3a5c48314fa0dd42cc874a9aff35fc6cb81bf190d36b66d68db30bee36da692c07f22c131f62f5858c98e731cc6bc8c81038234aa639cc73037a070c63e4c7398e606fc69252678512099a932c483098d498e05280ab0459498612e8258a4bf490490246c38d8611d2798c0af1e6149760fd82010ab1496e2738c390ada3fe42ac524389ce143c921804d0a19496610a81a09e6302a41164d6d814e3cc2626cd6d189a063c6d35257859e49561ce836ca4a7089c0f142d985b20db2354c6a90481116e359874508b6099a898c5b92261494614482a89fb7237c7ed8ea8a48b139c7d1855d02864912624c3371891493e22b8424a49b48ec2c6524ba48216c23a1c4850e85492610a81c4833b056c0ce524782b63aa2698cd971a6206f46bf52458aba15cc0dc4a15942e10ac50a524389ce1574762850ea48308ec012476b808e1daa91fc24d0b61286e50d8a37085228b291ec4170b6148ee1d183cca4730e841e651958416061a559d195117210e45594dff8b8237fa907cd8f1ba2098c67945f98b8217e252bc485098d230e52b88c3241e2b9a91bcc411b32063c6ae52358a7626c2919c497226548c611890a0a45f10942d782588ec316e43b0522b9b2e0a946834c35851209921efd22b1a8e064c61a42dd87be0b722ebcea90512175a916d03d1c5d3e7624d8f9ca45706440cd8c24a26744cc8534293852602c2821c1612085224e915842f0866224a915ca15087622528f8c16123e13fd61db83cb1fe948a614e8f3ea33312b4839469ba33228020e5c69b03950f06174854520b10ebe1e083af0161489e30c82c0a3db47b428150f389de43ca446c4331119489617d8410a433158490c4fa18ea21d3c3828dfd1f4211823b7c5c10edd48662da81610cea1c9c72182470482036c2cf92190821488e2228faca443013477f521f8c1615d48398f2b0b1918f6368863ca43b12cc30049e98c16180a4ebc9d7090227a28cec1612339486e2238faca33b4674503521985be141a38bc71709851a6e34d872c910f0574443521788520bac86f52159ca6484e7ed824281df010c0775211809a05aa6ffce491bfe17ea907c437157143762d990dc9f3b11f47ce845ea41b18442e9520b87be16c281cce770dbd394672890dea05f037c8179038a4130b7c86f520785f21432902c3dd0b61480e3ab87310a41480606f9038a3ff10cc8d150cd89ca1442810c32b0a592b0e24b860494fb10a417383f306ea1bc437d4a739c7a392252ec5bd2041295e461842d08622b0a46fc215054d23464688a5d14fa10a453948d191a2433421a8a5491a3295c2178a6c9187237c461842911a13aae2d98eaaa3fb121423e8a62a3f708f40124e4b8b72392a8fcc5bd21a947de2e0904c8e8710dc3a1515d879e16848ae43fd87fa39128fac15b0481479e1eb91e6a3e7082c298515da2ba10428f8ce2f23df38143a8859f213d47b62ca8d72a29345242e84d0d87ae109267fccff1a1a17dc68451eb888e395a8f4c16102be26a28f3c4470815479627885b0a3c705840af89aca3c3264423e898894ef29942408a76a3bf150c4dc51dd925211f449350758b7e124c83a4f798b663de28edc99308fa262a8ecc94d08fa253a7c0c5b31f01475e2d68276a3ab08e483651d38a86240a8e8c48b07b2102c7de82cf00960c5a8e7c485131d27be0ad89eea39b10e443e5043a086091a8e5c973090a26428e4c98d090a25ba8e3c485129147164c9848512e9470e49484851245470624583d9009a01242084fa19cba03fc7d051bf890225a28dec161234146ee8dd89768c5718ac2e6506b9c7a41aa13ec23904f946ee23e8978a37310e446751b78ac21cda82ad0550e5546d623f8487159d46ce23f848714c51c5638a86e4a363037c1fa51af8abe0bb480a51ad88520bac1f951ab8e4e1b2a8d4c04d063145be2e1916ea34f0bb47dd51a588fe120c4c151a381be40c28d0c15b13c1467e81783faa33b057c4d7519b890e1c8a397c72f0e9d33e62a28cf89f37144c287830f1f3546660ae89b28e87048c3a15197885e4656215895ea32714fc65450158b6e40528c8c0df10e5463e2418928a31b03b459c46618dfe198407e518b8b7641d207dc6ff0cc203ea22ac4551cad45d62e19174a313011404b5187885645ba6f2cde50bc90b6e011801d05b546160fe90d781a608b213cc27f04720a4413c42db85b60b3c86b5183a30625a42428978a307121c241896ca303011404851798e561cb435786fd22f209128bfc20f03b5449e2159031a062449a8bec1db03be0114892517b824622028bcc5a107f145de0af8fd4a2eb14d42e651738d5a1abc37e85e50b320fe28b8c29d0c0945be2dc8f789f833f041fd516d821638b28b5ce270a0545a635c879122cf44843cb49f38a8e14ec4f95165a29239228b1c5930bf9458616780249eeb1ad42e08f749fa70a0c7e9515f8b6616d45414f9d8e0a3e728aec0db0485456e2dd86130be5456606f85cea2af09745af4607853a181a2ebc5d71e2940662ee85b92031391e1448e2f1c8e3c528aac6fd0e55396e3448e5b1c5d451e16d82cf0a193dde2e0842b1eee451a899d1330ee9393e72785faa2a70c0c83351279c921d4435386f7224d454638e84c6a14342842e8512f8bb244ba8a7c7510ba142d639b86750ea2390c85a85cca29b) (ReplayFast.packedGroup 6 0x2284458930d0b82125c25388a7075a22b471790bb21c61d447d08705113e0984230423f8fc24c3c45984270b7e222c0af85ed047e0b7c13b88cf075a22e421a82e91a9a0efc46342778b4a16a42f785bf0b8645d47608e930e9e15841188dfd112a22d47c181b30ace15bc13b88d3050e3ffa11fc5bf1116057c46088cf0b8608fc2d08e929183109c42585bf111616941d688b9086a232c98388d325fa47c445a9269112922ce21783e507de4c3c42587e10b4a16fc988930b111208fc97e91f1118222cc4499269836649a2988d30f0fc24c441f283ef084e08fc1d688dca623109c1f683e507de4c3c42587e10b5217bc983930d092e129c434888310f24bf47178fa110dd1c5638a8326a61f16f42df907ca61b169c8948424a617109c2df8ab3260e2312984ceeb25353eee2b08fbaa60f17b479f875d2037406c980c20d1f0d4a8e0d98fd8847f13842e185cd21c61d4411f87250a0921362dd8433109947ce31f90c6a373031c1c38f68a2530d2c5e550878966421a57dc5a7254602c2575c5bb0b7e23442de8a1b02c22bac8948afc95df2afc8948ab495d316f42df8768957346e45724a878b7616fc4bf48dd885610cc46e48e592fe213606f892e909716fc81947e1884e1f84425884d085e23cc2de88fd0a6a0eb447f484d909616ec480484b884e1f8442685390a86151455c88e5075b1694195852d0b4e10941d685790792212a472c5bb11ca037c5434ab98b7625924f1c5790b19213621387e10b7a16ec426842f132d21362de85bb132e14f44f18ab90656213255cc5bd12c1278e2de89610b4e109c21285a507920e8442591f3109b16f42dd85bf078a2bea425c5bf206602c23f0c5bd0b4a16ec2df85a70fc221344258aeb0a7a151c5748ab526024c1a426c5a50b7616fc2d385390a861514577884d26122ae23f0c5bd0b4a16ec2df85a713c21f844f285410a6a272c4f1930986564c1e2968425075a4c162bc9303879202c2980c5bd0b7e2ad41958ae8a5ff13b42ac52fd82be48b28bfc1a322fd3c4e1188f12a5eb04247b54fbb82c247b26a6cd4d085e4bd22e5cfbb0b954bee2bf852ca3e747cc29652e3a5c63eb297cc15f23d94bde249830b08154bd620588ca9a9b10bc1eb88ca9a4715fc2974c2d87ba0b6260fcd23185a307a691cd23031e062c6964d239a4606546a652f38466090a77ac1e71de947c62e0856123e14bc62df848b0be54bbe24d90a6a5db00c405b80830ac6431a975c5f103bd4ba61eb8fad25cf4b2c20552e59f72123c22192e38096102a970c4ed24d14b7e1bf8043012d4b762b68f5ca5b701f41038f86a2470e6489142f3805e0b241b882f325b302d402f52d78926104a96ac0d109b94b4e00e8068a5a327d44dd816113594b3e0ad815d1505052e0a58186a59b00a404152cb809603a20a7c14f03714b2622c810aa58f0b4c18b4e3f829e38fa961d2c30c6d47468e88476a58b07d438f52c38e0610f2960c2cb07220c8a95fc02900b94af63518746a55f142c95746478db6191a7a5c0cd1e954aee4c7887f0246254a95cc96712be126c4ae4afb95f62ba42158b04a117146484586810e6a15220b6c00f002a05b295bc9571326048c44147158e2a15aa260c39b09814ad61b38f6aa56712242558472a3df122c88351eda3de16448f651efa3de1732760c5c31d814ac605e821b00bd193e026864f02e5282e7548a0aa55f01340b952ad89de0cb429847398e7217f2955c6f70e32131a954c3a706d9225e95488970856225251bca2d146e10b444d52a9887210cc51452a78942041c332870ea54b13b42975227873a15c42ab4e818506089c9134005809a3492000c0730002001474052a39ec60e7c2124e8d80f60344746464d80a21932950c07d00f207743e8529f8056035405d810724ee017294ec3972119080e03e820301614a6e1c882cb06414a6606a810f020d3cf61a183711e794a5e0dc81510aad3b9625e81131dc9195e0158656a52b0d5c06684cb24714a4e063839d06fe024400e836ca523139c2ac528f8ade1632389c7130d914a362b78558a1ef122c87b4ac39586130a945c28715854a2605e805ea50f13b47c152858906449a8fbc23123ed4a0e7249151a2a21d62940c4850e6d49fe1ad85568e271acc11882668d7f1afc389527d8176049c74c805c9c4f389c8724e3b886a38ec72f51bb8bba08c4312515d8d4e177411886250e6e11ec8ae46218c42017a8dbc619044e16327bfc2811efd3d0e18290668c4f04dc3138f42a18b00c48624ecf822a3b3a8d2d1a5237543a614090e8806702e40194e01816e38028d9c48923652a7e2ec8a9e9f97122c7e5515f8b72457a871c5b521c53ff61a98ffc806f00dc19d82c709fa0fbc17a50138b6a46da7e0c5b71f8108962da9012843f089410f80b0a4f7120433a4527891e149a90fd21f1cc13e1e0688ea68af715ec7c34299853202c2909d21324a1313e03c807f0719312603d807f08ed31166e98c451892313a8fec32f0aee14b253bd1fd14ed49e627482ff0a1949de3328632a4eb0f441fc5273892e1372938c4eb02ce143a937cd3f189e062c6b74e4f8512393c75451b3894e3e2a535d1b314d61204530526d8462499a54fc5db0bba2a7a935c2ff07b61042934c56d0ab145860d18f149fb701ec03e827a9b670a247ed4a7d850e)) (q (ReplayFast.packedGroup 6 0x7342dd85bf044e0d0412e80ed16322cfc07b8bac86830d042dd82270376097439e8b3097e7013418d4bf18b762fca0e6c1cd17e12fce12e8ba4839b07342d285890ab12fc611385bb22ad2fae02580f097cf0efc22b4be5805e3cf2324c1f7032619224e5c9cb085627325f1c15f10d12cfe11385bb04ba0d045d98199167e03cc74b8b4c967f16f4447888909fa0d4c5d24b198b76097459f4ae982be27c21a0c34115d22c645e58bc506760cfc5e38f4b16392c6657482270b76383c12e8ba717660cfc58c4ae997c60d04199822117962ba400c8ef0868316ec113825d06820d145d94341866608a41a0806d16490d061a0833717c62c7c7a58bce97c7069c1108ef090cf16ec12e8b1890cb15b4952486390be34cc6ae818b1881217e42f8193031a306242fcd210332309242ec87f12fa037c49643df87be48da42ad14b126120e60638389247120d641a88688df30f4437c845e906f120c47b483591f6048c478483187420f0c417c4b50d8602c2414c5bb02951e8e66487a317fe063c66048078c22106c72247a38f4606445f847eb983e20a43f58806866b0fbc19a88b8905b13f455a4829983e065c0cc818d184520862b181c89033497440bc5730b19205602080689003032c03647ff9f860c4a3c4c7af090e120c3d483bf0f75069e46081a70f7e150c3c447ef89260c2c62747d9846240ba3e8c44f21fd0c161828f44834f069c3e346c3815a01fc03d86c2834f069c20e8e568f47064c0cd8cba8cd309fc7ed4453852e3cfa1fec0290a9a4b6439a863a845b08c490941a7834e01e400c807d003e1f1c30a878903261e8c3ec822d208e18440f085d502e239e407483fd212619a43f78453206632e4131824f197d114e3d1822d208e184400c8e45003e01f403c81e102e20ff484984530fa11fbe03d8ce5193603cc3be43fd8156007c1fe8186845b1e2430a80a5015608b40cc819b0032007c0b587ef04a234a23d1c7890bd61df402c85d30f451fbe05580a50032007c116816b0fd7064c0cd81991a3d1fa61c890568fb71b8494d47d984723f6a0d3c1a70f8e48343e846698c2220bc3ec853f0ba6208213ec07d00f608e471641a7834e43f4272853104fa0ff62c490fc84fb09f4055807900fa01ec8338c390aea40a4334903f03be0a842f587c71cae1754759824b17c629741fe903317f22fd45f08bf3020a2faa3ead0ab190919a603c807d0cd11f463c487c30a7e1e8a0d3c27d034d19a614081de88f3315427e8c6084fb029400c8064834f01f403d87d1034e0a7413e41a78fa211e460e87d51f42146c2fa80ab00f2006403e801f00f638e40c38171182630846018be5027207041278c271d9e19a40d347d58156006403e801f00f62174432882f0c2a20e40c387e902e2205c0af8ea91802305460986a704c6064478747d188f202ac3e887d510ca219c4178615054220e414480ab0032007c0c387e902e2309c0c68c1a8fab1f4423c8c1d0a361f5429c87eb0156007c30a82a1030e1fbc3ec87db184d1f56055801f10be218c4168615054220dc1448187184d1f4623c8c1d0156006403e801f00f608e471681731002146c3e887ff102a061c60947d1983a146c00c801f02e611e429c80ab003e061c3ea87d102c2304a400c019003e01f403d82391c5a05cc7ec80ab014a217440b880102c2061c3f4822d100f305c609478180fe01f42ae447988f23eac20f841b0f02201c3e34781815a029403f8021003201ec81591b31ed60c6c1ac83cc88f31e0403f807d00f620646028c311866117423c48198f02206403f8c3e90331e0460e881908f301fc03d824f04ae14c42d584791f9a215240cc2cb0722145403d83290dca05d412b81811806117461547819f561e0440c4807815a42cc25a47819f9a01ec03e827d0c2a029400c801f02e220c441a87db105a1f643c08807103e15140af882108aa20a409a8123180d1f6e00c801f02e201f403d8289106e20245f387da906b006400f817100fa01ec43188350fde20745f3c15f17cd20c600c801f02e21e2460d818d04a2309a40cc07b00fa09f4418885f0032007c3f5881902e2057c60d8be79802098c60a4105822a04125f1c07918122f9c74b8be2981302e405b8e9718113eae27692fa983b006400f8171183a1e4c3df815f0f113e8642f85390fd53da61ee84789e23124c18590c11f553b0649e8483127135360ff80b0950f25fc24189909407178c4f7c54325f126d6241897a934f24ec23f8938919f24ec23e893c918f121449e48c180fa01fc78c48b5862244d2459c1b3050243a4458c1e1018a0242456c4eb02ce3eaa453c4b10c011c4e144871324a1228603d80b0913f1c9484f859f0a0922562af91ec909b26640af890287030e047b4484b936a29ec0ae8a028fc3013478883188e0347a44f78a3488c3057c47d43b382be24021d6c59f048108fe1d685bd0b7e08fc4d343ad8b7a16fc8de4277a5860172130c6dd0e0108fe0af8a2a843f1f8411f80f516b208fc3f08261086610e442585ef075a3a8477980c900da09dc23083b3025a02bc426821f03c521362de90ec88c316f42df8ae313be057c53643ad8fc208fc07b8b2484ef3bcc5b34261909a2a1a11fc23f0b76220211fc84b0fc2109c2de85a90bde16ec2df823f114a22bc45588a907de0f941f6842f260e) (ReplayFast.packedGroup 6 0x1b062e085c315f21394297469987ae2b8233cc6790b82170c2b68af88cfb092c0c18c128cf70b7c1758ae108863f3a33cc5c30aea261a324c0df1251187e4bb847981be249a19dc8dd15710ca603f83a70161005600a8c8318ea06f463f4325a32a1562191c22705790aee7d192c70aad08261eb92f683031a64120417f836615720bac02509ea06dc0b6c3670ab904ae2d68258819f02fc6034015802a35ec0e08d2c802b070c0df8d26801f0504807801b2422419a006c0471a4900261bf8094800f050460940038006034c0048c63083a319c0c08be10d8a06045f08c5b180a315c00386710012318c2118c69083a319c62d818117c2000c05980d118a603e408984bd025631741528c328013316c6028c5703d206045f0818f001a18c436e8e83001230240be801506490026006863118b6301462b81e903022f8419e8c671812106c0048c68801b06045f08c5b180a315c0c7800301660294594800d18d2107c20d8c67067a033c02f8c55005e08247118c1318c100360f4818117c2063c0018397001a044c60e400d800602cc0b64009872e1b7400180b303022f840288329001e0344664871e800700340048c6302ea301462b81e903022f840c78c2100a20e7c0018c6b034e02c41038c5900ea05fc74a86490c6a14547af8e1718c105fe001800918c60e7c63581a70162083462f8423023231a2001cc050012318c0ba8c6d02fe317c0068c5703d206045f0818f184210742118c6718d204646358347000508261268c5c82ff0024631839f001a06045f08175180a315c0c7820918d500360048c6303022f840ba8c0518ae063c5948421083a108c6338c6907360e4c6368c6518d60aec16a8e8f068e081c62c8ee71d0618c46188f5f004e318492090f51c2d0026004818117c205d46108c0518ae07a40c78c0902fe31aa004c391072e319463483a103022f84747800906660ce460c800d079900260ba8c0518ae07a40c08be1031e30848918c6d18d6081c28d8c590cf21a0474186e70c620c940048c3083ef0144782417598b605d4635418da612017a0bac18d02ea069c28c851b18da318c1008e3082eb06045f08175032606320bac175031b301462b4175831a31b40d3818117c207dc0ba8ee30162316462881ff0cf2317c33e86c10e2219ec631839902fd05d60fb81a703022f84057838f02ea05fc7788c6282ff0cfc30f417583022f8461586e502ea05fa0c6c1a7193506060668c6b08f2060463681a7031a326c62d418d98ae06046368c6b034e3a9c63581910676318c28d818118da06346298207041a316462f83230cf11a86020806488f306046368c6b034e082c0668ea6867703340c08c6d1836316c1d58c6b034e063462980b103ca082c103820d18ae316462f8191027a080c28a817d06473a743508746830331ac0c085150a2e318c101c0cd067506066728c63073231ac7078c61066e0b1c19186e502ea347c1018c5703ee0334635817f0302064462c8c5b076a3b8a101c2030f82347c6728c63073231ac7078c61066e0b1c19186e7019a01540d3818d18a6052462c81f3183e194c6108c2318b5080e6728c6b0ace069c2998203007e050401284ef0a59080e2b38ce50a66347c70780cd219a11e41da8202980f07b474a447998d6383c23c8d1f019a069c6118c069a3f03340364ce5819a3a7a664c11318a5033e01680b3184e017c6298195019e316a003c1e90c6a3a740034cbf882e48fa628cbe11842316c10081fd03f631b462b8c590a32064c33c86810dce3144631833f201131465f08c2118b607f462b8193040231b428c81fb18b219e433e87110d8207fc62f867b884631a42fb8ed30e8219ec12f845918a130ae05981a71842316c6158c6d1de202c4631839d19760b2c6324c51821a314265dc33f1fbd32e608990069937034c615416d98123dbc0b68328800f063c618800702f514ae29585b0987f14a42d84c33849e317a618c18f2511306e1d582010576306a615c2011d4d309e05d80f900b9308605f80bd18a606345f046c5868e31aa251d29d09461c443714209834e02c47f681e5041207fc62c8c5718b604f4610817d0d021b1478e4c23876a3b620c6cc0503190d361058e3086770d449698e10831b315c63580c9184631b419d8c5b1c6a01b40328c55066601040c68c2686770cec6318c6b032203240368ef306660d3462a8c2788f2422a611cc5718d603242c48c5b0676318c611806d1de60d3423c8513180d0cee63581911e96319c7078c61058e0cec28d81e91de6315409b8f0298470eac064807d223930860d3851b0a32318c7318c6c983f044412b8c5e983b03446294c1b819602c260cc33d0996319a60bc11103d61c7a60ac07503e23a52609c75f1fc9302628d8c6a980f316462a8c5b03ba06f40cb89aa980b094462e469383e61a4a324c07521790aee0d38c6a801b0dec63040038a321924001800d0575230e4618ab39566465c465c43b086a232a513c561144d300e5428aed20622c22513c55f144d2b8e219843915c5300689b8aac97eb10ac4a74a37912e28da59fc4210b612cc6435890f01be241258cc0bf1e99219e1638fde839b2c6411381cd10cd2c6611482271df23d2c2dd825d1632087c5d6434196ca087c59c41cd844e16ec12e8341039a16fc11380ef1632087c59f8bac8683)))) (q (q (ReplayFast.packedGroup 6 0x1cda662c2891ca5321e2f582811c8a17c45504afd8c860a247604a7f9bfa3ffa321c94b0906253a0e9c2f920cd041653f82810212074c7d584a7092e0a046528afd020a0a0c2f586431c8a321a321c5f10d1e2bf47d584a703a6041422c82830bd63b343214c87918625244ba8cc512e5190e09880ed1c3a230c6838ced199a4a64743864306fe431c6434cc591c224da661cee10b1932be7ba926c994b17c44144c9d9a523e5a641c28312a93176091893c980740c4527ca4f12712fee0fa81f11a892bf673c81d38be20a045504105850217c40e9810515423f2a082c10503a60c4493c85f107ba31242f78a44955b2a847de4a9d90e62a0e4a3812312bd29fe7d584af07ba17c46248ee10bd60f24362858c94f7153c2384a4f81be21ba522c4e724bd074e08281d30bd617c414084e710523eac25384af10320f2441748e185121dba414c109220d074e082836f0502074a1b9ca45149e428c53f41d389ce143c7e18fc8820b157c2f185eb155a041421381d30892112c83e837314de2bf45418a5905ce17047cc43738abe2ab408281d320fa178c213844b050217ac4cb9031153a229c8fb8c0283a704142138aad05020a0c2f581d30abe24fc83e88a70bc6300c47091f714f5074e556810507ba0a0c09880ed0abe41f41b7844d06260dcc6528cd7106a20a40e98801195e06645fd482999ae33147a5819b17f50dce2f585d506de17bc1b989c9000643e40eb87a30b1a082c4148b09849630fa550c41b1f1504167d584af094e12c41ee85f1189217ac14182810abe2ab47708aa10d1e125c082893f20fa31744708b0898bb41f453d86890d4a37f44a88c01a146266253dca85180229ea082ce1d06de4834189855f049e093483e80ed190615541e680c70166000c1b98cd1193a33140828cc295433eac25884a7092e157c140828301fe43c449f855f154224ac4a892dd051249b44ca86b90b8a31727d5c5f105023e2e0848f8a955b17c41408283155a39e673c8fbc9f4304248d94aad8abe2ab44cc8e3d821247ba57eca85114f15bc4534aad888e110c213855f132e263455684971f1603fc57e8a471803294473188aa95fb157c7cb87510d662bf4936893e95fb157c4a84aad8bc638f47cb4aa18abe2662470caa1155a2bf44708c01150608c490a44b389663fca7c6c10908ed18b64af862d12d93a160878e849c23157c7084e638246398a629c10f18a5301e0178c069f03120c8d646f988fe1be27b7c54325f92bde0c79004881b123c20648398c322bda264c4c910713dae24992249a4713b46914f4d828e4aba79fc0b5257d39d61138e749e7b00a496c4f1d888a3eca787c48b1f193c161ab906e9e070f5c972445b8bba116a3a5c5b70e95168e2db85a29db316dc8b94ecf8ac24462763c28324a53ab611d91e48de7121437949f38a8227ca753c5570aba0eac88e4e9f803605c40a192ea9d3b0d2c7854e999f8e1054295852e9d27012472a4e85816e04a273cc0e901da012c7e542b1837e4b32156c2ad056217ca433c33710cd38ae1668e848b971214176842b0b951c9e2d986751f021c9c2c88e2a9cc7494475887129c7315d488a4e31a22646ac1554e2d824610b484c41538306054a206c4510819384624391a69af70cac6864d2d8b6644ba42bc5bf10ad34a675892509a4f470477f4323850618641914ce599ca41da1f8c3f120ed339616f91750ea245743a74cc980e2014405a90ac990716ec61685b086070c0c2864c7f8926102a345c0750d1531d60db815284c735141318d5098db16cc7564c6b82be318a33dc2870cf531a62588c6787ba3e7a317c5c104623aa462f86a90d4a12f43174647806a0bc4323808498c716e439185e50e521abc6314c658ac2058439286a718c70eb42814c6189be1644829855889770a2486e8f970ede1d6c25d8c608e2710e47cb44bf8512170438985fd0ede1ddc25f8c618d9e4942389c49709763e2c07f8712951b3ca45464c5fa07a3e5a62ec7770bf9316e241918698b310d47cb412b825614ba62bcefb0ab9315607a8f0098a703cc94f4c5183320d1427e83fc986716b411d92069863037c4a54c2b9d52091c06f893898470f641b392f4984310d424e906a983b139c0b685131d8e41a24e4c9c9183a276260fca5305da295260ed00d13920b9c4e749c99392403260dc4e70a1e14340268ec4983315bc88a4c09833213f4030909705e912861c984bd0941301e1a18ee51d32309a32bc0d50cad30161c98ff08fd301dc3f44be18cea165c2804b29836645b257cc61102992bde14192f095eb04243474af381862b86021809095a3185c2f94abd8ade27a238bc49b0e2d28c62b1855f14611a462ae81e107521a4255cc0230372081c877469982be1a641234a7986ce3cda4f6c03f00d5072e0e5850291bb06cc14081e091b3057c1188e92878f185c1e348578c2e3f42428c5b91c151c4696e92e11c32423a372c56d250d1b162b98ea68d830c34870467d8b2e381233dc1a304c919e633c867b10a2170c90f8af28cf319ec33c875c8cf719e42e085950b222bd433e8af714f227b42a1815f04821aac39485050a0619ec2af8abd07762b4234cd0410a0919ee17586990cf513be277832d0a5919f636085c10b862be427289ed0b7a215c46c852d06562af42a380591872419c707867d1881) (q (ReplayFast.packedGroup 6 0x1dbc1508fb90bd60a0c0008427155a125c09080fb1cae0c1414484bf02051dbe00084270be217ac1df83c505423ee41418aad083e048407d8e0f1cae1dbc1268253060a0a246658c3b01ee44023b7c3130bde1be627385b08d8f0aa47588e2e897f069c85d87c68207040c2864449851208b415486c71bfa39744974305895a220c4c08433133d0b4e42a8980824342cc09042a181da3c0c07441dd835e156a090cc8700020a0443789390866250a07dc28301f6077409082d321663ee406d85270542255412186af0eb638bc4ab42a1824203ec15082d3845e41b2150c28305020414000842701f642cc0dd82a11422149c7dc80db03ba0b4c54f8e4b060a2a3c2a0855f151a2a2a150c28305020414000842701f6149c7dc80db21660774169823105410c160d38001084e03ec85c8f0324e20bfc01242a1820a0a0454f82830be2255472582a112a20c144a3854711e10a862a0855f128e3ca44a4412183ba0a0c14080fb21663ee429382a102410b4e4aa893305a6253424089491e5208241fac9470a822542169c9551cb6255a150c0db034e207c41d8e5b1079048609080fa83bb0a0c48f41218002109c85c8f0305a60f147c8907a823b17bc61c82ff1d2503ee141894b216603ea081cf9102d2144a080d271240d03ee1418001078a25542178946802f02d48134001802e0a0414185f10bd600043c980fb0ef224c207dc91d123e03ec859892e81f717c42f581028003005c0828281050617c42f58799097e125c000828701f61dbc859894281f7005c2f885eb097e0a0c14081050f32125c07d88e102023ee44724101802e17c42f58283050204143cc85f500020a840ff8f9501da0f5c7e791b91d66077207dc0170be217ac1418281020a11246438aa080030a0408284bf0bd617c414180170f3211240dd8ca5190e043424b80ed01f6040449d89330f2a269c49c8a4f023a04841e883f519a6327c37c84230dfe0a2c66d86af0722090c9798001046a1fa2080caa10202239207dcd0f194e03ec1448c30994b134425f40fb9276269c49c8a4f07a203ec1fa44bf8bd617bc2f88017097d2a864a6894b18623002472d0b315411e6665288e50f321de44a24ca58f6a1de44c548e5955a12b44728981190f3c0c0748fb89807259c2a08998955b4b5409684dc91cb215460044498efa21bc22488830ef312b439fc601095f406c3024449a166112223cc87707a211fc35986f70e0a099486f845f03460bac1ad8f1910f91126438888102073274470811b24e5005e25b8105050206ec225844908861cfc23c85f511ca2a842e08e4902021d443ad887910ee21bc3bd877910e612bc35986f70d9e300486f80e104620a2462f8c9d1d72040c17080bf002d2a864c483ed12fe30044a141018b8239243a886a7185604044d38c03127104062e08e490eb61b3c3a886b30d4e08c41448689195e32744708eb904ca37fc06f861f0202048424f81ed02721eac34548e5924e24bc49289210b8239243a886f721be0b9c1df89228b9f0aa436486cb0d4e1d4c7c744798886112422581050bd611e44938931125e2494490886d095a1804302820d11ca173c2e19073125923964928aa10f261d4437b90df05ce0ebc49144798896112439f8443020a0a042f58479130224e44bf87af095a18043028231041a0a1c55688e51c921d443ad86a70d661b3c1208265054e05540d1820f03ba0e8c06380b091cb170c4724aada096170c839897c88f312dc556898910f224ec33c847920952ab623f8aad1806250a556cc01155a0fb2600d095206d2ab6118847f096e40c48a580e101be037425686050ef61de4439828715421d443ad86a70dee1b3c12090df05520a9c17080bf0d66005e1338265020204e400b4aa19cbe2396839885c8e7f110c2258105050625344a58955123e21c423f91a2897f4b5487384dc895f220c4368caf10dd0fb64728880820b0a047d0810486e710ac4924105990e0a0c1408ca5020a0f742f88cd708e6125c1b983ed133e44c46528931132625144ab89810bba120c2158c5b0e6e3894755916f0b261dcc0aa899d202a30e460043ed86e617c466b868f190e0a0c1408ca5020a0fb473c84450b66264c4a289571106259c2ee874306ce25d21f6cca5133d0dce66b8c8705060dcc4aa85f107da0a04643894315423ef406d8289132224bc118921511010fb62f883dd08e6321c1418955190e25fc0828c87092e264489885d9150e1cdc38c8e2d11010dce2f883dd19ae11cc24b81050b660a0c2ec837307da190c39b8773214e159c2578c4919850fb61b98283050224cc2f8828107da036c55643ed87da0dcc14184bf086a247c118873f238e3ca44a3473f8bb2041472544bf86e60a0c8fb891e87db0dcc141894e86e716cc2ec85f107ba335c23984970d1e0a0c1408ca5020a0fb425f83730ee61cdc1b391c2897f0fb42ec85f107ba335c23984970502041448e90a305121dcc39f8cd1238624947948921086a12ea1f6c5f119ae1a3c1408ced07da121425f8367126d0fb667685f107ba335c23984971a52428c11888e10ee6109c353824301b60fb47de89789a530a0449e4ced8b6617642f883dd19ae11cc2578497020a312439b8773214e159c6614c0189fa300266bc2810211330e2f58cc2998b21b44988929198a247a668c5b7231e) (ReplayFast.packedGroup 6 0x23ea316c001131a18b42af800112be0eec4b6462d81f612fc11885dd0276000408286f9203246941eb86891baa1abc33c875b09021744213862c8df3150c72591a512be3ca44eb462980663a4431445cf8b6642d225fc001050224f4140828312660414140800101f604ec2f584bf087221ba25fc93b119e12fc62e886e897f173c14386f9209a090c2e086ad097e251237cc5951c921d6438e84c31f7e125c30289448d1710ac81b40fb800224a407d8449887221b207dc105124e1e4c000892905022474141891f23ba04ec2e48763126204c4436825d024603ec6518d07088a03b209dc13b0f261a2c000813b0b920a0c22488d10262115c3a285c90506247c43681230df103ee390921f01f6296c2a389b8889304ec08284490e4e249a224c00102761a2c3a2810523ba11241418a4d114a048c731843914ea1c84345813b0e361d0c4d94727827621b409d85c900021a2c3a288af020a47742248283123e048c3b189310e4e1c823a2ca6d0c9222a23a1c53d0f8629c2393c13b11da1c6c29e87c312591c6e90f871b0a6a14f44db471ba3be2a02345c5f10506041400080db089204ec34583d70d82104417d8fad084e1b1c03e807f101e3cdc40888090ec62072363d241004a13d4836468b850611242ee813b000204148ee85f101b6488c7d684270d161c6c5248a4b0d8e294238dc5f10002036c224813b0d16488c2ee85b310da2484494892b1246157c3a146c78a82157c393468b87ae104493583110f261b2a09dc0db050617c409d868b0d8e0f5c208926b06221e74365d2411f2241b2363c2830276252c1418105027625341e8800117ea1a2c8ec84490462177436381550a2630e428782df12a6137c2e185a28d8f0a0c09d800117ea11241188ea918be1a9435789570d621d6c72485c30cf6254a345c13b08920004141868b17ea2544478854302be48c2345c13b05061a2c4a882830276112436389571ede23c2363c5f101b63eb42f5856f08361802345c2830276252a230c5c30a7a17321f2c2890d8d04ee09d8105000217c406d846124464694224868b07ca44b2345c5dd0b6617ac4bc88770872048c31787210d4e1cdc754815509f644344bd462f8e321b2409186cb1ca50f9609d8461089208c408283e30856037c43c877d10d20f9442e862f0ea217442a187c310f918be11886b30cf50f962e1853d1c9242843a8815502be1bdc38d887c8277036c00085f10276109c7d683e5093f264c215898087cb036c2f884271f5a1124082828907ca10ac31788f7093e126c4bb449f8512428c85d87770d9e065c75c43e58b821124144800101b617c42138fad08c208c42d987bb12f20f9447d8f6f131a127c717853d0f86263a24fc5dd0ea21d3c35987451bfa099422dc1a318c104ee22482310b66000408281bb0f321ed43db89930512170464e88e11f2e127c62f8caf021e1d443ad86b308b61b3c132813b1d72079c05f868a8f6b041400084490f3211843b187cd0f6a174472485c3133a1f0c8e989988f8749c40e947b58892041400087990ec611f43ac871d098e000414192b68f3308c43d887b31306262c1448c9d11c23e5c24e8caf023e04943a8875b01aa041c35986cf1d0e099477a8eb88f2b26140af88f88cf717ac2bf86030cf64bfa3bcc9630a7a23ca3b1c49b11c11c862e887590e3a17ac7c286cba516130a25fc71d158512b62a388fa88c3036c2e480010be211842138fad1185118622485dd0b66041423084bf1cc6048c256872108fa1de41548df71f0a1d8c36586cd09f61d4c38e89611332130c72f849720e626523bcce63050e1de42e88e490b861e542a089671cc2258a3cac9991cc226523bcc12322a11c864ae89851316150483f8287157912b625f846101b6000408284ad0e42469423e84851f6a25aa390c1230b864a0a256c12301b6172400081050be217bc39083d7082249ac18884ad09ca1de483687b5248112b63e184ac8ef317c41eb84111f5a0a0c0008131020a0a0412e810d0836339c684845d1ffa3412390c2830262115c37cc25d1a0d12fe23084490462036c08285f10bde21e443986f910fa12fc43b872110ba13944348dfb0a8e1d4485086f702aa437c16f85108e4314ec72f90a10ea2055437b871ba412144a25fc77d07ae12fc20846f990e615045f190a088c3000489680db0be217bc4bc87bb07ae1044230898d097f0c4493584ada4821be2230c0010892257c118854108c24282224c001050224f414081050002233c2f882831266112406d84ad1f5a111449a85eb10de048c49d84bf098638ec38d872112821d4c36787131ca625141438e4c897f125c24d89450c0a41cc14389410a763e12256c281123a0a0452744498be20a0400080db084e3eb449c842b12790c162b784970c0104861d4836c81f714f491a40018002109c182812101f6112414483cb076e395c25f84ad016112fe14185f10bd62ab424b84be8edf06142bc852e895b15e4661430587960c14224c5f1078a000421385eb05420a0c55684ad11061124218896688933ee44c04305860a0a847dc85eb0be20a0c0008427155a125c09080fb0512112442e907d0b8a17f43ba875322ea42cc1f64449824203ec2f88001084e17ac1e28283155a125c03682a11f7242cc880828908922fe41278bf6889303e422443058be2))) (q (q (ReplayFast.packedGroup 6 0x6dc41883e1061e3ce2468c30d02e920c67cf8367091a0efc1e188310d8a06d42ad48cfa56a3e7c1b382730ab60f0c78d48af8366475c0bf484b909617644b348a78622420420847279182139c42a87271839212e42588838c16229a393c16d061e06dc136872682eb05d418b487f9df616c2205c30d081512be255903b095e21ee2558fe090ab12342f9484b8bb6257241ec4f3255120ee0c1852e903f0b1c178481d81be412a408c48915a1203e2458fb69013116408347e9871217ca3ecc5db24f5172e2af85ca8f9b157c2708e268f8f138490147c3a14a16ac7cf427b836e09ea0a7c5b104ea053a29fc7c30a7e2c142a28ac88a7f14fc29c8ac68f87274c4fa853713f11eee76c82430b3616848a647b78bc640b23dac58d1ada435a14cc57b053227a23d7c9b513191c06380884a8587179c2f782c28f3b0e94616479998720c62236c46d074e0b623c9c48f08251df66fc84108ec7482c012474587de00e417a47278b620f861f080248c27122430984a7155912be30684ae875305fc1d48f828e4301140b8471b890a23ea37fc5d90bba2a8a37cd29924ee131a366c2810366077a358c07d223d09c61388108843702f40cd821b1ebd0416270815f02091aa62df8f2e8cf719ec480853511fd19ee29c854313351986217842b142d19268ce89bd02ba057c503431b80820c6a316c97f090e25ca30fcaf1085a2c0a263c02b017603cc02d44c580ea079c74a44c38c164a3a081c10324e20be21d9c1b325210c162b0821502ba072a0cfc19f15b2158c51d419f8ac2157c512413b86ce3d72082c5390a0903ee14080018be217ac082800101f60ecc09d819f23c226444a184c712fe0c148bd80db0d121a9c36486ad0e3a26448f085eb045a0aa44cf82870c0a125c26243059312250c7d684271102048c30f86cd0e3a3efc2618305133d187e0918e5324a20a1c55e899e898f067c07d83e307da067c07d828112860ecc26386ad0d11131e00080fb020a067c8f0898907a21bf41fc82df132240dc89583b30502250c11885dd1c960eec4b9855f1e72265a25fc5c5093617f20cfc4c7097e041400085eb0502067c81a91a502760ecc141813101da18b430f83330c9225f449c88770a7e048c21b80590cc21a9c3448c2b02aa057c83e85131d5e3042330c1230d9218bc37c4649876604ec14085eb206a12fc263862d00020a0c09880ed0c3e192443782310cc21bfc357824102aa057c886887c8cc30a041d9813b0bd640d425f84c70c5a0004141813101da187c324877d08520f4486f8f8105be040c43e46498852048c02c920101be1982316c8ef10d21f6447b461f8c3e048c316902f085a037c1188ca7089a24d2316d20d12b5187e9068872898f04ec25f8105000217ac0cf903507660a0c4c388f9098e48344ae44c792ee04c407688790246037c8c944bf820a000414083b3130617ac81a893d12f244b443d8c01086248344af413b820a0a0c4a685eb050603ec25f813b12a912fe2f584bf084e391407d8c82897f0a0c14083b31266450c60044ad8bb6177452143b3800224a41d9920d124247ac4928429020a249c1e887930506247c8ee886d02464aac7c083f312560b7c0814479925221b4091891e876703ec497419f820a067c43c8105033e23e42f580fb1312174c4ae8283129a00044c18927050224ec118812300b204c41d9898502be3aa435486a505121ac433d898a876717ac2e98c39206a03b44f6861f17d9067e07d8001020a0a042f583b3127a24a44c885d312be21ec47d8059033e263461c9067206a39140aa82df234a25e421386492059067e0af85451d521aac342819f02ee21921d9c5eb05060a0400080fb095a12fc23e85db08f2174c4a187c70f86265c26383b31c49131e2af83bb12e511e62f582830502000407d84ad097e131c38d8e5723d621bc439877d084e487c118888309360a2423c87190c591c6e2f5828101f60a0c00084ad097e131c440462d88fa39a2263c4c7084e10dc72b8964898f048c31682a9050e398426387190dee480437c91eb128649444cf46f9927249444c044c788fa131a316c47d0d921b3437b871d24023efc261849720e6267c8f58980897f24bc48e87930ba6248443684370246487c4988cc521a63efa256c933123e25544a78231123e21c4817813ba06a252a07dc001050604ec07d84bf0c5a12b44a788f1209e37ea259c2cd09660cc2256c0fb027612fc34486af0eb618b400081050df246942568dfb224e23da256c4ad12f210bc2e846f981f604ec25f86890d5e1d6c31680010df212b42e8843b10f51be61eb80fb027612fc34486af0eb61a9c31681050bd610d462c85d11cbe069c2a086f90e362674317887e8e37069c38d921f13311c6e2f79279187213940b4924a8df311f44c5921f130d18b607d84bf0276000408282830be217ac316871b0e421be4393474390ea157c43e47278d121a9c364895d08fa1c9c72988728e4f1a24356871d050e0a244b38605092e1c9c54e84c28e4f10e44394721827603ec31681050002469489384bf0462177472586890d5e1d6c3d7895b0e4225ec3e1897d08c223da390c55f077625a238dc62d01f604ec0008105050647648938947129617c437ccf45060e03a4911462d81f604ec25f86890d5e1d6c316800112be1eec3e1898f08c2) (ReplayFast.packedGroup 6 0x22a23becf11061622b40b4877c958701f403c81e0957f39946124ab59246120449348a985be203a138c2710b612296452842b11512abe024816e955b0aac07981a0916f450c61888b6955746444904a7b94f625aa551c0b517c920f62dc91ba8b9710ac2e5453f907a14fa309c44b0c250ac605a82b08cfb163c33e4aa190763e6a457c281115d20ee274883a87b70f6c7b546918d221562547c5b517c123660288e888c4f014c31347398bb21ce2310c0510c4100b60168c08839715840e545438a86236238bc47d0e2d2a3603c8d4c8e97045c95342e785ce1d2a33ec5df0cf9128608984a08caf03dc32b4a8b817e305a251c397094528a60688afa9437177471246618cc2286a50ac95110fa048c4c648d38c2e3e22330ca150cc210d451442718b5e09c495941d5885e10ec469409383aa024a540c0db101d263e4be8483131d29ee23e896c93d3249424389228af715ec4f44a4f87920a62521d1b5159a120456f49dd93ba14d42a189c4919b2b8c46649f39302121c4ba49df9296121c4a4471b8e3623d22bcc97b090e25ba299c5790a65151e2a388f6906f27cc41b89de911b12244464a17a372078a061c0c303bd09c62558271220927ce24188fa93c7120c4c948db93c6076a446c5ab095629ec43d4529829214a2445d18f1249205e20f8e228ef30a7c205418391b6060a2bed139053f0a7c2be89e8862b0bfc18a476f89623d4a2a3c48711e913be01184ee8a57142c3b144ef803a13ba294c18703fa076a18ac4e5062214aa0c1c315078a0c540c1852909ca1dbc8fe8aa2864b052419244ef834e0be47c8850c867715c43354315862a060c19d87791e390cee18a83b509de0cec2e48183062a205c12e854706a63ce240bc3150c320f240d38e41102e02c219dc33b0a7a22344f9843911152236215888c93e72b9429e89de89df060c18a90671872069c61984ee91ff242c2b189588ef303a402488fe862b0c54294c5290ef1278e8c081de91ff069c472c5130a1e0c447c843858c320e1241dc2fd0a19151e09880ed199a341c42e853d10690c8e8db9301064514a62a3853b11fd0c562e48315030513be2de81a714ba001c545438585060e148544315a0ce30e402684e50b7a069c41d831524f20f5c92543158b7a0c541688457255a13bc1968529084920ee0d390671872013417e92410b7a13948fe8763107615e476b48db8c16069c2b788e4919b236c21588cc9393157c9404995891217ca0c1c183139223f429e899493bb2aac29e89c2939f052473581da93970e8c1e488a09393172433d41b9804606e2499c33b0a7a14d4571888e907b27cc49989f3107a273a4a0c48b15e9238e084848b148522fe30c81a71c82278c0584183830618640d38a170ada39042c647b5815212d2390c0c7249915de2b691b68a830f5c2a04575888a35ea2a0c445081d14be2df83d90b6114ae2df8df92495102e1da93028537010c0f14255853602c20c1c183076a09521fac0fb03c1095612a818507ea060a12ac183065609521fac1a7260509560d393050a6508a60ed872103bd060e29583d70b7e060c1148255187d08a60c18567081615d460185c904ba15dc6ff828704b2443c20e852e8307069c0c1921f1805060e2e4825d0a5613bc3da82290836060a114c52b09de1ed4114825702620fd467f42298a66150411447b59e06110c83d90b88a5714ac20585c908ae0974297c1311a0e0fd61fa88350a86151c4a08abe8a57102c3da852f0b92097445f841704aa0efc189852b13922fc461f48bf8ace22fc6ff828704b2107488748bfa332300a3dac3bf0a5e46642e4825d0996150412b83130a5627246d689bd11c62a0454689dc8a831074299452f877e102c18985c904ba36c44e4852b8a86151c45f8aaf156a2a3452c43179e060c5a205c4270b922a842a0840b030615d42df852904ba14aa294c52904aa4814752452b87ae2ab4884848b25ce3ef20c1c52b030613bc1eb81a704ae009473092e30916384a295c4230a65102e550854107ae16fc213842510ca09542954229865e0f5c0d3852f21e6102c05892e30bd22a3c11484930f69102e0538a4f151e102c78545418b921504577854313952ab612c8423221d15de2bc85771547069c7b945418a8e150421789e0954321940c281a7153b0f2c1db80b094e7170423e849b14e52a3e2f4858c951b121c8ff4317862e42e2545c5ab084214c2540cabb0a822bb2471c8e30a822312526c3d9149912be24484ae94f311fc4c24a4f83fe0804095473f8c1a1cfa526c5bf1a4d253e4a7895a94973efc143811b1d01292622190b894870f648e84a25873639ca40ec60312cd160e219881c8b0316042c180b0942f160484283a51eb92846305903488db182c2b7846d157927e688a857d052e409481f8f631d01274627085c313a1275e21382df01b63ec24e8c5b319c920f629e8ac488db11b441e49b192be12144ac49a3936205844d149b981a20b024dac22b0533421c14c49638ade0d9c53c9297040a2af2414c4891051253e241895e9283048c45f45cb890e0bb42e585910b26415487248e1886623823aec56f0eb911b6102929708da38fa41ecf37107a4a32499c5430a6a2742301c56f0c16130c80e860291cb130c301c6031e561802470ce11229d11b616c846d1e7520c627383670aba)) (q (ReplayFast.packedGroup 6 0x1f448e7484d9316261c3e8ce470512068c39d856725fd113e2af89ef11de27442df847b030640ac1ec88e9109a113c3e892e301b6396c4ce84ed249521362af89ef11de060c88688e3084e17443a8874f0e4a37f4280884d08b7391c144845a8f570b7c52491c5159a2a0472d478f93e624e43d587ad0b82391c14483e50c56079c0d490bb0e7602fc745839b0226192a11bc55f13de060c53b85cf05be036c11b880f153e11ce5628eaa846f157c0c18a7705da34b44f34217830629ec4d981bb11da180c2af891d1356317c23d8ab50f221e3c49883d91c5e0a241f287510eb642ec39d86b30d9e125c1cd81131d7211cc10b821301fe192c93382691d1608dc0d449b38abe060c0d68285136627bc4eb846d0abe330c4d28a7702ba0bb450049d78abe27bc4d585bf151e24c24d9c9d713652b162138fb093af060c7dd88ea937b29dc75589d70b9d26ce0d68285030626f4236855f13d229dc17689b288db182c23649bd830626ac2df89bd151f157c696847b15a2470a4d5c55f13d234b44d58a7694f706b453d855f13de247a236c5bf25e211b2546c1a3186929ee0d688f094ef16cc54785910b1e408a51acad30ac628d2525cfbb121925be4b78914937f15842af89fe935f243c243890c8b9f173c2c7859b1ba920c64608830934313d463a48e987b22f82278cacd14f5054e2788152916713cc474411d823a419a393c5bd0e4d00b61a2802c818b03145464015803200523a1cec7207e031c14c41ad9832060c0d68743134225d4481855f13dd20e62af89748e8706b464e43c191663174615801d101e0f042d68b28878305fc1d4836c835b26bc4d083c1221a39d476381a3035a1d0c525883914ee157c4df88f49497300c57a47439c5e1d6438e87510d66472456288391a5a26343a1893f130a10e45258f14835b06b41488e811c523db253bcd2d14ee1c6a57acc3b137f3dbc49b49af93420f0473a8ec7135e2ddc64f8af50b8221d4651843301be160c8b2815f137d328e54c8f6f13a9327e5bb83c113422bd4601c55f13de151c6964b778782268473a8ec7135e44345628af58b7e2bd2562d07d1cb624fa4d7c1ad052209e47408f6d09533d641ce810b11a612a42d3847093570bb453a49a19262060c1e089a1135e470c4d549af8506215c4f489ab958a248a4d0d10d12550f068868c9f0782268456781831f7627bc4d749a58cfa300c63649a192620f0664f910d13560f044d0818323e232bc48681830abe328a4d0c183091e47c42df89a1134a3dbc7198ca4934347c4475855f23e22dda1e0cc9f13420f040c18e2f19a21d421e0cc9f135626840c189231c5e1d4439285d911da41641e082df199a24824d0c9ff0abe2ddc4d049ab993e44340c189ab198a47c45bb855f1219331666181831c5e1d442ec90131209327e8868999221a245466281831c5e1d442ec85b312de321c64f4cc5830644346624cd39f7624c2668c5d92386404a4d5c547135533362278fcb156a404a665c2ed0a1133162bc896f1a59330e50189e8995f1c6c4d54a779a5a27bc53b4ca58c3217ca651cd2d13de470a64fd1c90e6d3276886899896ef27bc4824a3396ce2ddc0c58b248edf43b469f43158b7a40ac1ec8fcb1d5a0c52303c56724fd12c62458e3d09621dbc8ea854f0c0d239646088e48677139c2ae833b25211b2e2ed8a3285ff0c4417f86ca9907109c97441538476054a63ec5631245032e06581e2910715bc7d1888324ad317e69689308d230a040d9869098bb22cc02388dc918b176c4c541d583aa2aec21988c493b310bc86f49ab8b8217647178c6d0ea226ac809855f134926ae4d5856313b1231e4638936815715b427685eb18fa206486b401580fa029405580ad20f2019400a4c4780fa00560d380790029130e77084c2802b00543f592a0988b060c2e84c439d4238d40ef4c3f9f8e42242ad436386c602c2049c045012530ee47e88fb11ee172c47a4c31906a342a110c0a70442081446d838903bd30b60ae8be28f9b0bb43e641899ade34fc93781891d6a36a2573c0d3079928362ed85dd14190ee61dc925495ab2b9c1768ad48ee316d43b84c2b9166010c46e41ef83e207bc6b14c178d8a1562567ca27159d2fe65fc87809813048c4894c038b222f8a600c4e10a41278e4f1898097f316ac624446d8c1615bc236860097ef243c23f891097eb15b427690209447157c2b08a2295b725540918990959f2b6c2b18a3c946328c45674bf1890e46ba5f2cfc71c2a155a4b7c56312dd14666058be51a01145e28c85171ac10fae3918fc1202a1ca41f54ab989e62ae447448b19162076a5f6c48310ed2f9619c8d0297c716d48b54be189160dac7c645858b0a4872474c3650ab9187e30f88e88ebf0da47aa4317888629243af8316960b4b847e34b039176231424d88bc95bf31146e98c4315bd226e276906c9127224c516843111352bee21d843713e113ae275851086470c8c80b4af5891e186a577caef0a32146c6de4aef9aaa145c6af4ae580960c620f4c1e915c90c8e81f832295db348463b81c11a892b9605e818f043a3b2c02d4ae3814e04ba56fcdd3188d2b6634181a08e5f1cbc2e64acd890a12044c14ac9926e120449d4ac7924e11fc4924a7994f225ea562c55f1a592a3e2e688ad8ea21d4c3928a8e8b3b16741fc48a981b6) (ReplayFast.packedGroup 6 0x256a334ccb517fe062c660463d893a1a4a2cec5b70f7515c6246836707ba20c47c64245848a45e435685070dfa167218ec0df0f6e0c7228ec0c900d911a623792a8810b0b241b88c050c7a02121b4c5c30f8e45d2193c0751e650a4679383271b6e14746a9427984f23f640da82390cd20a4413f846906d2390430c8e8d05810da6234827906d2042a234c27f1fb24a8c1b1801b0c3209e4148861504be15c42d285510be6042c22c92f110aa11a407681ad13820fb46568cb719663b4c35f87408ae309fc7ec82390c3206d433482910aae15c472089b901610d8e951924325460b6c30c827f215209e4235836301520f0c1b64363847219a427383631341270696889c1259e478c50249c98c3216324e0c9f5259e28ea348c4e70366144c348816d18b91cee24180df085a18bc366c6a70dee090c2d091b08a87306c94843e58512150c29a83e51c8e3eec39d90bb0c5602fc08981f3144905161438596811709fc0d982271cea1b341148547008a051c11e814518ae0ea40459090937b060c8f849b38b6a16e452c49af94be3aa454b49ab925e267c4a185d712a923fe47f8d2d12cd268e0b481670049187e24f861e93430e7479c866b1e72443402685bd00fe0b3c522418f9342063c62581911851063e0cd818f1ad126866d18c37032635224c3ce230009030e74082830185052e1058b09029525be02a807707223a52474ca2b234229ba1f5c3eb1345238e0c189a4919f288c51a48a391460cdc1a28c0e9197167c5468c60918f16dc8cd48af8b723792454c0fb1e6a078a22dc7510e9e1c146fe845a898b02e426248a586fa17ca0f0c1af03c1228e688833f1819032e75080cb00d922466fc840e911b014402a8c3c910f35541cb8d5a857f060c39d42bd857a0afa442d271004a05a4550487b8b5622d46fc40c38186236a426c48d1fa520e67fb8c168fa3139c8ea452f89ce4812192c14106490f661ec848b09ce14bc47488a724811d8e286850f009a1d8a17ec2fd061e49023dfd1790a111eae4fd853916151ea62da89c8857b3b7c15e4765a5c2381c43243eb82be05744fe436586ca244a0bcc5b507d504fe0bc813e871b0e343b2478f882e3c7a3b2c88502be22423a6d0eb07b516661758a608b0316d424387cc88e715842c041dd81f60774239459784723dfa2c0c16117c50fae1f585970b3241542834363982e1b140da83630aad0e360b0888686cb120c48742fb8b021562010c01900420c6462741d1892622cc17d836503a20e32365c5af0ec507660b9814303b1181e1b280248c0337e443f45e18a8e3a4a2e7d0ef0ab215fe0db80248af32294219843914d9151e011913c8a4f006c0d645018ac230b2261c619050611ca258cdcb0a3a3592257c5b50ac2058470144ad885e232a0eec367091a1b0c2c381dd227112a624b87c284db4b84136889a88e721542d290a508db15cc89c4225a3ba16d439b8225095a0584506445ba5de181c832429386ce05fc45785ab119d022e0d98f7f0752022c14943f1a0ea308a1e0c56724650c5e0aa889484e308f44d040c587e203148868317239209c40c18d2d133212c40c1898d130a176c8e68eaa84e309c41f884730306031488687bf12de03ec1e0846d08b511ce88680c512550c5e1f8910d035a16fc42b80fb050a08e41e2831688b724fc4cc82890b82391c8bf862a889f0f144b043f1818a44342bc892b10fa47fc4bd4271835a44340628950846f03ec142421785da0fe2062c0c5046e085c0c183f0846f085c11b80c504e2060c22d89ef089e177438d89bc889f231c2278a771152173a22dc1831482470c53285dd1d5610e4451427184e206b410b80c508b625d43d4846da10e130a22dc28508da289a138c561042e060c1384237846e031410b852712e9113e56489bd0bb62a6a11bc0c5042e060c0d6892309523eec1e0823687e30f0425440c587e2031410b9183030625b44ba89690856182c2b785d10c021d6424b874c87e303148c1844e818b085c0c181ad08e627a44ef8fbb135e031422d89f30bc6060c49b8969220621ec257857f084e25c41f8909a818b08e4062445b9c5e1d3c6fe85c10bc216cc49b89690462396c22d83e90c4911ce10b8183089e11cc11c80c50953292c49140c591ba3e947bf90e909520312239c18308e629dc49b892312d217742e783ef1d5511ce3ae8838889f085c0c185c11a5a15842278239035a25244868f7f21d20a1c107862a889f060c6968561042e09c60d682379c5e1d6c36787510d4e252449b89231d7249447238f6f1d5202fc3b24217842e08dc14e8abc846f085c11c855f030608dc2408271089e3eec239907704720f04488891709da14ba239c1831f76120424282df05d20f044888913222e242a227c55f030624c48e18ab51c5e0f643a88725089e140426f852e889f0b7c1749045124109c66618546846f085c0c1823704e2060c2af83c114ee0b7c2e780db101e3eec69686cb137909c62af8c5e846f060c4d581830abe34b44f78a7705da279a10bc55f042e27bc11b844f0902151c38d88f90b7e0f644468270889f157c10b89ef030629dc2e782df05da036c47b844f0bba11ca227c18314ee0b7c2e780db101e27bc4de85db138108de10b81830abe29ec8f6815913de26cc0dd82370902121c3c788ef13a21eac426844f238a))))) (q (q (q (ReplayFast.packedGroup 6 0xcc6128f4b0066309400b8d5901ea3be465e406d802e01b2019c0f91ab2107402b80f91ab2106c6ad80f3197a02ec6aa803319d203b41f1840721ee354c830802f058e03a4875804318ee02143238d5706de4952019c0f91ab2106c44380331ab6044c0798cbd0176005c12c816f02a231da0b7c07b0212042c12a836115c105466aa802902de355c73681511aa64a6c1b88de882df01c402880171cda05446a98f270dc23a54059c1e51d1d00ce07c8d59083603cc65e80b318ee094c11c8151083a35544438033021233a2019cd5b022602ec07f803282a339b402b83ae806700cc6748d51005201c46ad8051010a3c9c6ab86e1182a3a546a281f90aa6357a059c0f3197a027602180e8806739b46a9401781a6031c0668d4718ee30940a8803315ee005a019c15102de357c0668c2501a233ec0638c7701a6351c05980a516e200cc199809d024e35642628cbd05220bcc6a983bd868a3572179c4071c2e0b340258799082a3a4a148cc251aaa084e19f8d5c824f0d1c6ae409d822619a46ad8d59010f0cf405340338c6618fc3188ea3019a30940638c770052034467d80d31a8e02cc5b88033013a044c088810f1ab6354467481092002135c12f8d45010e355c7f183711a421afc6a940a788463552019c6370ce618cc31f86310cc605440668c2501a233ec0638c7701a6351c05980a7006632f48628e01024e0ac469081bb054a35147fb81431aa2097c7ee8efd19d100ce319863f02de357c0668c25018e31dc0698d4700660ac42a98d44806718cc31f80cd184a031c63b80d31a8e355c9848d5504260d2c1ef8d5306e23d6c1798033037606fc27b8d21155e3512109cd572612355410986370ce605440668c2501a233ec0638c7701a6351c57b8291096e3a147a78ce8852303446ac8cfb139a108c25e8d5a8427034467d86690522161c6ab82130779161e05980d31a8e031c63b80d119f60334612816f1abe05442138669098a32f414886330c7e02945b882d5082a3a4c33f421381a233ec33480b3019a30940a886370ce618c40288cb9024e034c6a38151019a30940638c77042608447f344c58c6e19cc319863f0c6201445b78b731c02431c9768129024e0ac424282111a8a154c3aa8cb91aad0a466aa816f1abe03346128051018e31dc0698d470522106c44342918c621b7431a84c51a8a4a6c2a98d5682a303346128051018e31dc014807101a233ec0698d47014a2dc407c80f31ab232f420e841b1aaa221c6ad81130b0e0a4431886350dba2a2c2628f27064235446a28d53058a1e3c0a8804b0049161e0668c2501a233ec07c8d5901e632f420e8e6d20c10a460598af700bd05be0b78d590522190a1dec4191ab50a460688cfb0226031c63b80cd184a0e6c0698d4702de35642c380510c8a159c3708291075f10748304291883a0a446aa416f8b0e354c0698d4703da03346128051018e31dc014807101a233ec0598343184e18c40b78d5b0736044c38f416f8166034c06680c718ee034467d85871aa630940148343184e174c319863f01f2351c1d78ce915460ac404186571aae35140dd8cbd00921554286816e875f18cc31f86310b0e354c0698d47019a309402880c718ee00a403880d119f602cc1d78a8b1aa2021c1b884d71aad09ce1398d44810f021c0df90011a890ebe05380a507320e546aa8d57210611bc1d783bd0f6a348c7e345d38d0618ca2c3c0d31a8e07b40668c2500a2031c63b802900e2034467d80b316e2161c6aa83990ba6356419e8c270c6218cc545871f0c7e35440898d5b0cfe1afe0528253102e304a341c63f1a8e19fe33f8d208ba7034467d85d30cd3044c321c41b1ab5174e2c38d550732034c6a380cd184a01440638c7701a233ec32286350ba6131c7368cbc8ba7033461280d315ee351a2c3c41d0846033461280d119f6356407c80d31a8e07b402880c718ee01c40598d5b097a0e6c0898e7c89cb2d0c2f94483a356444a1b2c15b1b650c3e0c18fba84ff0a7c05841cb88f6072c7e28a87030609fc1b2830f13c647e42c3430f84fe0d9423d81cb1f8a2a1c0c18e2f0b821d3c6fe830f092e17f42728afd0c32222c854848289cb11ec0e58fc5150e060c13f836509ca161e3d78fbb111513968d291830bea20c2187d1a5230611ec0e58f9f0f86169c2c385f284ff0c3c3d7847b03963f14543827f11150c3e8d2918308f6072c7e28a8703061e248fc89e31c5e1d3c6fe8c1d09ce05b40d88faf061e0f82241c9bd0f5d09fe50188368397222c2e9827f09ca263c8c1836f106e08540ad86430f5e138429c911303961cb435791f5048e08d4241464384fe460c15181bb050a17ac39391a489070854367868711be0aac0d080f302221904241900284ff1394321828304fe222c760883704620d944c791f50d5e1d6c230866889cb1394321828304fe222c3418e3913c51a0e76083650c2a2a1c0c1922d02b620da334c615150d139627285d381f60d92272c837037617ac2f1888b09ca1ebc00d89ef0d7e2a1c24186690a8a174c4af46698906222c0ad821518ca1a0c0d0819d00ae05dc076912d0cd11afe0dd82a30d7e0a12272c1bb05460a1411c85ef234a139490246bf9116056c11c81bb12f2222c15185ef0bd646942f1920509ca1ebc00d89ef12fe174c0988bed129e048c67c46939556) (q (ReplayFast.packedGroup 6 0x9d47c542639ab200d465e801716e20dfc70c8fbd04c60d2c1a88d531aba3ce461283ef017a351c0498d2110be13f44f0426386fe38641d283cd102203ec7b2405b9aae356401a8cbd184a00ac0198017073a016c13183cd0666017431886370dba1bac38182771d3a0a8213bc39d002e0f341998d59006a32f46a98f3907de4a746aa8e191f7a357403f8033002e02c40f285731abe0e6c2b58515126610fa131c035197a00ac019836f06fe0dec63b8d530686161a02dc3bf096e356401a8cbd184a00ac019826300b618dc38182771fd6354a13bc0351c1a3ef41e287ff09ce0c4a131cc25006a09dc7068fbd04c509de25b8d59006a32f401580331aa60d0c1f7827684c70f143ff83130a16218a109d30900b908162e98035197a00c401985871e7e1cf41b786310c6606ec35d86dd1cee08146a3821319d237641f18f4d0c9e162400b929103f63a3c2ab42139a8e01340d38035197a00cc10985891abe4a447158d5519760b1400990c917e5084e6a381bb1ff2050c7ee81fb04be354477b8d5b1da6326c6af4205837601340df8ec51a8906e603f8035197a00c40198f3f0b0e0dbc70c846908b203ac6744117802e0e02083c333074a3f1c01a801716e20dec3ce8987079a30e47dc831281d700d465e80d50c6218cc331863f020e005c08b81151ab635441d38fed1ff60ac2059c37f040a31dc31f8071016e107420d8d5500aa005c6ad8887022602cc32540a39aaa0e7400b80eb037230941ab9295079a356c0518406837303ac6aa80bb042618c431b86dd0ce6005c1318d531aba219c6af866903723a3a131c39d0066005c167835308d20f346ad84b721a1084e05d8035197a00ac6aa803304260172075cd55006a32f40198ce901aa043c0758c25005602ec13186710cde18d4332805d020e03c483042639aaa03ac61280bb006a32f40158ce9021e0e740198017025212dc1e6833300ba18d410040eb99d20e7400b8357252a0f346ad80eb1eae31da0b7c035197a03540198d5902de3c0461281a51aa5081601a8cbd06de0dfc8638c768403005c747839d006a32f43338efd0402351c77181ff04c5080601a8cbd01aa043c333810708b2005c74781b91abe00cc05f80b90252354410282011ab20b2c6aa82d5069e15642768f468597043c03980550732033a100ce0d1aa600d465e80d500663c0425e86551ab61b7421184c51aa906e60198201041a351c05c8d50834b0b3c0208355219d05be01a8cbd01763b9432b8d5b1aa6108c7068d5508b20cf462940f188b2383205cc0bf1dd9028e1ce84b700fe005c0788cfb09b222840f280a30232354412a810881473564038839d00fe00d400b80a3016a02e46128d4719363b8c7fd8d5f1aa217dc2518d53059e38341bd8fbd25220c6a051c39700aa3a5405186e108b24a747068d5281e301c41cb80550066005c08980b7016639f2075c035197a00c4038839700aa12dc01980d5022e03ac6ac84d919f602dc7428f231cfa19bc0dd81e50cca041c77e845904be069492a81b91a8903ae01a8cbd01aa0e5c019874b08b238346a98037a53a40e4780403581e200d41658a4901e2354c0b78d5901d630941a18036859703c46a9816f1ab200d425b80330c6e1c0c52480eb184a0d0c22080f1006a292475d83bf018900de0198036823b00bc61340f181e210245f540f1823a35540b78d591c1e309419e8e0f184a46e463b804b00663cfc31b870305960f8c07842cb82de356401a84b7006610f208ec035077e2fac2008e17009600d4715861721520b2c08e416f82de00d22e9ce0f18490ac66a282b11a8d161e79f80b51d7d13161cc908c882b0dbc1b88407a1f231da034cc250066018479f80688597069c6ae406998ee0f7c73d8862806b00d407640379e7e03bc63b40358066005c01b8069059600d478583cd2472356c7878d0d1e0a41848438b02875f4a6c6aa403580d20b2c6ab83331aa60b241f180331e8a3c2463b803506e20bc436986db0dba18ec94d8f3f1aaa0d4461242cb806e005c1ce83cd059611146ac42cb806e005c1ce83cd00d2109c7e58e1906660e74150c2cb1ab901a601b80171d3a01a41998d5d05420e74165c1a71aaa005c05886c503ca357c57783990e290a860348355184a00dc00b8e9d1aaa101c6ac804b1aae00cc1508261a24a31da099c261087d01a601b80171d3a35542038d59009600cc6b68e8f1aae449463b82a100d2309201bc01716e200dc0998d59216e0c04025840106161aa472b80fb1dfe01a46128d5d10c60eba099c36f07c6005c203812f1aa63c14612813319f50a8619e82cb072237d479f40378bd6124c1b78b71006e33ec1508d59216e383c1808c251cae3cd46ae83df075f0d1c0c189d285430f8c7828407184a354c099c3bd017600bc019805d0c661b5440f80f4806f3ca42498033006e101c1bd8d591aae04cc20084711ab6042c674845d11aa22ec21a8af911ad04ce30c8132806f41bc61285eb00662dc46a98f351aba0f7c1a288888067005c0198cfb025e0ebc01b8c251ab203dc1508cbc875f00cc67d82f3802e136409742918b12351a01bcf4b006633ec14884d11ab635647078d5300da0d446ae8d55253a1b7c36a8eb71de632f401b8d20852300cc70f8cfa82df110c0764151a03e178207ac41d1aa9021632e80fc8067) (ReplayFast.packedGroup 6 0x2947c8400b807200dc005834b1aa5002e01c8333006a32f40058c250056005c3198068802f00d465e805b1ab20fbc019800b184a00ec6ab82c9007200ac1998d5d005a348400b86d505e20dbc1b8918118ed016e01c834f006d00e60058c250072354c1de8037083a00e46a98035197a00cc6ac8fb107de22e201cc0371c2e0e7c6ae81a7006a32f40058c25005600ec6ab80770066005c21180b11ab607941c980391aa204640958c9b1a8e0f7c05e88d8807335740d380171dd24a92005cf4b1c1e35640058cfb006a32f40198d5307de387c3c98876806f002c67d803709a2005c096803509b2135465e8fad245e40cc14a8a9c806f002c67d8017025d002e00581130076355c01a8cbd006601b46a98039006e020c02d833306ae0d3c6128d550176017431a896e80b7020c0368d530076355c01a8cbd00b631dc1b890c70c7e021c07a405b810601b40488d5500b643ec8304091883a020a02dc0370016044c01d8d5700b61f6c4b74087806e00ec6ab800b0726044c03b805500b6192a041c03b1aae01b46a9800b006a32f46ac808719d24b246ac803b1aae002c0368d5300ee0e4c08980370106309416484a10e1e1bb420a835c810f035422e8c5521864a6201bc099006a32f40368d53007200ec6ab8033006e30940438091083a35548308212812330946a9800b006a32f40198d59097a0fbc1a188bd0f2622e2043c035197a01b46a980390076355c005839300660ccc02e86310c6e1b743818f271aaa0d3c6ac84bd1fd100de01a8cbd006e03546748087021100de0488d47006e35140f985891abd00de0488d4703ca01b46a9800b0076355c01a8cbd006601f42c48d5f1de2355401b8d5921f631dc1b88d5d218e3d9c4334091802e07ac0f381ed1aa235146af807d1dd1021e03d801703ca02c41d18d5f03f207cc1398d5080db01b47078c251aba0d1c19f80f51ab101b60368ce900f6174c01d8d57001600d465e8033002e014401580bb00ba18c436e8cb903ca02c41cf83ae80db002c01d8d57006a32f422e8c530ba5002e6ad803b1aae002c1c880a68017002c6af806d1aa2356c00b80910126021c3588bfa8127356c02a80a6812302fc14840878016357c0368d51022200ec6ab80770e3e19b401980b90521002e0368d510222190c6ac803b1aae01dc01a8cbd03f2002c6a9809118ee00c405b80870ba6014404940878c8635646ad8095010e309204ac3330016354c00b8814812739c46134091801646e46a9400b80da35440fc81110c86356401d8d5700ee00d465e803307de020c61280930016028c63b8095012200ec6ab82c9006a32f401c803305e21b6432d80e481470dc432040938076355c03b86431ab201b46a8811103f2020c6128035197a024c04a8c77016e0dc48f9864a812b0ccc73240938076355c03b86431ab201b46a8811103f2020c6128035197a0fbc16f8d5b012a02dc05f8c771a8e357404986d30dba219c6aa83511c3613246908513082620b2049c03b1aae0b2401a8cbd07de00e43a282f109fa0dbc0498d20812b00ec6ab8077022207e40418c25059200d465e83ef00723a5436b841505e1020e0288343017639c408e406d8c8635646ad803b1aae00d465e801707423fb46a2806d1aa600e41f782c90106309402883430176047431886330c6a1b4436a82f106e231dc03c8f1b1abe0c9c1af810f08b233a412a810c810700d465e86431ab201b46a983ef1ab600ec6ab8033002e020c6af80c11e3631dc03d83710c82035467440839ab6005c1d08fed010502461b790f8810700ec2b3855a80db174c3218d59024e02ec01a8cbd0056356c00b83a11fda190c6ac8c270c6618fc8dc8c7701062bb41028d5c80cf1d1c545869c80b702dc05d8abf18ed00ee02d806719f600ec05980a280cf0bcc01d405b883a00ee0338c7700b600ec00b837f0121016e0368d5b00ce31dc6ac835b184a016c05e8d4706fe098c0498d55067a00d465e8033237203146a983ef02664a72036c06d00ce0dfc63b406d80ce31dc00b8095006a32f40758d53007201b467480d500e6019c63b8d590066005c0dd80f1007601146128d2100a20d0c19481e5035e351409c81a90d1a18d4311805d058e098c6aa40f180ce0982075c067022e31da036c06718ee0d6c00b8b7106fe01b46ad80eb08d643e47b28c2500b602f405d8d4719f60ad40eb84da81d7019c9498c7680db11bc949406780ce33ec13a8d5b020e019c67d8035197a356406a810f00da196462a816f1aa619bc7068665101101b6338820080cf356403f8035197a00cc0338c25016a01b46aa833d1e7e0694674865701d603c46a941a580ce30940198d5900da355419e8f3f0c6e1c0c31986d50c621b741ad82771ab600d465e846f1c1a354c1f782c7211a442c21f8745073214d41b4406d86b6019c13b8d5b184a3564036810789ae33a2036c2d5016a00d465e86570372041c6a9406780ce0d4403640679aaa06946ac8035197a00cc00b80670082354c7d88334834b35546ac8035197a00cc19981a51aa635741f782a11ab64a743718703030610fa150c4d11c3d09d61ad8277006a32f40188d590066005c5b880b7022612f4792812906de06943388d530dc24a746aa835104e909de61280b500b509d61d28fc71c320f343ce84ed160a46cc25384890b62))) (q (q (ReplayFast.packedGroup 6 0x5440414047801616b4035801d07ae1b040538fb9009e0224023854124aa48ec2ab40cb8ab204842ae404f80d603ec0f081e3019605342a08801009d053600c83d708063bbc21240cb80d60f5c20886c10016029c2d6801d01f6495406540a7801608e40358019047603ec2458941101e1d7c8e0800d1dc2078a035c00b047603ec053806b0b5a3494065c0cb0aad049e126814c8197162450b406b801608ec07d80a71586009406583db11ca3ee41eb8411112217a422380c51162259403581271d8e089c390415184a6093415e4127826209740da818b065a1462053c00b0b5a1e0405340cb85ee1502053c00b0476029c17f8170814f002c11d802503a216b4448841d05ba26840b840839356060c2e88eab01061d442af86a700830904495400b8082049c223844502a2002c7dc906d09ce226c0538493080604c4796803f04ba14fc6678db51882342c0798a1510e60ba443a40a78082002c83684f309ce13d407d83d7082201348248024808303ec1eb85bf158621fc0938447088a05440058fb920da226c07d83d70d82010409880cb018a25940da84f3042630fc053421389ce062a020c447088a3ee4273804700820a6a093c151001641b427984e709ea226c07d8fb11f7a3eb42f4810b1f4a44fc5618025008e078c77085290b0a3af4093926082a341b411384e709ea03ec11485511391002e83684e709ea226c07d83d70b7e084c00584450886111c202829f05720ab40a8852904b10a7e27380e9009200f4021829b87ea062e098829a80170a7c83684f509ce226c07d83d70b7e05442948ac310fe012c01e804325c63c0c63f83f50bd2155472280c5026209740da800b1a0233dc6058d0518de062c1b889da842703ec1eb85bf04250a7e83684e701f60f5c2df8151158621fc0218ec6853709740a4853f10c630c2109d04721d63a4c14d80e8824b04948f341b595b622020c4c5bd05fa14aa066c1891251024e15888831182487c14f80cd0125061e27482dc819b061c73584ea81270a8446082b50426034c06685bd036a44ec20f841b0a1a144c56f84e91d2623cc7d88092836b0a5c46082b50542084c06980cd049e0f7c0da88f2856b230490f90870c160a84259833109d21432158c8c10af901ee0d38457118601ea150c8c10ef1000e82f825100050a5627085390a010a4600b907d166205740dc427fa5ae0c047574277a08242c213ac319008e078a029c05325890916243815f0abe0bb412241d383a62b042168ab684e7078c01f8e9e84df159c2ac42639716382a130c7191f25095e4358c0912110956175831c83df17943b886af07590626754893c819f044c1cd80ce80f7370c03d807d19e6363c128824f1ade374409e818907aa33820c4cdc300fa363c128824f03de01ec9078079192e3acc6b78d3f03121af47f1421789c211ca109d08704fd08162ca8201830617320f9c48311bd079e2dc88511436179410781550d7245840ed41d78abe121463541d3886e10c44bc41b991ee037c476414da43617a40a64145828a0aa20dac131106a029e45180a681eb230407a41a9a07e130a0d2c487042d05be03089628013031c004411d8686047209cc47f24e903ae3f780ea826716d43e6412b8666224a093d21b024b17a481a41178512232a02dc23900b62ca208ac1831c5d04464f680ca821f268496e410d845e16c2083cc6d238601848ee40af818e41a2054c4e7248a0b6c1b680af015220e207ac05b0d2103c641d888481d7124c3be40d582be08546328ad8818312ac3069171105102e65e98339179502ce45b891e814f345c6898339182102961b780c48147176c755409da0d20274407409989223e2204ac09507260e6c6f140959bbe0e546f540938d261e8a048cd19054a3732032c3bf00c9021e2b1867480cb01942739227010e0f2c048914706d9024627388c10b7a20448d9826f182d021e03284e702fe490a041c975124624dc723894880cb139c28684e70a1e3e8430b84e7103201941e28be50b7a0cec71b84d310ae133c168842480cb496c8284061891a018430b860b0d8601940da913880db19244fb8a3d02b62a12030c06100c901a64e08b5e802f0e3400b4065891a0d9c5fc846d0ab501861b3848d00c217cc137868e80c3169c246847107620f0c77186b10b190176092926480b7139c0bf816702d20dac012403b87a2116a01ccf311dc500de2e1872f0a4100d6248915a80670a2415f402d9faa1cb435782410b36318a00bc8991156056c4474003805a417c8868017241a16f4199800b118200e4019818309de266c28d8037006a26ec02d8c7917d23214773803b1d06009431880270092018478e800301be279202dc02d002e00cc0c1800b09ee0ccc02d8c2f1dce1a0439a854c80b700cc0c184f706660ff201dc4211c4500ce01c802d0016005c1998c41006a00dc64480331b0100e600b910d118216f40228f910202399c0b592411c4648f4210876b06b100de88688c102860be479c4035805a005c1ef88c1186609640ff840a80673b4479e402d802e0ccc016851506562234019807b00fa01e403f81a7191231046c08dc11b7633bc05a92c107221b8412b8daf022a3052019c02d221a05040e9402da21a05048ca81492521005e00b803f005a3e441aa850c805b00fc0528064802f144c28783090d42) (ReplayFast.packedGroup 6 0x36c2cf85a10b2a029c0c181071c0a178c6118465104d043601186b32242028c411810d00161fca0a8c15f0fad0436359869500e201d47678171020e030e0aa910c8047028c38286a70d2a01cc03b807100ea062c0118153021a0554123824101b61684407815102e20724061884282a301cc03b87f502a21fe2086c0230219054e011818b0112028c06281279e9a4752011c18b0146008c093830b0035049e05186a7024a008c0aa824701b609042d0818b0d2a01c403a880f006e1fe492487e2806f1c1434a807300ee01c403a84650bc607243c640238146062c011830d0a261a5403880750f7a3b3c3c6402380de1a9c05181b10b7e00dc0118600806f049c037857f0b3e01bc0128089030601bc13884f502a6173c0bb87c10ace00da093c08901461d5c39887050d661a9c037824301b63c440ba85ab1bf2173c0db82710ace05dc0c181530f82170c600928d024d05d60ba806f0afd05d605184930d4e090c06d841103161dac038807700ea31ec353824301b6124c208806f1e220c040ba8e0c836316bc117824301b60f6c36091fa8317002c051c0a30f59030e2f184648147028c0c5870500e601dc7b887a70f6601bc14980c283170484886815502ce1e340b7c07700e61c147b881550d661a54092807100ea071410a87d30fba1f8c890806101d5059e34a812500e201d43fb81c5042a1f7a090c1210d2a049403880750f1a3b3c83187d282431c14359812500e601dc03a8849108a3dc4429816f00c22184134882a81471bbc03b80710242062c24380a302ce44343fe856306ed059e34a815502e21e32051c36f014604360628088814706c438286b300de01cc03a8813014616f4273816902ce016c1f08805021a09aa0d8c6b322421ef4037805b0f2d062e359869500de2124886815502e21fdc405912100b620920b8c07100ea2082090c6ef02421eb20a8c48108c9053642784330f09051e213808922a60824420842f109d049e092807300ee01d44308c35105601844298f7123aa2122092c1270f360494044807300ea09e408a8c19028d049e092879b011204540938171103638e40a641278112049408a8183024e1e6c4308e3902a105c60aa815f02c2022409281150f361fb43a187ce812701940494127824a022403281270fca21a438980930fd9049e0b88065024a02242e4818b08c21f047a181270c3e31120c5c79b079201bc14c417180ca0494044806f02e21f0490f818b036221046fd885a83630454044418b811204543f641718b92170c2308e4910d22bec47941518b9a170c3e0414da2ea1f020a3c81b1efa20ca093c089022a04963cd875104f2030a090c07700e2157c1bc40c381861e42083c813224220aa075c7f30e0a1a9c34a807300ee01c403a8155039209042f185630b42208c232924506ce209a051c07300ee028a061c6b322cd029e41180eb1049028e4058f7110190226044807100ea1e3405387ad0f22028c3c3815b038a1a5c7218107048d028e051879b01121e3410a8786814f47ac3e240898f8a04845088791014e02243d987b90f5a030c3bd40a7811204943c880a70f6611fc3d640a780de1f14090812508f6114439f84970c1202242dd80a71f121e5a053c7c500e601dc89080a70d6e036c384840d079e119c3d941258f8a0484044806f00e601dc092848f08a21cfc24b81270e16118c3d94127824204943e286090b76123c7c49168824b04843c887ad0ef6037c05392290f2d04863e580890f6604943848120824b01cc03b8f7100161eb2090c0890d6e0484060c239165102263c88089024a1f143e587970c120a0497880a30f3604943e580c10f721f1430487ad0e761dea044c791014e02243d6810781be1dea044c125020e1f2c3c880a701b6448435a8e430d6603043dc87c50c123ef4213877b0c5e022407587bd213a1e1a092c0a30f36049c03782930f4e03d43de81250f8a01dc37287c10de648343d04127824a1e5c09086b30d920a24729877a824b1f1405186130f710486051807300ea1e5c134879a820f028c3cd40e983f6435a04bc37f012d032e2258e588187037c2168706814f3e9c89040a38c2a1f12044c4850f4d020e49489ef135101ae041806b0306334a041c089010606b40dd84f70035020e044808307e202244de81150ea2060c0418561037641d41124089811217042ec8561030626f408a8c6d0e9e37f448f8929123a12ec25c90a2811317042ec8561030626f408340838306072c03585611f76317a035c30f030601ac60c85610376020c04488e302aa05bc0624089837611ec0e591c30b7e018414290d481074774051892680d711241878928809f16fc22b88c31759011e01184f5008d01360b88147008f06c40654043844e030a006c44707ae4b9a005c00b001a03a201ec07f0c0d003600585bf0092010c006849311510036005804b024a002c02480c50096010c781803d1d8e097409881b519ee34046378c0b18a2342a005c00b047608e42df806b008e122c4a0880f238200344544047808e002c03585ad07ae1b0470c804d060e4b745f2404d808e002c2d683d700d61b0470c8557075600742a087110661011e005806b0b5a22d41eb86c1003a3ee407d8127014e011c02684111f6217a4027922706d9013e2d680cb0346155c2138155047213c4117856f153e)) (q (ReplayFast.packedGroup 6 0x14c5cb8cbe80a70a940dd80531916025c02285531a6a06f46c14053837e154c6c140318a2a060c2a5401385460e5c0dd8215002216240098d971b52064c075401380ae10746c98b97082e052c0c74011872e0e6c0088dab083a3692008c39707360e3c931801103263b6c6b8841d1ad500466f9841d1bd9003e05b803102263f9c26386330c6e18fc73b8673218e4bb40948485001e0044029839305ce046c0e0801280a7008c008833300e2003c0538113016e131c31b8673025212dc319863f218e12141b792ed1cee3f9c0188ec3054618c40dd8cc903ca0844083805301ca366c573839f1b8e0cfc6de4013801e131c319863f25da044c05b86370ce604a486384851fce00c476180111cee18c435d8051014212741c9849905ce1be4073876102420a3c08340118046003c0538113016e131c31b8673025218cc31f90c7090a3b9497686390e6619dc73b86311fce00c476186350102038c07380130022036406b85b7118e2fc43988165024e041c10888d9072e1274741817b019d049e0898e8300a23d447018c15072e127477380cf819e049c7bc854d0a49049e2c885c30a9a148a067c54909c63aac2e38e088103044c05b84c70c6e19cc094808100e2003c05386330c7e431c24292ed1cee1b5431886bb1fce00c476182a30c6a01442dc87230de204840838127019e07040f88c151436127414740cf8b7212bc7018157019d049e24281bb20e232e40f281f501cb435c1288d4e819f033c00980dd05e9033e01180cf01c9048601185b90e461bc40438e43016e00c40e182110236090465c80dd04660dd4067c2e30c3901c6011800f022602dc26386370ce604a4319863f218e12149768e770c623f9c0188ec300a2033c0e182111972046c03888c705ce1abc378837505c60484071862104660902090c0dd10d9046e07280e701ae16e482d8086819f003c08980b7098e18dc33981290c6618fc86384851dca4bb473b80311d86046c08380cf010216249158d99067e043620e8d92819f00c40898ec3098e18cc73b863f218e4bb405b86370ce604a4242800f020e162408980b7098e18dc33986330c7e431c1b78ee50c6218d40678121072e0e4c0868b9b1b42369c2a78e19024b0934902410d821a153c20e8d9e8243008c0288053182a09446a140cf8046154426386370ce63b9408980b70c62014406781f500a632e41cb810d0aa6369a086ccbf083a2e5a067c4c70c6e19cc77280cf01d709446a540cf8aa209445b58cbe801f029c08984c70c621c3435d80311d860a8c7f385d90bb6033c7a8800f01d616242a98b9907261292075c5890bba17645be81f1051d003e2ee8ea303762e840748b89038207c45b481ab001e04f45bc40cf8bb61be405384c7022602dc3188fe7037600c47618051019e070c0df8211197203ac0908125021a050c5a38fdd178504961278b808243093c5b0410d8286154c5dd8fdd168903ae5da8b7f0aa62ea2067c0a7022602dc26386370ce604a4319863f218e121497680311d86033c07585891769033e08980b7098e3f9c0188ec3054e1b2434a80a70c6618fc97686310e1a3a0c15180cf0bb6176477381c71d92028425240cf819e04341278b92821b06ec8c240cf96da16245bc40a78046044c05b84c70c6e19cc09486330c7e431c24292ed1cee18c438680311d8618d4028839b019e33240fc81070bb2176c2524081822602dc26386370ce604a4319863f218e12149768fe700623b0c15181bb0102079410880a703f2435c0754107854e1b3c428807101cd03ae5c78262814f131c319863f25da18dc3398ee5218e121410880a7016e00c40758b8f1716366c70581f11aee154c20e8d95031a364a075c1e5054606ec86b40a797562ebc6cb8e0b0b1207e46e240818046044c05b84c70c6e19cc0948ee50c6200c47f380510102236465c839b072e126437c80a71b7e37142c485531afd029e20e8db90376020420e8417174e36f467585890a9e1f54103814e814b060c1f640a3824625e2044c2df027101de29c917680eb16e42ee8231107a168c70486a509fe3aa2038c5b71e4101be5718f62806f12742b49132804701bc04480230ea208042e187c1243e01c401b808900461d4410085c30f8216540c185d1022a051c886884702aa05c40c0881a80e300dc04480230ea204941008591022a060c038807510c20c143f64075806e022401187510402170c3e081830ba24664035885908721e0a01bc08900461d4410085c30f82060c2e88115006e200c8cc87fb08721dfa01bc0370112008c3a882010b861f04037921e806f022401187510306174408a800b0299008e0c58695006e01d401181710242059c0b7910c80eb05548868155006e022405281208047008c35380890fe201ce1028240806f008c359808900de01cc03a80770f1a01ac3de910d02aa028c10085930b2a00dc1ec826b104d028e011808901461f042e182008147008c03b80890f1a01ac3de8c39024e419a03bc1250546215c1428077014609b43e040a380ca02242e185cd0a76113a03bc089047245d444d87c080471e44359869500e201d4890802300ee1fcc767810701d6443203bc10d0046028c359807702aa029c083830b0a25029e0518023021a01dc359912102a101de1b786b3224202241f187050d4e01cc03b82470482) (ReplayFast.packedGroup 6 0x24a451c8ad7238a01cc04340038c0608042e181830ba238bc0018b010872239a001c1830ba2109c3018107013644340aa8209001608042c78e2f0b66000c18a8ab114be476c03980871439026e083800b0306174410085c31c5e02b421a810d013628fc0358b06821b25840358a1c815b2bfc0358a38813715d4195809b081602b481584b4820f060c2e88e2f093d03ae1df852681d33e1c8db40739c861d4c0394067909608e47c4828108f631ac2af895910aa2ca2011c02300cd039e01183e481cb008c0fb40e38046189a06cc0231cfd035e011864c81a3008c7a040cf8046194a063c0230c9502de0118e948163008c1e940ab924202ac0af88f28157321c0c180ab14aa23841df8a528157060c05581150ea21a4c85740ab8c062aec0ea80df2291029e4fe89af245a2822050c115188a321c0ea409f84ae01ac50a409b830a14ca04bc9291e2624f204ac2ed02be157c122859f0b42141c8aa81a4811f307c174859881031584631407f8bea014a03cce6504e501c6218825480bf407452740538c06262a01cc95d241a2622015c01b018900a62e687510d4e3aa449d401d89ce3ce4181866a8027037c3664011802207040e18b7a80232d6c0df8b5c8013004c008858907260e5c0dd8009003a10742a98029170a2e5c01581bd011e2d8a014c3970726002400e841d005209342a7923c80572ccc5c281bf172d00a62a98d93037635f43ea81bd011e34ba00ecf17083a367c00e8029083a367c5e681bb082e00ac6c381bf037a323c69b8079008a3952015c417083a367c5e68551040e4b6c0a78d1519e237840cd80ed0eda3362014c41d179a105c0148bcd037606fc0de8c8f1a6e01e43b591891d2642fa00ec41d179a105c00e80299b0e154465f401d803a2f340dd81bf037a323c69b876b030e3bfa004c39300ae0e5c04080091b7e00e46d38029005632540e18d3d25b6346c0078eb319bd00e61288c4c8057154403e80c71d4d00a60dd8f191b1a06fc0de8c951a7a01140ec4009813606ec0048bdb1736066c2a98b87043206fc5b2808f166900262a78553072e0e4c040802903760022014c0cf1afd00460098393072e0e6c04d849700e2017c00880291bce36ac015819b1be500ae6e28251049a35c4210807f0b6221fc2768555004e3f1c6c883331da900a61cb839b083a36f420e8da5005233744e4802b1d2e346407981e904a235aa014c1bb25be324c0e18eb31a7500461cd8397092e0e4c038805f0026026c04f838f0376083c06980951b7a379c6f6805300223a5c68c8e9b19ba4b7c1288c931ad643640148039138a362c76a92910a6e270a029cded0b1636f415b82b30572346445284d315ce0ccc1a98dd7005e025c0298cdc812f4b7c2028ebb192634ec0d68c50812b0e6c1cb8497072601c400981bb083a371420e839b072e017c1c7858b1c8a025c6f98d4103324434069809501423cd415c80ab13ba271a050ce191a82122474e8009018a376c6288c98812f107406980951c32116404b848908d62b9c67a812f1d660ccc68e8c5319c5025e06982b900724a4400d40958b160df41dd85f3057202ac7e34071812a37ba02fcbdd083a2f52029c0f324f9004e029801305460e4c1cb839b014206ec0388df11b8a379c16a805f0842025c67180a7011e326400780d71a39029e15182d51f8e108404b8ce303760a8c1288d41084214546b8813702fa3a0c31884c71a3a0344126813514ba42cc6f981831381025e03f8bdd03764b7c74980971931017e1cd8071072637c415181bb00be4b7c64c8eb3012f35040e181c11b5603a46c8405f80e20e6c1c98df1054606ec671805f011e32640078d1d012303441e2813480bf0e6c038809b06660e5c6f3834b1bb600bc02f86390e6637cc6a084fd03061532038c2a3072e0e6c04d81bb1d2e01c4199834f06a636f46eb802f00be18c4741824f0122369406982511ad63b9c01c8d8a80e30e5c24b8071012b107404a4071872e0e6c0dd841d012e324c3b5808f00e1025e1cd8397083a2f541518e971a3201fc0dd800f19ba025c75d83ff1cce3a4a04bc1bb1a76070c0e08da501d2362a038cdd71a7637b4289901080a716241c9839700e2025c78b810d0aa6014c20e87d480a701fc1518e97018e3ba420e80531a05025e0dd8dbf0aa635fc698808f808a025a038c58900260e4c1c78071014e369c0478d8d00fa081c05880d11a360a941278dce811f2f5c15181bf037a325469e8079018e3ba46e782a51a36023c26d40a7813606ec0538da9016e1dac1bf91891b3a154c69583451af23d243188f0d01d502de05382a31902154c05b8c72819f093459f40b79d66331c06b8cfd001f03cc00740a7872e0e4c04080a705aa154c03f82a30a9e02dc1bf816d049e32341528c7101a204d417d83b91f8d02de2a785530546386405b81bd019e093c64682a518e2035e068812c819f06ec8c48b650249029e1cb83930102154c04d81bf1b1e153c0538e19037e02de5c38124814f06fc014836f06f6361475f8f5e810337746d08081192206fc2a98d88810306ec04b80450aa634e40de8d8880e316241518393072e3a5c038841d0102153c68a4081883a153c6cf824f00a501c6038841d05463a5c1cb8b53197d014e15280531b9101c620e824f07260e5c0388d9f054a3722038c24f072e)))) (q (q (q (ReplayFast.packedGroup 6 0x16f42df8027017e013c1df8313174a0ce420e8ba6809f16ec02740bf812217b42f385bb09ba013a048c055017e3a5c5d68091004e0cf41a3804b174d02fe05f83c5002e1d9c16140bf802e0b0c2de85bb0b7e009c02783bf09b20c4c05f8bac819f0ce41df8313179102fe1a18ba481572c942de85bb0a7d01565918017162e179c2dd85bf01a22c8420e8b1f00aa0e5c069845706660f241da83530b1a2c9458e81a71e4e3ba43738b1b03d6046406780bf16223a5c7c388bf0416060c0558b1481a716f42df83c5077e009c189806980d22c92068c017162e17bc2dd85bf043e2c3c0778ebb161a078c58981c3146e04ac1e280268173005c08c80d1016e07ac5b5407b802e16f42f7814100f5004600b8011165e2cac0de8b2c80f3009c2df84ad15d5012e2f685ef0bce009c03b80790096087c27240b5802e02f405a8b2e8163005c0c98191162d02ae28d899a8117005c2dd8b3d01ee060c440407b8452006a03cc5bd0b7e0d2c3b4405780ae01a405c4077868e0d0c5e54075978e0d145ed406980d2432c58f4069866e0cfc58e406785da05e2026c6e7019d005e02685a900d2019c12c82b7002e17b42d285e70b7616fc82e8531065e107421184dd00f63902033c04d055e019a034c25100cf2ecc0c181cd0b7a16ec00d8068809b16a42dd804d03fe07f4930404d839a435a023c5bd0b7e00ce466806b112d005e2d28781002e3d2c00b80330b5216ec2d38203084a0e847958e4124c100d64e08b38802f00cc00b85bb039a097406985a91fde096200bc5a50456005c3c08298802f16ec2de81cd0036088c2df8017110227045898b5f20162d24079918c802f07342de801b03062d9c0e685bd0b7e01b401a8017047e1a6a00bc183039a16f400b84330a4e16ec2df8bdb077e0eec22b4035839a16f400b85bf11d217040c1801b006628cc2de81cd0a4e1f9c4db8e4122b20d844f54033a01e00d40c18032806b07342de85bb138209445af403384a22eca013c027216600ca013c02723d600ca013c603004e02b40194027806600d443988f304b6072c0138acb1582296c55b8aa503a6037c0918013045a1b2454a8e53055608e41438f7f143100d67e68032804f207403b80331096046c4b084e1006a0554479853917c600cc033811b12c2157c013895d006602ac4268958804f11644908033023625842af803500ce151c055903f1fa6022c113828311e6055427085b50b8a212c03a8a93107e011c02682311d5208a401386ab0d4a068c3948625020a04fc05840758066046c0558067207e3f4c04589610926256c0198e59084e13842e2807707a201d449a4067806a019c4a3403591e614540558035128e00cc08d8fd30506089c73a807902921faa01ac03302362584055807710962484479853901aa31ac07d855f006a256206ac921054600cc08d896102be47ac439813101da1a4c5418ca080cf019c07d80aa80cf00cc08d88f312c214e427085c50156180c03b8033023625840aa884b17c6157c4d9861111e616ec490895900ce00d43548855126a256c4ae92b9051208c41e88738815723cc055896101aa27f403b884b052903564798033023601dc42589610a72085c48540ab823600ca053c6a7045e47d203bc921014e24d4019811b12c208c447985e300ee057c6b940a7814e11ec01985bb0c223e2448540a7924200cc08d896111e6444c39686af248e24d4019811b12c2444c39686af02ba091c29c847b2316251c06a8e3101e621ca019c13712c225942d9884b00061d4c09c80a7103a02ac33a855f00660efc4ac403392c2157c301890b12ca060c3cf892112be25644a38033126a01842cb92b9228900ce2e080030e9e37f43a886a703063aa48518e470066039c0ac863c815725944b08921140623ca053c0a70016259409b89610156060c55980ed0d26115c67040a792ca04dc3018961027209e400187510d4e060c05340ab815621ca053c3eb014d04e60018751030625846328920826f25940c181370376024c0328921027226c447f41398126259400187510d4e23cc92380650272018449a413992ca000c3a886a711e647d42d084e712ce257422d895e826f2484485896500061d4435384e7118216f4938850f02aa09041178762825b3ea40ee4129850e4982093c23d04f504965fb8ac71f7629e2037c6af0eb6000a02fc1b910d10056049805f0029007e38080cc803346a413a401593f2060c8128453002a006400f85f1083601bc6418ab280df006c3b7401fa04a0a5c307806f058100664da8015a22a38e400f801902e6162400a41219342490a08dc4e70c2216f472b8cbf0ba9045614480fb03cd044e2e28e4f034609ba074cea91289010e81f927100860a0c03285bd221a05a42738ca51e720e1424a927910f6492a021c3230b7a010c124852e8087186414185bd10aa01940218d6d1d0240fc07440438c320a0c2de8855008640fc1e489a1236e081c4e58e211ed1043630c82830b7a03143f48ec68203139c0d98f1902023f0a083c517096102060b08080815b13b496e856d0b76395c7e688650a5a092c1a78e9881430184015409b80061d440c185b30e6e34b4462407382d24432001c09b00e60284001409b878a000a039c75d0007060c2e884270402163c71785b30c06041c005809b041244340aa8003086a) (ReplayFast.packedGroup 6 0xbc00c84b7124e262433c843b1c921d4437b8031004225dc82685a107ee0bac01ac065130900c66438018805f395c2258019924e00bc01a802f0236261447c815f130600c443c812300fe262c2ec8019045a22bc123893b0ac21a9c01f89108033260c0188879024600bc47c811b130a01fc4c585d9003204c406d80211ef6009c2a2805903ae30444b58f4b04fd00fe3648144806b47ac0e5403180322532017c019129a260c4c48927005e00c40e5897723fe21e2018c98500d6002c488402f805e24ec27391d50126262c2e085d9124e072c018896b12ee316c2b180c1122100c64608977006203c448840318012139c18180270126262c62c87590e3a10d43ad86cf00ba40c407080dd0f621d4437b86a7030608e461085b1079e23e41f991f50556237c1708233023e0a2c06c402f924e00bc0aa8030805f00bc018cea90d5e1d6c0018988805f44343ca402980120262011c8c100450066017892704f218544c48015131617040c18019005100be49382790c2a262400a898b0b82060c0148155021a1e52011c4e707ae124c45386c68043037c4bb40199222056c47c401782ba4962008c6030012031400187590e3a060c00583d71dfe48848e08049081e13c4213809f0136177c56788cf1f7e295c5188a6301022882007c4f5036e049c0b6810a8013008c00485ef001e16f400d803f1ec2050c621400f802200241ab8019043e2f6c00c800f002e16ec2df802117362d940cb89e51376037c4404021843e00662df80ed002e17bc00c81e3001e16f42dd803480333a840044011801e002400b85bd0bde16ec2df89ed1cca078c1f680190069003e0048011001e060c1ab8bda801f002428e800e802300440048d1f084e00242d38650802300240078ef30192159c00b85ef092e1ac40ed80110bf213440234011802e17bc004800f1de6032435881db0b7e00840178a91002100be301889d086628ba010c0210012003c0178eb7168100be0048031001d0086004800f1de603243588497005e0084018c4cd06ae00c2017c567043e17e2010c0170bde076c2df8603043e2e6c5b28b87037a227451780df140d003e0c18021001e125c3018567226616fc1694021830600642f685ef0bce1392007c0090b4e003c1ab8650803316fc076400f801e16fc01384ad001241bc2dd85bf08ae2f6c0528b40801f00242f685e71e961372004c019001e002400b85ed0bce16341d083c50792008200cc00f002e17b42f385a70b1a0f2400c8c490d89006600b800f078a179c2c680091d4a003c00b83c9003216f42bd901f188d008e00b85e70b19006600b85e70b1a003c1e480090416006403e8edc8033002400783c90416159c24b80170bde01ec0ed8019034e3b7200ccb670b7a16ec4e08603003100862ff820d105d0066899806c801f003c0118021077e0062007c00f004e00bc01040238046003a017c3470095008e2df85bb11850086068800f801e2c84010802700d2003c05585bd0b7e003c01780230fc2005c58b8b13032e2c92017c5bd0b7e0e1c18940238b7e16f4189836f001e1f845868017162e2c4c31481ed0ada2c9a007c0090846003a010c4190011003e0078019804e16f42df831300ad003e00485bb0b7e003c5e784cb08ad003e1df85bb0b7e009c19f845717b500262d3802f084a00bc0048055001e0efc01385bd0b7e0c4c00c400f80aa0024013802f001e006603b8074801f013c01780230012015400b85ed0b7a17bc2df8313070e0b341b7802115ca46a400c804d068201e459a8b410c52003c0f28a2916a9013e0178009004e015400b8b9b068e2e7a017c0090b7a16ec2df802f17ce0c4a026c19b032a2d9a017c009005e0152018c5bb0b7e115a017c41d00ae009a011c009004e01542de85bb0b7e008c5ec841d08ae033c5e840238012009c02a834717bd00260118055002e00bc1a98009173a2f245ef80bd1ebe066c31c86a3002e2e741278bbf03d61d1c10e8b5705463a5a004c01706a60d3c21383c507920ccc1278009172a2e5c5c882c7072e0c843708031017604bc5a5403180a2094405c400980a202f4004839700622f2c5e08f27023207ac0264031872e066c0188bb71e4e3bac7af4031872e02f408c81eb01c9002605e8051178a2f4c5dc8f5f023207ac31a821b001202da017c5a7084a005c1a583c50792008c02a824f005e2e745e48bdf177e02f40cd81eb1ebe18e4351821d0e8e0a8c09a8b56805f01541e483c5002e179c2c6804f0c0a00bc0978b4e805f01541e483c5002e179c2c6804f06660464031802f00622e6c5ed80bd033607ac958800901ad00c61e283c9006204bc5ac403180aa00bc00b85e70b1a0eec1e283c90666069c0188b4b25b60d340458b7b16d62bcc05880b51da900c60178119017a066c0f58f5f01ae18e439980310b7a16ec2df861f1266127456a854c80c70d2c00b9129172a2d440d392db069a04d45c18b7505461d22027c34b0666005c05d804f22522e545e381a7033603e47748063176e4af431c404f802e301c5cd8bdb0336069c7af8ee90c724af45de402380aa005c2f38b8d176202445a6804f0792008c5d680bf06962e942c68bb3023a069c0cd86391dd21a8c3a38ba2817f169c21240238792005c5c680510bce0d3c2c68bb3174e069c0cd83971dd2008c5d1404f80aa)) (q (ReplayFast.packedGroup 6 0x2400187590e3a0dbc000891b122e24243c589131a5a00dc02e801f0aca0a2c14680c68013009400e802b003a002401292e125ba014c03a401d877e00262768781243e009400187510d4e00d411c806b0ada04ec00c807d003a08ec96e803d06b608bc2d7874f1bfa000400482270062090c5428a51148e126c85140318002036c3608030801301ac01a823b25ba00f403e808d045e000c3a886a7004a010407d8008808317ac02081e280fb00d411c876480eb03142a3925480d700d411780030ea21a9c01280c5008300040aa804080a701d40e780c4806b00d4276802500ae01341e78053077e0072029c4ed0032180c00180250002116c4cc403589da015c02684ed25ba489c16c4025a0ce4b741bd89a0803b00044c64011804a024c4818025006a014c07a802500a600d400880190936139c1d983a902fe159c2fc8435003a009a029c03500a601f4029801100d6020421a80271e5223da040ca73002101ae008849b004a10ac7bb85f906b6159c7d14053802212dc38d88eb11ea158c0c18d2c806b000447e88ed00061d4435388ef01863aa2019c49718ce0062008c011004b000447e401180ca23ea000c06b004a00cc0018751006a0554353800100a6298475480111531014e0c1867d00061d4400085b30abe225404c40258066060c00187510e4a00d40aa86030002025c012808114d100960018751004a00d40aa81830e4a00cc04b80530e9e37f435980010102004452081170a0a0f140474011802201b6140823900d902060c180030ea21c940aa809700221a9c0008ea9048224dc117828100db3e9403a810a80a700044a440338306000c3a88725006a0554012800100a6025c4a48001006a05540c180030ea21c9402980970c0625d42e08001006a05540c180030ea21c94029809700221d6c36787590e3a1a9c01989230482227c85787a512da08d411982ef05ca0fbc2cb86e500ba0a1c4b8862b057e0aa401b81ed023e0362019c92300061d44353803280a7060c0018751006a055433e800112f21ea44b4403580020312012c001035a1864008828300061d44353800109ee055401280350abe014c036809080a7000c3a886a702aa060c01280350cfa1ea44bc40358002298413c8ea9153100960aa80110002060c0018751004a0bb413c892300061d44353800100673aa449b40258e4a227c282850909c2157c2bb8a668003004401c80010022018c0128c6900690096031801909ee00cc012901f0afa0044001875102aa00e43538ea9127a0eec01384350066000c3a886a71d5229cc4a2403984720184594402580a601ac0088039004901ae005801080a700441418ec7071201da012c6030066004401288b705a600fc00f82870512165c025c04b10dd00fe8968978804b00cc0018751002242bc0aa803f001f06cc46e88b3011a09f4140800f004900fe00187510d4e1a2449e9285127100d624686c3025900ce01a8011006600fc634812c807f00fc00c80110016180c494893106e629ca01fc035002200e6248806300d208da01ac01100a624a4141861903521aa400c80350af229ca01ac929002a000c3a886f714ea0b4c3454033802213dc13e82372091007e001874f1bfa060c15f8e5d2282159c0404011802213dc00f80eb00d5007e27b90ed120a004413c80030ea21a9c75489068023007c25b806b0022241c00f84b700d6180c48d801f096e01ac48280030ea21a9c00f84b700d608c47548f6f006a242200fc01f0066004414280628067000c3a886a70e4a1d4c0c180c502aa19f4019855f0a0614242cf82ed048200e44f49013140100e62af85b3014900ce0c180c502aa19f400187510d4e1c9400884f70066140c2cf824113fe404c55a8a4d13d100ce2b08a0b137d007e27b8011003e000a008c4f7013601ac00880330bc6020a019c1cb090a11f400c902b013a2432008c4f7013601ac050808b002200642af80030ea2060c03080c50072293401f4011813e000c3ac871d0c0602ac7df8033086a009c79480108157284c055889c8117026c04540ab88723e4a050c09b00061d440c184f700d616cc4568737134a0b7c0aa85db0032027c09880c520d202bc737880f16622cda04dc603190e02840c184f7013604942b0890f10d647fc482409d8e9a3ca4468809c814b0b7c17487d9004e445c00c409b8306049404d40a189ee028204cc9e90e6d00e60c1806b0116172c486842b0c06246c0308038812f157c66540918c06006400187530b661f6404d8a4314d611fc50189d4811701ac48940818952006203fc09715d224a203ec0610031014e248805280f7184c00c407988fe46fa004c009114901de0048ca480eb0024408406d80122652034c00911a5018e00483c6800f002400340578012481202ac0091f11014e004861a80a30024711404f801217ca026c0090b61012e49c80df1239007e3a886a7003d012600485ab0d95011e2468018807f29846328a1e807329cc00c403193323ddc4bd402f886e009a00cc019005e2622010c2eb004d006600c80c502aa00c40c1802110da225446440358eb61b3c3a886b324a23ae458c8c3480330efc00c4021804200c601a80188043249c01881830042009c01c8f29018a0c5c4b54039801200c402989bd1222006425b867912ee47fc2c1847b11a6269a018c0390043) (ReplayFast.packedGroup 6 0x3e00f800f00120a2401b40198b8a008c0078009077e007c12f800d011e158401280190bfa1dcc3bb86a70d661b3c0208f15006e0a9c928815902be1a7a00cc0ff092e006424d805a804b171400f802304620efc13386b90eee016c25f80330bf9007e006808f0ac2007c001803c803f001c01a400f803e003601f8003001a011400183bb00ca005402d806b001d007601a836500c5003e27385e309360f447ce8e5106b60b7c9228510801b014c03440078016003c2cb400384f2008c0068025001600ec12386ad0dfa00540018513011201fa001c023001a009427380232052003401d82470d4e1b2435686fd004a08e4026800b000614341e782df000e0fe4930801d009229f44a5403b8046015c0ad8062804b16e4026808f010e091c3558e430e5200947eb801f803e023a012c087048e1aac394808f001600ec457856109f20094082807717ea022a01dc6030bb2176c01d808300ce4b72006c0730017010c006800b07ae2394028816a808700341888f38801b00342f49035001a124c0058075011e008c02b805d02c201842ed847b115e024406d8042801b0254006804e812f29fc352404f812e002c1eb804f00ad025e04a809725963d1204bc02300160f5c00184df0472025406d8057011e1584821889b0a7d02561eb921b0822023c8af82df0c0602542b0804d009e000c26f802302c2141c394911b0061013e02680230c0602040274095a436002c02b404385be15040214093a1b6032c03940918b6a07ba046c08f02be008a034c067008e0424034407f89ce014c0014019808e019c00c40278692009a03ec31f004d016602c802680ef15140134071868a009a037c431004d01ae2148026803311d400c406988ee0062033c36700310186245801880a70f7400c404fa432023a026c04f190e0132027c07d077e0136035806f00c201ac0e58c2300dd0116301803080870ba401340419d5200d200fc56100ad003e00780430d22023c14e802b008a007c00481b325c2022c02186910502076c1079131001e072c1438041011e072c031853902660052021c29d001e06cc00f804311820402021c045011e00ac02140458bb200c2021c08f25c2022c2708155039619ec5f140419c16019a007c3bb001e023c01fc83b221a23044d1400f804e018400c81b3003e4b84045853709c200fc00a800f02aa141439586fd242e016a01fc2eb002900ee02680410076025401f401f850201a411082391fe900261418009207e089c8db83bf22fa0edc1e5911c8013002c00480270086023c1418619011a115c4618111009e01cc0768bfd00b2007c00e807105d6055466a8ec707160c4a004c0091d8e0a0c03b838921f201140d78577044e273c3f580628013014c1e2800880a740fc52740098016010c2bb828300ee11ec0aa80450776022c0d9808f011a020427080090a722f8c015c55f00b90026029802b003a157c004404587920a0c03b903f044e077c0ed88db008a0e0c62b4001800201fa047c001132d02360008880811700044cd408780022702041c0010f55020600086fe80fb000431640758002067a039c00107d901be00091e080d700048e5406780022aa2031c00112010176000897280b700044c8405780022462029c00113e1013600089fa80930004516404180022b7201fc00115e100f60008a0e8077000454440378002255201ac001128500c6000899e805700044ed4025800226b2011c001125d007e00089ba803b00044f24015800225fa004c485085a019a002c537004d000e11c804c8003002400088c1003a031402d801d0002005400480c502aa000c3a886a71d52180c0028944803b000479c910d001249c403988c10311000600480150002000c00587510d4e0074062815520fa091a00ec009001603ec824800120fa000c3a886f70016180c07d8001025a018c00c88cd206e25ea00ac001125600240088005a21a3ce4938806500e623040c185c9001601240c48103000a3c1c92783c10575004630189308013000400a892b221a0054482801500ca24a42738009064a024c2e48011003a09e411c89310252007a00ec01501260194001874f1bfa24a4498924506ce006497785670a8500460088015012601948e1893118fa34b2008c0150012004429e892c802b004400a801d0046056c000907d00de091a011c0150002245200ec0150002245400a801b018a3ca400187510d4e1724004853f000200440ad92471a6624fc83a825c802b0074008801502b6139c04980650046000c3a886a7048203342d085710032116c0744023818a230400e80a900220054273800300ae029c3a8401d802200540ad84e7001217242d98363000608e43a8875b0ea61a9c36782410b3616840498065003a031419287d10396021c02b926100320a1c46f897508b62a9a00ec065012600541b184e700c20eec00c802723aa12b40e5801102b6000c3a886a7048208cc11a85950b3e091c3ad86cf0eb21c743ab87310d0a1bdc0c18009003a255c4ce87c91302264c10a88df055603844ec805d033a06840fa811f05c2036419c84c10a3d0076008815b00061d4435382410b42091c22d803e802b048400e82791572008c00e801500060194273891b1226243c01d85710031007603281210306139c1818093003a44347338022803b17240e58661121e))) (q (q (ReplayFast.packedGroup 5 0xfda00cc4270089003600888690c06240c00980df001e17142708005004201bc6ba86fb0dea1ca43988dfd0a0a147c290816300fa467c00685fa802f00841fb8035233d004600888ec802b0fec37b826080230054008800b002601dc000803110da01640138019140229c400b91128033009c009886d00b200c4010890500ee006400bd111002d009e000892d0062009c14382890b2e2472013c00b0026003c03b8fff0eea1ba44368059004e249201ec00b130100ce005801b16610096005801b121d003e0078013009a159c28a80331ace17dc0128106806b178c1f483e704ee090a019c39f1f8e0cc416b8556801f09440074025849e003a011c02b0ecd006e01e8033006a06ec076801d0092009447b806f003643b40118cb0804b06ec00e801b007a01240198025006a03b410a805921da32ac4008bee807b00d407681cb0ece007402b81bb00a243b401e40578376006c8768ca0806700d4076886910da056c01981cb003a00f63b381bb00362cec650804f0ac222ba019c04910ee21a44368035003a056c12386ab0e5221f4019802120b1009601b803f006a00c402b81cb007a056c12386ad0cbe004c02c802501fa40b4010801d009d015e01e80350062056c02482470d5a1bf401f806f206e007a01ac0570002217400e803500be08540dd907d052214e4889872d0d9e1a1c556403580be180c00e82d320fa176429c81f31c620a542708877051a2fb418285812005003e02180348007003c0014057801e02ca000c0ad0001014e00792ba80a3003c23c404f801e2852026c8070001012622a8000808b395c00040438c220002020c00f12a500fe007894a807b003c478403b801e254201bc00f10e100d62ea8000800f13ec00340338002115403b4031801e247a017c001089a0162013c06f0042009a015d0b300010096037802f12f1008e2258000803f0004007807a803b046c000401980ee416200ac001023624aa009d20d0001003e30a80008013037c0098084800f13e481640039296028c43b40018016008c0318007001200040ad80568003003c00380090006072c0008a1b0069003e0318065011a0054011800100ca023c0038093078a013403b80210f7d003611a80e2800f00dc003802300ae180c01880030039001e30180070102008c0268001006a04540184001801a00042b180568003000402e400d800e00d400480370002003c886800c801f0004301815500ba00c42af808f0046139c08785d70226022a006c02b011d00063018031003e008c11883bf04be003404785e3001e006404592e125ba068c1ad80670002099424d86b70d721c243bb916308bd) (ReplayFast.packedGroup 3 0x14001907d1332003c036893f0512025c3444017803a000c43e400d8006007447e40058006007448a800b0035000e0058005001a0044012815f0a72000c2ec89690abe31ac00b8079003d0096005800511ed000e005800511ee002c002803f001a003c2e2801102be393c0128043001624e402a8029008e25e400180190e2d00960028024801b001400640178016072c016400d8c0600f2002c011001a180c8a5800b001e17142ec8011001a037c002815f0a7200dc0198e4f0b02012c01c8874801b004400280130a7213840108698800b002c008886901be006400685e303960124002802121621cac37e80170b42)) (q (ReplayFast.packedGroup 2 0x444bd801920fa21f4076804f001232a403880148003002c001800112fa00840158045084e1d9c00581cb000625f4008885d01da014c2ce800719510016000804100070014001801d0075001600580050396005c00e8011001a000c83e80ed0ece26344bd804f085a329c0178008800b002c00e86030022) (ReplayFast.packedGroup 0 0x2600740058001005626340e58023000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25850 : (runProg 6 (evenMask 217) (s25850,get4 s25850 0) p25850).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2878 := (m.sepC 55 (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3043 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4073 := (m.poolC true [13, 35] [2] 0 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4077 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4117 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6291 := (m.poolC false [12, 54] [60] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 30] [60] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 54] [60] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6447 := (m.poolC false [18, 54] [60] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6451 := (m.poolC false [20, 23] [60] 0 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6459 := (m.poolC false [20, 30] [60] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6491 := (m.poolC false [20, 54] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6499 := (m.poolC false [23, 30] [60] 0 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6511 := (m.poolC false [23, 36] [60] 0 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6531 := (m.poolC false [23, 54] [60] 0 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6547 := (m.poolC false [27, 36] [60] 0 0 (by decide))
  have Z6553 := (m.poolC false [27, 43] [57] 0 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6567 := (m.poolC false [27, 54] [60] 0 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6579 := (m.poolC false [30, 36] [60] 0 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6599 := (m.poolC false [30, 54] [60] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h14 h28 h30 h64 h75 h78 h84 h90 h91 h104 h107 h116 h117 h120
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u76 := (R u107 (R u91 (R u75 Z529 75) 91) 107)
  have u73 := (R u107 (R u91 (R u75 Z535 75) 91) 107)
  have u79 := (R u107 (R u91 (R u75 Z538 75) 91) 107)
  have u27 := (R u91 Z1341 91)
  have u40 := (R u104 Z2030 104)
  have u43 := (R u107 Z2189 107)
  have u53 := (R u117 Z2719 117)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u121 (R u107 (R u91 Z3060 91) 107) 121)
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have u118 := (R u126 (R u120 (R u117 Z2800 117) 120) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s25850 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4236,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u71 Z1165 71),(R Z5198 u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2171,Z6765,Z2171,Z2171⟩,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z247,(R (R (R Z4749 u14 14) u76 76) u78 78),Z247,Z247⟩,⟨(R u126 Z1535 126),(R Z5403 u90 90),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u62 Z2356 62),Z6988,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3506⟩,⟨⟨Z615,(R (R (R Z4919 u14 14) u78 78) u84 84),Z615,Z615⟩,⟨Z1749,Z5846,Z1749,Z1749⟩,⟨Z2581,(R Z7445 u28 28),Z2581,Z2581⟩,Z3725⟩,⟨⟨(R Z943 u27 27),(R (R Z5020 u14 14) u78 78),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1957,Z6459,Z1957,Z1957⟩,⟨(R u117 Z2863 117),(R (R Z7650 u28 28) u116 116),(R u117 Z2863 117),(R u117 Z2863 117)⟩,(R Z3996 u76 76)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4376,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u120 Z1212 120),Z5260,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u107 (R u75 Z2230 75) 107),Z6806,(R u107 (R u75 Z2230 75) 107),(R u107 (R u75 Z2230 75) 107)⟩,Z3319⟩,⟨⟨(R u7 Z316 7),(R (R Z4787 u76 76) u90 90),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1603 u79 79),Z5575,(R Z1603 u79 79),(R Z1603 u79 79)⟩,⟨(R Z2423 u43 43),Z7068,(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3547⟩,⟨⟨Z775,(R (R (R Z4940 u14 14) u78 78) u90 90),Z775,Z775⟩,⟨(R Z1787 u43 43),Z6014,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2635,(R Z7491 u28 28),Z2635,Z2635⟩,Z3764⟩,⟨⟨(R Z996 u28 28),(R (R Z5057 u84 84) u90 90),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R u104 (R u71 Z2012 71) 104),Z6531,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u57 Z2947 57),Z7714,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R Z4075 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4511,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5329 u90 90),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R Z2267 u43 43),(R (R Z6846 u28 28) u116 116),(R Z2267 u43 43),(R Z2267 u43 43)⟩,Z3375⟩,⟨⟨(R u71 Z361 71),(R Z4844 u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1656,Z5688,Z1656,Z1656⟩,⟨(R (R Z2475 u40 40) u64 64),(R Z7105 u116 116),(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,Z3610⟩,⟨⟨(R u65 Z840 65),(R (R Z4974 u14 14) u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1832,Z6154,Z1832,Z1832⟩,⟨Z2680,Z7563,Z2680,Z2680⟩,Z3830⟩,⟨⟨Z1082,(R Z5107 u84 84),Z1082,Z1082⟩,⟨(R u104 Z2071 104),(R Z6594 u116 116),(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u57 Z3019 57),(R (R Z7757 u28 28) u116 116),(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R (R Z4103 u14 14) u78 78)⟩⟩,⟨⟨⟨Z165,Z4691,Z165,Z165⟩,⟨Z1459,(R Z5363 u90 90),Z1459,Z1459⟩,⟨Z2318,Z6893,Z2318,Z2318⟩,Z3439⟩,⟨⟨Z460,(R Z4892 u76 76),Z460,Z460⟩,⟨Z1714,Z5767,Z1714,Z1714⟩,⟨(R u57 Z2509 57),(R Z7168 u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3645⟩,⟨⟨Z882,(R (R Z4996 u14 14) u78 78),Z882,Z882⟩,⟨Z1899,Z6367,Z1899,Z1899⟩,⟨(R u62 Z2790 62),Z7598,(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3873⟩,⟨⟨(R Z1127 u118 118),(R Z5151 u84 84),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u121 Z2126 121),Z6713,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u62 Z3182 62),(R Z7821 u116 116),(R u62 Z3182 62),(R u62 Z3182 62)⟩,(R Z4152 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4264 u90 90),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u71 Z1172 71),Z5223,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2180,Z6782,Z2180,Z2180⟩,(R u126 Z3291 126)⟩,⟨⟨Z285,(R (R Z4756 u76 76) u84 84),Z285,Z285⟩,⟨Z1557,(R Z5417 u90 90),Z1557,Z1557⟩,⟨(R u126 Z2377 126),(R (R Z6999 u28 28) u116 116),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3517⟩,⟨⟨(R (R (R Z646 u73 73) u78 78) u79 79),(R (R Z4924 u14 14) u78 78),(R (R (R Z646 u73 73) u78 78) u79 79),(R (R (R Z646 u73 73) u78 78) u79 79)⟩,⟨Z1754,Z5862,Z1754,Z1754⟩,⟨Z2586,(R Z7450 u28 28),Z2586,Z2586⟩,Z3739⟩,⟨⟨Z971,(R (R Z5034 u14 14) u78 78),Z971,Z971⟩,⟨(R u104 Z1965 104),Z6491,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u120 (R u104 Z2914 104) 120),Z7669,(R u120 (R u104 Z2914 104) 120),(R u120 (R u104 Z2914 104) 120)⟩,(R (R (R Z4052 u14 14) u78 78) u84 84)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4396,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u120 Z1224 120),Z5270,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2253,Z6811,Z2253,Z2253⟩,Z3326⟩,⟨⟨(R u71 Z322 71),(R (R Z4792 u76 76) u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5606,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2429,(R Z7080 u116 116),Z2429,Z2429⟩,Z3566⟩,⟨⟨(R Z780 u14 14),(R (R (R Z4945 u14 14) u78 78) u90 90),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R Z1791 u43 43),Z6030,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2652,(R Z7512 u28 28),Z2652,Z2652⟩,Z3780⟩,⟨⟨(R Z1046 u53 53),(R Z5066 u84 84),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u71 Z2019 71),(R Z6547 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2953 121),(R Z7728 u116 116),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R (R Z4080 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4567,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u91 Z1368 91),(R Z5340 u90 90),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R u107 Z2273 107),Z6865,(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3382⟩,⟨⟨(R u71 Z365 71),(R Z4851 u76 76),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u1 Z1666 1),Z5700,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u104 Z2482 104),(R Z7126 u116 116),(R u104 Z2482 104),(R u104 Z2482 104)⟩,Z3615⟩,⟨⟨(R u65 Z849 65),(R (R Z4980 u14 14) u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1844 u40 40),Z6294,(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R Z2689 u56 56),Z7581,(R Z2689 u56 56),(R Z2689 u56 56)⟩,Z3840⟩,⟨⟨(R Z1101 u30 30),(R Z5127 u84 84),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u120 (R u104 Z2075 104) 120),Z6618,(R u120 (R u104 Z2075 104) 120),(R u120 (R u104 Z2075 104) 120)⟩,⟨Z3071,Z7776,Z3071,Z3071⟩,(R (R Z4117 u14 14) u78 78)⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R (R (R (R Z4733 u14 14) u76 76) u78 78) u84 84),(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨(R Z1471 u30 30),(R Z5372 u90 90),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2325,Z6898,Z2325,Z2325⟩,Z3446⟩,⟨⟨(R (R (R (R Z487 u73 73) u76 76) u78 78) u90 90),(R Z4903 u76 76),(R (R (R (R Z487 u73 73) u76 76) u78 78) u90 90),(R (R (R (R Z487 u73 73) u76 76) u78 78) u90 90)⟩,⟨Z1724,Z5774,Z1724,Z1724⟩,⟨(R u121 Z2541 121),(R Z7322 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3654⟩,⟨⟨Z909,(R (R Z5002 u14 14) u78 78),Z909,Z909⟩,⟨(R u117 Z1911 117),Z6399,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2842,(R Z7616 u116 116),Z2842,Z2842⟩,Z3877⟩,⟨⟨(R u7 Z1135 7),(R Z5165 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2143,(R Z6721 u28 28),Z2143,Z2143⟩,⟨(R u126 Z3202 126),(R Z7830 u116 116),(R u126 Z3202 126),(R u126 Z3202 126)⟩,(R Z4172 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4288 u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1184,Z5245,Z1184,Z1184⟩,⟨Z2187,(R Z6791 u116 116),Z2187,Z2187⟩,(R u126 (R u120 Z3301 120) 126)⟩,⟨⟨(R Z295 u78 78),(R (R Z4768 u76 76) u90 90),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u91 Z1580 91),Z5519,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u126 Z2388 126),Z7018,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3524⟩,⟨⟨(R u7 Z713 7),(R (R Z4929 u14 14) u78 78),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1758,Z5970,Z1758,Z1758⟩,⟨(R Z2611 u118 118),Z7461,(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3754⟩,⟨⟨Z977,(R (R Z5040 u14 14) u78 78),Z977,Z977⟩,⟨(R u7 Z1990 7),Z6498,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2939 57),Z7684,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R (R Z4059 u14 14) u78 78) u90 90)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4416,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u57 Z1242 57),Z5286,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2257,Z6823,Z2257,Z2257⟩,Z3351⟩,⟨⟨(R (R u71 (R Z333 u67 67) 71) u79 79),(R (R Z4798 u76 76) u90 90),(R (R u71 (R Z333 u67 67) 71) u79 79),(R (R u71 (R Z333 u67 67) 71) u79 79)⟩,⟨Z1641,Z5662,Z1641,Z1641⟩,⟨(R u107 Z2439 107),Z7091,(R u107 Z2439 107),(R u107 Z2439 107)⟩,Z3589⟩,⟨⟨(R (R (R Z807 u76 76) u78 78) u79 79),(R (R (R Z4951 u14 14) u78 78) u90 90),(R (R (R Z807 u76 76) u78 78) u79 79),(R (R (R Z807 u76 76) u78 78) u79 79)⟩,⟨(R Z1814 u67 67),(R Z6062 u28 28),(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨(R (R Z2663 u116 116) u123 123),(R Z7527 u28 28),(R (R Z2663 u116 116) u123 123),(R (R Z2663 u116 116) u123 123)⟩,Z3789⟩,⟨⟨(R u117 Z1056 117),(R (R Z5076 u84 84) u90 90),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u120 (R u104 Z2059 104) 120),(R Z6558 u28 28),(R u120 (R u104 Z2059 104) 120),(R u120 (R u104 Z2059 104) 120)⟩,⟨(R (R (R u121 Z2964 121) u123 123) u125 125),(R Z7744 u28 28),(R (R (R u121 Z2964 121) u123 123) u125 125),(R (R (R u121 Z2964 121) u123 123) u125 125)⟩,(R (R Z4089 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4624,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u91 (R u75 Z1375 75) 91),(R Z5346 u90 90),(R u91 (R u75 Z1375 75) 91),(R u91 (R u75 Z1375 75) 91)⟩,⟨Z2280,Z6885,Z2280,Z2280⟩,Z3388⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R Z4866 u76 76),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R u65 Z1694 65),Z5731,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u104 Z2489 104),Z7137,(R u104 Z2489 104),(R u104 Z2489 104)⟩,Z3620⟩,⟨⟨(R u65 Z856 65),(R (R Z4985 u14 14) u78 78),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u104 Z1851 104),Z6318,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u117 Z2758 117),(R Z7588 u28 28),(R u117 Z2758 117),(R u117 Z2758 117)⟩,Z3859⟩,⟨⟨Z1108,(R Z5133 u84 84),Z1108,Z1108⟩,⟨(R u57 Z2089 57),Z6642,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z7792 u116 116),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩,(R Z4124 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4738 u14 14) u76 76) u78 78),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1485,(R Z5377 u90 90),Z1485,Z1485⟩,⟨(R Z2342 u125 125),Z6942,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3471⟩,⟨⟨(R (R (R Z491 u73 73) u78 78) u90 90),(R (R (R Z4908 u14 14) u78 78) u84 84),(R (R (R Z491 u73 73) u78 78) u90 90),(R (R (R Z491 u73 73) u78 78) u90 90)⟩,⟨Z1734,Z5788,Z1734,Z1734⟩,⟨(R u121 Z2548 121),Z7377,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3675⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5007 u14 14) u78 78),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1931,(R Z6410 u28 28),Z1931,Z1931⟩,⟨(R u120 (R u117 Z2854 117) 120),Z7629,(R u120 (R u117 Z2854 117) 120),(R u120 (R u117 Z2854 117) 120)⟩,Z3881⟩,⟨⟨(R u7 Z1143 7),(R Z5176 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2154,Z6735,Z2154,Z2154⟩,⟨(R u126 Z3209 126),Z7839,(R u126 Z3209 126),(R u126 Z3209 126)⟩,(R Z4191 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4308 u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1203,Z5253,Z1203,Z1203⟩,⟨(R u107 Z2220 107),(R Z6796 u28 28),(R u107 Z2220 107),(R u107 Z2220 107)⟩,(R u126 (R u120 Z3305 120) 126)⟩,⟨⟨(R u7 Z305 7),(R Z4778 u76 76),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1588,Z5532,Z1588,Z1588⟩,⟨Z2403,Z7033,Z2403,Z2403⟩,Z3531⟩,⟨⟨(R u7 Z725 7),(R (R Z4935 u14 14) u78 78),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1762,(R Z5990 u28 28),Z1762,Z1762⟩,⟨Z2620,Z7473,Z2620,Z2620⟩,Z3759⟩,⟨⟨Z986,(R (R Z5046 u14 14) u78 78),Z986,Z986⟩,⟨(R u7 Z1996 7),Z6511,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2943 57),(R (R Z7695 u28 28) u116 116),(R u57 Z2943 57),(R u57 Z2943 57)⟩,(R (R Z4068 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4452,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5297,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2261,(R Z6837 u116 116),Z2261,Z2261⟩,Z3357⟩,⟨⟨(R u7 Z337 7),(R Z4839 u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1650,Z5670,Z1650,Z1650⟩,⟨Z2455,Z7095,Z2455,Z2455⟩,Z3596⟩,⟨⟨(R u1 Z817 1),(R (R Z4969 u14 14) u78 78),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1822,Z6114,Z1822,Z1822⟩,⟨Z2670,Z7548,Z2670,Z2670⟩,Z3818⟩,⟨⟨Z1070,(R (R Z5083 u84 84) u90 90),Z1070,Z1070⟩,⟨(R u104 Z2067 104),Z6574,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7748 u28 28),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,(R (R Z4095 u14 14) u78 78)⟩⟩,⟨⟨⟨Z161,Z4651,Z161,Z161⟩,⟨(R (R u91 Z1389 91) u123 123),(R Z5357 u90 90),(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨Z2295,Z6889,Z2295,Z2295⟩,Z3415⟩,⟨⟨(R u1 Z396 1),(R Z4882 u76 76),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u65 Z1703 65),Z5741,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u104 Z2498 104),Z7152,(R u104 Z2498 104),(R u104 Z2498 104)⟩,Z3637⟩,⟨⟨Z873,(R (R Z4991 u14 14) u78 78),Z873,Z873⟩,⟨(R Z1868 u116 116),(R Z6342 u116 116),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),(R Z7593 u28 28),(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩,Z3863⟩,⟨⟨Z1119,(R Z5142 u84 84),Z1119,Z1119⟩,⟨(R u121 Z2115 121),Z6690,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7813 u116 116),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩,(R Z4136 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z4743 u14 14) u76 76) u78 78),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1496 u125 125),(R Z5396 u90 90),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R Z2347 u125 125),(R Z6972 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3498⟩,⟨⟨Z564,(R (R (R Z4913 u14 14) u78 78) u84 84),Z564,Z564⟩,⟨Z1741,Z5831,Z1741,Z1741⟩,⟨Z2572,(R Z7409 u116 116),Z2572,Z2572⟩,Z3710⟩,⟨⟨Z921,(R (R Z5014 u14 14) u78 78),Z921,Z921⟩,⟨Z1949,Z6447,Z1949,Z1949⟩,⟨(R u120 Z2858 120),Z7639,(R u120 Z2858 120),(R u120 Z2858 120)⟩,(R (R (R Z3973 u14 14) u76 76) u78 78)⟩,⟨⟨(R u7 Z1149 7),(R Z5185 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2161,Z6739,Z2161,Z2161⟩,(R Z3232 u64 64),Z4223⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4251,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u71 Z1167 71),(R Z5201 u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2173,Z6766,Z2173,Z2173⟩,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R Z268 u14 14),(R (R (R Z4750 u14 14) u76 76) u78 78),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u126 Z1541 126),(R Z5406 u90 90),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u62 Z2360 62),(R Z6990 u116 116),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3509⟩,⟨⟨Z618,(R (R (R Z4920 u14 14) u78 78) u84 84),Z618,Z618⟩,⟨Z1750,Z5852,Z1750,Z1750⟩,⟨Z2582,(R Z7446 u28 28),Z2582,Z2582⟩,Z3729⟩,⟨⟨(R u91 Z958 91),(R (R Z5029 u14 14) u78 78),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1959,Z6462,Z1959,Z1959⟩,⟨(R u117 Z2864 117),Z7653,(R u117 Z2864 117),(R u117 Z2864 117)⟩,(R Z4027 u76 76)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4379,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u120 Z1217 120),Z5261,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u107 (R u75 Z2233 75) 107),Z6807,(R u107 (R u75 Z2233 75) 107),(R u107 (R u75 Z2233 75) 107)⟩,Z3321⟩,⟨⟨(R u7 Z317 7),(R (R Z4788 u76 76) u90 90),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1606,Z5586,Z1606,Z1606⟩,⟨(R Z2426 u43 43),(R Z7072 u28 28),(R Z2426 u43 43),(R Z2426 u43 43)⟩,Z3550⟩,⟨⟨Z777,(R (R (R Z4941 u14 14) u78 78) u90 90),Z777,Z777⟩,⟨Z1788,Z6018,Z1788,Z1788⟩,⟨Z2636,(R Z7499 u116 116),Z2636,Z2636⟩,Z3765⟩,⟨⟨Z1023,(R Z5061 u84 84),Z1023,Z1023⟩,⟨(R u104 (R u71 Z2013 71) 104),(R Z6534 u28 28),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u57 Z2948 57),(R Z7716 u116 116),(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R (R Z4076 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4523,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5332 u90 90),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u107 Z2269 107),Z6856,(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3376⟩,⟨⟨(R u71 Z362 71),(R Z4847 u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1658,Z5691,Z1658,Z1658⟩,⟨(R Z2477 u64 64),Z7110,(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3611⟩,⟨⟨(R u65 Z843 65),(R (R Z4977 u14 14) u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1833,(R Z6162 u116 116),Z1833,Z1833⟩,⟨Z2681,Z7567,Z2681,Z2681⟩,Z3833⟩,⟨⟨Z1088,(R Z5121 u84 84),Z1088,Z1088⟩,⟨(R u120 (R u104 Z2072 104) 120),Z6599,(R u120 (R u104 Z2072 104) 120),(R u120 (R u104 Z2072 104) 120)⟩,⟨(R u57 Z3020 57),(R (R Z7764 u28 28) u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R (R Z4104 u14 14) u78 78)⟩⟩,⟨⟨⟨Z166,Z4692,Z166,Z166⟩,⟨Z1461,(R Z5365 u90 90),Z1461,Z1461⟩,⟨Z2319,Z6894,Z2319,Z2319⟩,Z3441⟩,⟨⟨(R Z461 u14 14),(R Z4893 u76 76),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1717,Z5768,Z1717,Z1717⟩,⟨(R Z2530 u53 53),Z7169,(R Z2530 u53 53),(R Z2530 u53 53)⟩,Z3647⟩,⟨⟨Z884,(R (R Z4997 u14 14) u78 78),Z884,Z884⟩,⟨(R u117 Z1900 117),Z6374,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u62 Z2792 62),Z7601,(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3874⟩,⟨⟨(R Z1128 u118 118),(R Z5152 u84 84),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2136,Z6716,Z2136,Z2136⟩,⟨(R u62 Z3191 62),Z7822,(R u62 Z3191 62),(R u62 Z3191 62)⟩,(R Z4159 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4275 u90 90),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u71 Z1174 71),Z5224,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2183,(R Z6783 u28 28),Z2183,Z2183⟩,(R u126 (R u120 Z3292 120) 126)⟩,⟨⟨Z289,(R (R Z4758 u76 76) u84 84),Z289,Z289⟩,⟨Z1562,Z5509,Z1562,Z1562⟩,⟨(R u126 Z2380 126),Z7002,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3519⟩,⟨⟨(R (R (R Z647 u73 73) u78 78) u79 79),(R (R Z4925 u14 14) u78 78),(R (R (R Z647 u73 73) u78 78) u79 79),(R (R (R Z647 u73 73) u78 78) u79 79)⟩,⟨Z1755,Z5868,Z1755,Z1755⟩,⟨Z2596,(R (R Z7451 u28 28) u116 116),Z2596,Z2596⟩,Z3741⟩,⟨⟨Z973,(R (R Z5035 u14 14) u78 78),Z973,Z973⟩,⟨Z1968,(R Z6493 u28 28),Z1968,Z1968⟩,⟨(R u120 (R u104 Z2924 104) 120),Z7672,(R u120 (R u104 Z2924 104) 120),(R u120 (R u104 Z2924 104) 120)⟩,(R (R Z4053 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4399,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u120 Z1228 120),Z5271,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2254,Z6815,Z2254,Z2254⟩,Z3333⟩,⟨⟨(R u71 Z325 71),(R (R Z4793 u76 76) u90 90),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5638,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2430,Z7084,Z2430,Z2430⟩,Z3568⟩,⟨⟨Z783,(R (R (R Z4946 u14 14) u78 78) u90 90),Z783,Z783⟩,⟨(R u107 Z1799 107),Z6046,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2655,Z7518,Z2655,Z2655⟩,Z3782⟩,⟨⟨(R Z1049 u53 53),(R Z5067 u84 84),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u71 Z2022 71),(R Z6553 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2961 121),Z7729,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4081 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4568,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u91 Z1369 91),(R Z5341 u90 90),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R u107 Z2274 107),(R Z6867 u116 116),(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3384⟩,⟨⟨(R u71 Z366 71),(R Z4861 u76 76),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u1 Z1672 1),Z5701,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u104 Z2485 104),(R Z7128 u28 28),(R u104 Z2485 104),(R u104 Z2485 104)⟩,Z3616⟩,⟨⟨(R u65 Z851 65),(R (R Z4981 u14 14) u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u104 Z1845 104),Z6306,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R Z2691 u56 56),Z7584,(R Z2691 u56 56),(R Z2691 u56 56)⟩,Z3850⟩,⟨⟨(R Z1102 u30 30),(R Z5128 u84 84),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u120 (R u104 Z2076 104) 120),(R Z6622 u116 116),(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,⟨(R Z3092 u64 64),(R Z7780 u116 116),(R Z3092 u64 64),(R Z3092 u64 64)⟩,(R (R Z4119 u14 14) u78 78)⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),(R (R (R Z4734 u14 14) u76 76) u78 78),(R (R (R Z191 u67 67) u76 76) u84 84),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨(R Z1472 u30 30),(R Z5374 u90 90),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2330,(R Z6899 u116 116),Z2330,Z2330⟩,Z3447⟩,⟨⟨(R (R (R Z488 u73 73) u76 76) u78 78),(R (R (R Z4904 u14 14) u78 78) u84 84),(R (R (R Z488 u73 73) u76 76) u78 78),(R (R (R Z488 u73 73) u76 76) u78 78)⟩,⟨Z1726,Z5777,Z1726,Z1726⟩,⟨(R u121 Z2542 121),(R Z7355 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3661⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5004 u14 14) u78 78),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u117 Z1914 117),Z6406,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R (R Z2848 u53 53) u56 56),Z7617,(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩,Z3878⟩,⟨⟨(R u7 Z1137 7),(R Z5166 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2145,Z6732,Z2145,Z2145⟩,⟨(R u126 Z3203 126),Z7831,(R u126 Z3203 126),(R u126 Z3203 126)⟩,(R Z4184 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4291 u90 90),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1187,Z5246,Z1187,Z1187⟩,⟨Z2188,Z6793,Z2188,Z2188⟩,(R u126 Z3302 126)⟩,⟨⟨Z296,(R Z4772 u76 76),Z296,Z296⟩,⟨Z1581,Z5521,Z1581,Z1581⟩,⟨(R u126 Z2391 126),Z7021,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3525⟩,⟨⟨(R u7 Z714 7),(R (R Z4930 u14 14) u78 78),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1759,Z5974,Z1759,Z1759⟩,⟨(R (R Z2612 u116 116) u118 118),(R Z7466 u116 116),(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,Z3755⟩,⟨⟨Z980,(R (R Z5041 u14 14) u78 78),Z980,Z980⟩,⟨(R u7 Z1992 7),Z6499,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2940 57),(R Z7690 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R (R Z4060 u14 14) u78 78) u90 90)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4419,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u57 Z1244 57),Z5291,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2258,Z6826,Z2258,Z2258⟩,Z3352⟩,⟨⟨Z334,(R Z4814 u76 76),Z334,Z334⟩,⟨Z1643,Z5665,Z1643,Z1643⟩,⟨(R u107 Z2444 107),Z7092,(R u107 Z2444 107),(R u107 Z2444 107)⟩,Z3591⟩,⟨⟨(R (R Z808 u78 78) u79 79),(R (R Z4966 u14 14) u78 78),(R (R Z808 u78 78) u79 79),(R (R Z808 u78 78) u79 79)⟩,⟨Z1818,Z6074,Z1818,Z1818⟩,⟨(R (R Z2664 u116 116) u123 123),(R (R Z7529 u28 28) u116 116),(R (R Z2664 u116 116) u123 123),(R (R Z2664 u116 116) u123 123)⟩,Z3799⟩,⟨⟨(R u117 Z1058 117),(R (R Z5078 u84 84) u90 90),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u104 Z2061 104),(R (R Z6562 u28 28) u116 116),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7745 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R (R Z4091 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4627,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u91 (R u75 Z1379 75) 91),(R Z5352 u90 90),(R u91 (R u75 Z1379 75) 91),(R u91 (R u75 Z1379 75) 91)⟩,⟨Z2282,Z6886,Z2282,Z2282⟩,Z3390⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z4867 u76 76),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u65 Z1695 65),Z5732,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u104 Z2491 104),Z7141,(R u104 Z2491 104),(R u104 Z2491 104)⟩,Z3632⟩,⟨⟨Z859,(R (R Z4986 u14 14) u78 78),Z859,Z859⟩,⟨(R u104 Z1855 104),Z6322,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u117 Z2761 117),(R Z7589 u28 28),(R u117 Z2761 117),(R u117 Z2761 117)⟩,Z3860⟩,⟨⟨Z1113,(R Z5136 u84 84),Z1113,Z1113⟩,⟨(R u57 Z2100 57),(R Z6646 u116 116),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R Z3118 u116 116) u123 123),Z7799,(R (R Z3118 u116 116) u123 123),(R (R Z3118 u116 116) u123 123)⟩,(R (R Z4127 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4739 u14 14) u76 76) u78 78),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1487,(R Z5380 u90 90),Z1487,Z1487⟩,⟨(R Z2344 u125 125),Z6955,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3472⟩,⟨⟨Z557,(R (R (R Z4909 u14 14) u78 78) u84 84),Z557,Z557⟩,⟨Z1735,Z5818,Z1735,Z1735⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7393 u116 116),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3677⟩,⟨⟨(R Z915 u90 90),(R (R Z5010 u14 14) u78 78),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1943,(R Z6411 u28 28),Z1943,Z1943⟩,⟨(R u120 (R u117 Z2855 117) 120),(R Z7630 u116 116),(R u120 (R u117 Z2855 117) 120),(R u120 (R u117 Z2855 117) 120)⟩,Z3882⟩,⟨⟨(R u7 Z1145 7),(R Z5178 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2157,Z6736,Z2157,Z2157⟩,⟨(R u126 (R (R Z3210 u118 118) u125 125) 126),(R Z7851 u116 116),(R u126 (R (R Z3210 u118 118) u125 125) 126),(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩,Z4199⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4311 u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1205 u56 56),Z5256,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u107 (R u75 Z2222 75) 107),Z6797,(R u107 (R u75 Z2222 75) 107),(R u107 (R u75 Z2222 75) 107)⟩,(R u126 Z3306 126)⟩,⟨⟨(R u7 Z306 7),(R Z4782 u76 76),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u91 Z1590 91),Z5534,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2404,Z7055,Z2404,Z2404⟩,Z3534⟩,⟨⟨Z758,(R (R Z4936 u14 14) u78 78),Z758,Z758⟩,⟨Z1763,Z5994,Z1763,Z1763⟩,⟨Z2623,Z7475,Z2623,Z2623⟩,Z3760⟩,⟨⟨Z989,(R (R Z5049 u14 14) u78 78),Z989,Z989⟩,⟨(R u7 Z1997 7),Z6518,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2944 57),(R Z7696 u28 28),(R u57 Z2944 57),(R u57 Z2944 57)⟩,(R (R Z4071 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4464,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5301,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2262,(R Z6839 u28 28),Z2262,Z2262⟩,Z3359⟩,⟨⟨(R u7 Z339 7),(R Z4841 u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1652,Z5671,Z1652,Z1652⟩,⟨Z2458,Z7096,Z2458,Z2458⟩,Z3606⟩,⟨⟨(R u1 Z821 1),(R (R Z4971 u14 14) u78 78),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1826,Z6115,Z1826,Z1826⟩,⟨Z2674,Z7551,Z2674,Z2674⟩,Z3823⟩,⟨⟨Z1076,(R (R Z5086 u84 84) u90 90),Z1076,Z1076⟩,⟨(R u120 (R u104 Z2068 104) 120),Z6579,(R u120 (R u104 Z2068 104) 120),(R u120 (R u104 Z2068 104) 120)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z7752 u28 28) u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R (R Z4096 u14 14) u78 78)⟩⟩,⟨⟨⟨Z162,Z4671,Z162,Z162⟩,⟨(R u91 Z1427 91),(R Z5358 u90 90),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2308,Z6890,Z2308,Z2308⟩,Z3417⟩,⟨⟨Z440,(R Z4883 u76 76),Z440,Z440⟩,⟨(R u65 Z1704 65),Z5742,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u104 Z2500 104),Z7154,(R u104 Z2500 104),(R u104 Z2500 104)⟩,Z3641⟩,⟨⟨Z875,(R (R Z4992 u14 14) u78 78),Z875,Z875⟩,⟨Z1871,Z6354,Z1871,Z1871⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),(R Z7594 u28 28),(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩,Z3864⟩,⟨⟨(R Z1124 u118 118),(R Z5146 u84 84),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u121 Z2117 121),(R Z6694 u116 116),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7814,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩,(R Z4140 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z4744 u14 14) u76 76) u78 78),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1498 u125 125),(R Z5397 u90 90),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2348,Z6976,Z2348,Z2348⟩,Z3501⟩,⟨⟨(R (R Z569 u11 11) u28 28),(R (R (R Z4914 u14 14) u78 78) u84 84),(R (R Z569 u11 11) u28 28),(R (R Z569 u11 11) u28 28)⟩,⟨Z1743,Z5838,Z1743,Z1743⟩,⟨Z2573,(R Z7413 u28 28),Z2573,Z2573⟩,Z3712⟩,⟨⟨(R Z938 u27 27),(R (R Z5015 u14 14) u78 78),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u104 Z1951 104),Z6450,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u120 Z2859 120),(R Z7641 u116 116),(R u120 Z2859 120),(R u120 Z2859 120)⟩,(R (R (R Z3975 u14 14) u76 76) u78 78)⟩,⟨⟨(R u71 Z1158 71),(R Z5192 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2162,Z6740,Z2162,Z2162⟩,(R Z3233 u64 64),Z4227⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4259 u90 90),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z1169 71),(R Z5206 u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2175,Z6767,Z2175,Z2175⟩,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R Z269 u14 14),(R (R Z4751 u76 76) u84 84),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R (R Z1547 u78 78) u90 90),(R Z5407 u90 90),(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩,⟨(R u62 Z2362 62),(R Z6994 u28 28),(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3512⟩,⟨⟨(R Z620 u14 14),(R (R (R Z4921 u14 14) u78 78) u90 90),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1752,Z5855,Z1752,Z1752⟩,⟨Z2584,(R Z7447 u28 28),Z2584,Z2584⟩,Z3735⟩,⟨⟨(R u91 Z961 91),(R (R Z5030 u14 14) u78 78),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u104 Z1961 104),Z6466,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u117 Z2865 117),Z7663,(R u117 Z2865 117),(R u117 Z2865 117)⟩,(R Z4047 u76 76)⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u73 73),Z4383,(R (R (R u65 Z34 65) u67 67) u73 73),(R (R (R u65 Z34 65) u67 67) u73 73)⟩,⟨Z1222,Z5266,Z1222,Z1222⟩,⟨(R (R u107 Z2236 107) u123 123),(R Z6808 u28 28),(R (R u107 Z2236 107) u123 123),(R (R u107 Z2236 107) u123 123)⟩,Z3323⟩,⟨⟨(R u71 Z318 71),(R (R Z4789 u76 76) u90 90),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1614,Z5593,Z1614,Z1614⟩,⟨(R Z2427 u43 43),Z7074,(R Z2427 u43 43),(R Z2427 u43 43)⟩,Z3563⟩,⟨⟨Z778,(R (R (R Z4942 u14 14) u78 78) u90 90),Z778,Z778⟩,⟨(R Z1789 u43 43),(R Z6022 u116 116),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2638,Z7508,Z2638,Z2638⟩,Z3776⟩,⟨⟨Z1025,(R Z5062 u84 84),Z1025,Z1025⟩,⟨(R u71 Z2016 71),(R Z6538 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2951 121),Z7717,(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R (R Z4077 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4531,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1312 u28 28),(R Z5333 u90 90),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u107 Z2270 107),Z6859,(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3378⟩,⟨⟨(R u71 Z363 71),(R Z4848 u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1659,Z5693,Z1659,Z1659⟩,⟨(R (R Z2478 u40 40) u64 64),Z7120,(R (R Z2478 u40 40) u64 64),(R (R Z2478 u40 40) u64 64)⟩,Z3613⟩,⟨⟨(R u65 Z845 65),(R (R Z4978 u14 14) u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1834,Z6271,Z1834,Z1834⟩,⟨Z2682,(R Z7568 u28 28),Z2682,Z2682⟩,Z3835⟩,⟨⟨(R Z1097 u30 30),(R Z5122 u84 84),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u120 (R u104 Z2073 104) 120),Z6602,(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,⟨(R u57 Z3029 57),(R Z7765 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R (R Z4115 u14 14) u78 78)⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),Z4704,(R (R (R Z188 u67 67) u76 76) u84 84),(R (R (R Z188 u67 67) u76 76) u84 84)⟩,⟨(R Z1469 u30 30),(R Z5366 u90 90),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2320,Z6895,Z2320,Z2320⟩,Z3443⟩,⟨⟨(R Z462 u14 14),(R Z4896 u76 76),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1720,Z5769,Z1720,Z1720⟩,⟨(R u121 Z2535 121),Z7294,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3649⟩,⟨⟨Z888,(R (R Z5000 u14 14) u78 78),Z888,Z888⟩,⟨(R u117 Z1903 117),Z6386,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R (R Z2795 u53 53) u56 56),(R Z7603 u116 116),(R (R Z2795 u53 53) u56 56),(R (R Z2795 u53 53) u56 56)⟩,Z3875⟩,⟨⟨Z1129,(R Z5155 u84 84),Z1129,Z1129⟩,⟨Z2140,Z6718,Z2140,Z2140⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z7828 u116 116),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩,(R Z4163 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4283 u90 90),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u71 Z1175 71),Z5227,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2185,Z6785,Z2185,Z2185⟩,(R u126 Z3293 126)⟩,⟨⟨Z292,(R (R Z4761 u76 76) u84 84),Z292,Z292⟩,⟨Z1563,Z5510,Z1563,Z1563⟩,⟨(R u126 Z2382 126),Z7005,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3521⟩,⟨⟨(R (R Z651 u73 73) u79 79),(R (R Z4926 u14 14) u78 78),(R (R Z651 u73 73) u79 79),(R (R Z651 u73 73) u79 79)⟩,⟨Z1756,Z5954,Z1756,Z1756⟩,⟨(R (R Z2607 u116 116) u118 118),(R Z7452 u28 28),(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,Z3750⟩,⟨⟨Z974,(R (R Z5036 u14 14) u78 78),Z974,Z974⟩,⟨(R Z1975 u118 118),(R Z6494 u28 28),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u120 (R (R Z2926 u116 116) u118 118) 120),Z7674,(R u120 (R (R Z2926 u116 116) u118 118) 120),(R u120 (R (R Z2926 u116 116) u118 118) 120)⟩,(R (R Z4055 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4400,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1229 u84 84),Z5275,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2255,(R Z6816 u116 116),Z2255,Z2255⟩,Z3337⟩,⟨⟨(R u71 Z326 71),(R (R Z4794 u76 76) u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1634,Z5641,Z1634,Z1634⟩,⟨(R u107 Z2433 107),Z7086,(R u107 Z2433 107),(R u107 Z2433 107)⟩,Z3569⟩,⟨⟨(R (R (R Z805 u76 76) u78 78) u79 79),(R (R (R Z4947 u14 14) u78 78) u90 90),(R (R (R Z805 u76 76) u78 78) u79 79),(R (R (R Z805 u76 76) u78 78) u79 79)⟩,⟨(R u107 Z1805 107),Z6054,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R (R Z2660 u116 116) u123 123),(R Z7520 u116 116),(R (R Z2660 u116 116) u123 123),(R (R Z2660 u116 116) u123 123)⟩,Z3783⟩,⟨⟨Z1051,(R Z5071 u84 84),Z1051,Z1051⟩,⟨(R u71 Z2023 71),(R Z6554 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2962 121),(R Z7733 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R Z4083 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4584,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u91 (R u75 Z1370 75) 91),(R Z5342 u90 90),(R u91 (R u75 Z1370 75) 91),(R u91 (R u75 Z1370 75) 91)⟩,⟨(R u107 Z2276 107),Z6870,(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3385⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R Z4862 u76 76),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u65 Z1689 65),Z5711,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2487,(R Z7133 u28 28),Z2487,Z2487⟩,Z3618⟩,⟨⟨(R u65 Z853 65),(R (R Z4983 u14 14) u78 78),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1848,(R Z6310 u28 28),Z1848,Z1848⟩,⟨(R Z2692 u56 56),(R Z7586 u116 116),(R Z2692 u56 56),(R Z2692 u56 56)⟩,Z3854⟩,⟨⟨Z1103,(R Z5131 u84 84),Z1103,Z1103⟩,⟨(R u104 Z2078 104),Z6630,(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨(R (R Z3093 u28 28) u64 64),Z7781,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩,(R (R Z4120 u14 14) u78 78)⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u76 76) u84 84),(R (R (R (R Z4735 u14 14) u76 76) u78 78) u90 90),(R (R (R Z192 u67 67) u76 76) u84 84),(R (R (R Z192 u67 67) u76 76) u84 84)⟩,⟨Z1478,(R Z5375 u90 90),Z1478,Z1478⟩,⟨Z2332,Z6900,Z2332,Z2332⟩,Z3469⟩,⟨⟨(R (R (R (R Z489 u73 73) u76 76) u78 78) u90 90),(R (R (R (R Z4905 u14 14) u78 78) u84 84) u90 90),(R (R (R (R Z489 u73 73) u76 76) u78 78) u90 90),(R (R (R (R Z489 u73 73) u76 76) u78 78) u90 90)⟩,⟨Z1729,Z5778,Z1729,Z1729⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7358 u28 28),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3663⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5005 u14 14) u78 78),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1919,Z6407,Z1919,Z1919⟩,⟨(R u120 (R u117 Z2852 117) 120),Z7619,(R u120 (R u117 Z2852 117) 120),(R u120 (R u117 Z2852 117) 120)⟩,Z3879⟩,⟨⟨(R u7 Z1139 7),(R Z5171 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2149,Z6733,Z2149,Z2149⟩,⟨(R u126 Z3205 126),(R Z7832 u116 116),(R u126 Z3205 126),(R u126 Z3205 126)⟩,(R Z4187 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4292 u90 90),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1193,Z5248,Z1193,Z1193⟩,⟨(R u107 Z2217 107),Z6794,(R u107 Z2217 107),(R u107 Z2217 107)⟩,(R u126 Z3303 126)⟩,⟨⟨(R Z297 u78 78),(R Z4774 u76 76),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u91 Z1584 91),Z5527,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2396 u78 78),Z7023,(R Z2396 u78 78),(R Z2396 u78 78)⟩,Z3528⟩,⟨⟨(R u7 Z719 7),(R (R Z4931 u14 14) u78 78),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1760,Z5978,Z1760,Z1760⟩,⟨Z2613,Z7468,Z2613,Z2613⟩,Z3756⟩,⟨⟨Z982,(R (R Z5042 u14 14) u78 78),Z982,Z982⟩,⟨(R u7 Z1993 7),Z6502,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2941 57),(R Z7691 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R Z4065 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4420,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u57 Z1245 57),Z5292,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2259,(R Z6829 u28 28),Z2259,Z2259⟩,Z3353⟩,⟨⟨(R u7 Z335 7),(R Z4816 u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1646,Z5666,Z1646,Z1646⟩,⟨(R Z2451 u79 79),(R Z7093 u116 116),(R Z2451 u79 79),(R Z2451 u79 79)⟩,Z3593⟩,⟨⟨(R (R Z809 u76 76) u79 79),(R (R Z4967 u14 14) u78 78),(R (R Z809 u76 76) u79 79),(R (R Z809 u76 76) u79 79)⟩,⟨Z1820,Z6086,Z1820,Z1820⟩,⟨Z2668,Z7532,Z2668,Z2668⟩,Z3800⟩,⟨⟨(R u117 Z1064 117),(R (R Z5081 u84 84) u90 90),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u120 (R u104 Z2062 104) 120),(R Z6567 u28 28),(R u120 (R u104 Z2062 104) 120),(R u120 (R u104 Z2062 104) 120)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R (R Z7746 u28 28) u116 116),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R (R Z4092 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4644,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u91 (R u75 Z1381 75) 91),(R Z5353 u90 90),(R u91 (R u75 Z1381 75) 91),(R u91 (R u75 Z1381 75) 91)⟩,⟨Z2285,Z6887,Z2285,Z2285⟩,Z3412⟩,⟨⟨(R u1 Z392 1),(R Z4876 u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u65 Z1698 65),Z5736,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u104 Z2495 104),Z7148,(R u104 Z2495 104),(R u104 Z2495 104)⟩,Z3633⟩,⟨⟨Z864,(R (R Z4989 u14 14) u78 78),Z864,Z864⟩,⟨(R u104 Z1857 104),Z6334,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u117 Z2764 117),(R Z7590 u28 28),(R u117 Z2764 117),(R u117 Z2764 117)⟩,Z3861⟩,⟨⟨Z1114,(R Z5138 u84 84),Z1114,Z1114⟩,⟨(R u57 Z2102 57),Z6650,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R (R Z3119 u116 116) u123 123),(R Z7801 u116 116),(R (R Z3119 u116 116) u123 123),(R (R Z3119 u116 116) u123 123)⟩,(R (R Z4128 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4740 u14 14) u76 76) u78 78),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1490,(R Z5381 u90 90),Z1490,Z1490⟩,⟨(R Z2345 u125 125),(R Z6957 u116 116),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3477⟩,⟨⟨Z559,(R (R (R Z4910 u14 14) u78 78) u84 84),Z559,Z559⟩,⟨Z1736,Z5822,Z1736,Z1736⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7394,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3707⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z5011 u14 14) u78 78),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z1945 u40 40),Z6418,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u120 Z2856 120),Z7631,(R u120 Z2856 120),(R u120 Z2856 120)⟩,Z3883⟩,⟨⟨(R u7 Z1146 7),(R Z5181 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2159,Z6737,Z2159,Z2159⟩,⟨Z3211,(R Z7852 u116 116),Z3211,Z3211⟩,Z4211⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4312 u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1207 u56 56),Z5257,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u107 (R u75 Z2224 75) 107),Z6799,(R u107 (R u75 Z2224 75) 107),(R u107 (R u75 Z2224 75) 107)⟩,Z3317⟩,⟨⟨(R u7 Z314 7),(R Z4783 u76 76),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u91 Z1592 91),Z5545,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2409,Z7060,Z2409,Z2409⟩,Z3545⟩,⟨⟨Z764,(R (R (R Z4938 u14 14) u78 78) u90 90),Z764,Z764⟩,⟨Z1764,Z5998,Z1764,Z1764⟩,⟨Z2632,Z7485,Z2632,Z2632⟩,Z3762⟩,⟨⟨(R Z992 u28 28),(R (R Z5050 u14 14) u78 78),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u104 (R u71 Z2007 71) 104),Z6522,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u57 Z2945 57),Z7708,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z4072 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4468,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u121 Z1279 121),Z5302,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2264 u43 43),(R Z6841 u28 28),(R Z2264 u43 43),(R Z2264 u43 43)⟩,Z3372⟩,⟨⟨(R u7 Z340 7),(R Z4842 u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1654,Z5686,Z1654,Z1654⟩,⟨Z2461,(R Z7097 u28 28),Z2461,Z2461⟩,Z3608⟩,⟨⟨(R u1 Z823 1),(R (R Z4972 u14 14) u78 78),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1827,Z6126,Z1827,Z1827⟩,⟨Z2675,Z7553,Z2675,Z2675⟩,Z3824⟩,⟨⟨Z1077,(R (R Z5087 u84 84) u90 90),Z1077,Z1077⟩,⟨(R u104 Z2069 104),Z6586,(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7753 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R (R Z4099 u14 14) u78 78)⟩⟩,⟨⟨⟨Z163,Z4676,Z163,Z163⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5361 u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2310,(R Z6891 u28 28),Z2310,Z2310⟩,Z3433⟩,⟨⟨Z450,(R Z4884 u76 76),Z450,Z450⟩,⟨Z1706,Z5752,Z1706,Z1706⟩,⟨Z2503,Z7157,Z2503,Z2503⟩,Z3642⟩,⟨⟨Z877,(R (R Z4994 u14 14) u78 78),Z877,Z877⟩,⟨Z1893,Z6358,Z1893,Z1893⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R Z7595 u28 28) u116 116),(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩,Z3866⟩,⟨⟨(R Z1125 u118 118),(R Z5147 u84 84),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6698,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7819,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩,(R Z4147 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z4745 u14 14) u76 76) u78 78),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1499 u125 125),(R Z5401 u90 90),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u62 Z2351 62),Z6978,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3503⟩,⟨⟨(R Z572 u28 28),(R (R (R Z4915 u14 14) u78 78) u84 84),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1744,Z5841,Z1744,Z1744⟩,⟨Z2576,Z7440,Z2576,Z2576⟩,Z3713⟩,⟨⟨Z940,(R (R Z5016 u14 14) u78 78),Z940,Z940⟩,⟨(R u104 Z1952 104),Z6451,(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u120 Z2860 120),(R Z7645 u28 28),(R u120 Z2860 120),(R u120 Z2860 120)⟩,(R (R (R Z3976 u14 14) u76 76) u78 78)⟩,⟨⟨(R u71 Z1161 71),(R Z5196 u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2164,Z6744,Z2164,Z2164⟩,(R Z3234 u64 64),Z4231⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4260 u90 90),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u71 Z1171 71),(R Z5207 u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2177,Z6779,Z2177,Z2177⟩,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z270,(R (R (R Z4752 u76 76) u84 84) u90 90),Z270,Z270⟩,⟨Z1553,(R Z5410 u90 90),Z1553,Z1553⟩,⟨(R u62 Z2365 62),(R Z6997 u28 28),(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3515⟩,⟨⟨(R Z621 u14 14),(R (R Z4923 u14 14) u78 78),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1753,Z5856,Z1753,Z1753⟩,⟨Z2585,(R Z7449 u28 28),Z2585,Z2585⟩,Z3737⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R (R Z5031 u14 14) u78 78),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R u104 Z1963 104),Z6478,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u120 (R u104 Z2912 104) 120),Z7667,(R u120 (R u104 Z2912 104) 120),(R u120 (R u104 Z2912 104) 120)⟩,(R (R (R Z4051 u14 14) u78 78) u84 84)⟩⟩,⟨⟨⟨Z35,Z4391,Z35,Z35⟩,⟨(R u120 Z1223 120),Z5267,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2242,Z6809,Z2242,Z2242⟩,Z3325⟩,⟨⟨(R u71 Z321 71),(R (R Z4791 u76 76) u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5601,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u107 Z2428 107),Z7078,(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3564⟩,⟨⟨(R Z779 u14 14),(R (R (R Z4944 u14 14) u78 78) u90 90),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R Z1790 u43 43),Z6026,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2651,(R Z7510 u116 116),Z2651,Z2651⟩,Z3778⟩,⟨⟨Z1044,(R Z5063 u84 84),Z1044,Z1044⟩,⟨(R u71 Z2018 71),(R Z6542 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2952 121),Z7719,(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R (R Z4079 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4551,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5334 u90 90),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u107 Z2271 107),(R Z6861 u116 116),(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3380⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z4849 u76 76),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u1 Z1663 1),Z5696,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2480 u40 40) u64 64),Z7124,(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,Z3614⟩,⟨⟨(R u65 Z847 65),(R (R Z4979 u14 14) u78 78),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1838,Z6291,Z1838,Z1838⟩,⟨Z2686,(R Z7578 u28 28),Z2686,Z2686⟩,Z3837⟩,⟨⟨(R Z1098 u30 30),(R Z5125 u84 84),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u104 Z2074 104),Z6614,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R (R Z3043 u27 27) u43 43),(R (R Z7768 u28 28) u116 116),(R (R Z3043 u27 27) u43 43),(R (R Z3043 u27 27) u43 43)⟩,(R (R Z4116 u14 14) u78 78)⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),Z4708,(R (R Z189 u67 67) u76 76),(R (R Z189 u67 67) u76 76)⟩,⟨(R Z1470 u30 30),(R Z5368 u90 90),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2321,Z6897,Z2321,Z2321⟩,Z3445⟩,⟨⟨(R Z466 u14 14),(R Z4897 u76 76),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1723,Z5772,Z1723,Z1723⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7297 u28 28),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3651⟩,⟨⟨Z897,(R (R Z5001 u14 14) u78 78),Z897,Z897⟩,⟨(R u117 Z1905 117),(R Z6394 u116 116),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2825,Z7615,Z2825,Z2825⟩,Z3876⟩,⟨⟨(R u7 Z1132 7),(R Z5156 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2141,Z6720,Z2141,Z2141⟩,⟨(R u126 Z3200 126),Z7829,(R u126 Z3200 126),(R u126 Z3200 126)⟩,(R Z4168 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4284 u90 90),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1182,Z5233,Z1182,Z1182⟩,⟨Z2186,Z6786,Z2186,Z2186⟩,(R u126 Z3294 126)⟩,⟨⟨(R Z294 u78 78),(R (R Z4762 u76 76) u84 84),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R Z1579 u27 27),Z5515,(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨(R u126 Z2386 126),Z7016,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3522⟩,⟨⟨(R u7 Z707 7),(R (R Z4927 u14 14) u78 78),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1757,Z5958,Z1757,Z1757⟩,⟨(R (R Z2608 u116 116) u118 118),Z7457,(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,Z3752⟩,⟨⟨Z976,(R (R Z5037 u14 14) u78 78),Z976,Z976⟩,⟨Z1977,(R Z6495 u28 28),Z1977,Z1977⟩,⟨(R u57 Z2938 57),(R Z7683 u116 116),(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R (R (R Z4057 u14 14) u78 78) u90 90)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4404,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1235,Z5276,Z1235,Z1235⟩,⟨Z2256,(R Z6819 u28 28),Z2256,Z2256⟩,Z3341⟩,⟨⟨(R u71 Z332 71),(R (R Z4797 u76 76) u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1637,Z5657,Z1637,Z1637⟩,⟨(R u107 Z2438 107),Z7087,(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3570⟩,⟨⟨(R (R (R Z806 u76 76) u78 78) u79 79),(R (R (R Z4950 u14 14) u78 78) u90 90),(R (R (R Z806 u76 76) u78 78) u79 79),(R (R (R Z806 u76 76) u78 78) u79 79)⟩,⟨(R u107 Z1808 107),Z6058,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R (R Z2661 u116 116) u123 123),(R Z7524 u28 28),(R (R Z2661 u116 116) u123 123),(R (R Z2661 u116 116) u123 123)⟩,Z3784⟩,⟨⟨(R u117 Z1053 117),(R Z5072 u84 84),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u104 Z2058 104),(R Z6555 u28 28),(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R u121 Z2963 121),(R (R Z7739 u28 28) u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R Z4084 u14 14) u78 78)⟩⟩,⟨⟨⟨Z87,Z4587,Z87,Z87⟩,⟨(R u91 (R u75 Z1373 75) 91),(R Z5345 u90 90),(R u91 (R u75 Z1373 75) 91),(R u91 (R u75 Z1373 75) 91)⟩,⟨Z2279,(R Z6879 u116 116),Z2279,Z2279⟩,Z3386⟩,⟨⟨(R u71 Z368 71),(R Z4863 u76 76),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u65 Z1692 65),Z5726,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u104 Z2488 104),(R (R Z7135 u28 28) u116 116),(R u104 Z2488 104),(R u104 Z2488 104)⟩,Z3619⟩,⟨⟨(R u65 Z854 65),(R (R Z4984 u14 14) u78 78),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u104 Z1849 104),Z6314,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u117 Z2757 117),Z7587,(R u117 Z2757 117),(R u117 Z2757 117)⟩,Z3858⟩,⟨⟨Z1107,(R Z5132 u84 84),Z1107,Z1107⟩,⟨Z2083,Z6638,Z2083,Z2083⟩,⟨(R (R Z3094 u28 28) u64 64),Z7783,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩,(R Z4123 u84 84)⟩⟩,⟨⟨⟨Z194,(R (R (R Z4737 u14 14) u76 76) u78 78),Z194,Z194⟩,⟨Z1481,(R Z5376 u90 90),Z1481,Z1481⟩,⟨Z2336,(R Z6936 u28 28),Z2336,Z2336⟩,Z3470⟩,⟨⟨(R (R (R Z490 u73 73) u76 76) u90 90),(R (R (R Z4907 u14 14) u78 78) u84 84),(R (R (R Z490 u73 73) u76 76) u90 90),(R (R (R Z490 u73 73) u76 76) u90 90)⟩,⟨Z1732,Z5781,Z1732,Z1732⟩,⟨(R u121 Z2547 121),(R (R Z7360 u28 28) u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3672⟩,⟨⟨(R Z913 u84 84),(R (R Z5006 u14 14) u78 78),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1924,(R Z6409 u28 28),Z1924,Z1924⟩,⟨(R u120 (R u117 Z2853 117) 120),(R Z7628 u116 116),(R u120 (R u117 Z2853 117) 120),(R u120 (R u117 Z2853 117) 120)⟩,Z3880⟩,⟨⟨(R u7 Z1141 7),(R Z5172 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2151,Z6734,Z2151,Z2151⟩,⟨(R u126 Z3206 126),Z7837,(R u126 Z3206 126),(R u126 Z3206 126)⟩,(R Z4188 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4296 u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1199,Z5251,Z1199,Z1199⟩,⟨(R u107 (R u75 Z2219 75) 107),Z6795,(R u107 (R u75 Z2219 75) 107),(R u107 (R u75 Z2219 75) 107)⟩,(R u126 (R u120 Z3304 120) 126)⟩,⟨⟨(R Z298 u78 78),(R Z4777 u76 76),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u91 Z1586 91),Z5531,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2401,(R Z7032 u116 116),Z2401,Z2401⟩,Z3530⟩,⟨⟨(R u7 Z720 7),(R (R Z4932 u14 14) u78 78),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1761,Z5986,Z1761,Z1761⟩,⟨Z2619,(R Z7472 u116 116),Z2619,Z2619⟩,Z3758⟩,⟨⟨Z983,(R (R Z5045 u14 14) u78 78),Z983,Z983⟩,⟨(R u7 Z1995 7),Z6506,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2942 57),(R Z7693 u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩,(R (R Z4067 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4448,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u57 Z1253 57),Z5296,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2260,Z6832,Z2260,Z2260⟩,Z3355⟩,⟨⟨(R u7 Z336 7),(R Z4828 u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1649,Z5667,Z1649,Z1649⟩,⟨Z2454,Z7094,Z2454,Z2454⟩,Z3595⟩,⟨⟨(R u1 Z814 1),(R (R Z4968 u14 14) u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1821,Z6111,Z1821,Z1821⟩,⟨Z2669,Z7546,Z2669,Z2669⟩,Z3811⟩,⟨⟨(R u117 Z1067 117),(R (R Z5082 u84 84) u90 90),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u120 (R u104 Z2064 104) 120),Z6570,(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7747 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R (R Z4093 u14 14) u78 78)⟩⟩,⟨⟨⟨Z141,Z4648,Z141,Z141⟩,⟨(R u91 (R u75 Z1384 75) 91),(R Z5356 u90 90),(R u91 (R u75 Z1384 75) 91),(R u91 (R u75 Z1384 75) 91)⟩,⟨(R Z2294 u76 76),Z6888,(R Z2294 u76 76),(R Z2294 u76 76)⟩,Z3413⟩,⟨⟨(R u1 Z395 1),(R Z4881 u76 76),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u65 Z1701 65),Z5737,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u104 Z2497 104),(R Z7150 u116 116),(R u104 Z2497 104),(R u104 Z2497 104)⟩,Z3635⟩,⟨⟨Z869,(R (R Z4990 u14 14) u78 78),Z869,Z869⟩,⟨(R u104 Z1862 104),Z6338,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),(R Z7591 u28 28),(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩,Z3862⟩,⟨⟨Z1116,(R Z5141 u84 84),Z1116,Z1116⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6658,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R Z3120 u123 123),Z7802,(R Z3120 u123 123),(R Z3120 u123 123)⟩,(R Z4135 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4741 u14 14) u76 76) u78 78),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1495 u125 125),(R Z5390 u90 90),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R Z2346 u125 125),(R Z6961 u28 28),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3489⟩,⟨⟨Z561,(R (R (R Z4911 u14 14) u78 78) u84 84),Z561,Z561⟩,⟨Z1740,Z5827,Z1740,Z1740⟩,⟨Z2560,(R Z7401 u28 28),Z2560,Z2560⟩,Z3708⟩,⟨⟨Z917,(R (R Z5013 u14 14) u78 78),Z917,Z917⟩,⟨(R Z1948 u40 40),(R Z6442 u116 116),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u120 Z2857 120),(R Z7633 u28 28),(R u120 Z2857 120),(R u120 Z2857 120)⟩,Z3886⟩,⟨⟨(R u7 Z1148 7),(R Z5182 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2160,(R Z6738 u28 28),Z2160,Z2160⟩,Z3231,Z4215⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4372,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1210,Z5258,Z1210,Z1210⟩,⟨(R u107 (R u75 Z2228 75) 107),(R Z6804 u116 116),(R u107 (R u75 Z2228 75) 107),(R u107 (R u75 Z2228 75) 107)⟩,Z3318⟩,⟨⟨(R u7 Z315 7),(R (R Z4785 u76 76) u90 90),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u91 Z1597 91),Z5565,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2415,Z7064,Z2415,Z2415⟩,Z3546⟩,⟨⟨Z768,(R (R (R Z4939 u14 14) u78 78) u90 90),Z768,Z768⟩,⟨Z1768,Z6002,Z1768,Z1768⟩,⟨Z2634,Z7490,Z2634,Z2634⟩,Z3763⟩,⟨⟨(R Z994 u28 28),(R (R Z5056 u14 14) u78 78),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨(R u104 (R u71 Z2010 71) 104),(R Z6526 u116 116),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u57 Z2946 57),Z7712,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R Z4073 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4469,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1296,Z5306,Z1296,Z1296⟩,⟨(R Z2266 u43 43),(R Z6842 u28 28),(R Z2266 u43 43),(R Z2266 u43 43)⟩,Z3373⟩,⟨⟨(R u7 Z342 7),(R Z4843 u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1655,Z5687,Z1655,Z1655⟩,⟨Z2467,Z7098,Z2467,Z2467⟩,Z3609⟩,⟨⟨Z833,(R (R Z4973 u14 14) u78 78),Z833,Z833⟩,⟨Z1828,(R Z6130 u28 28),Z1828,Z1828⟩,⟨Z2676,(R Z7562 u116 116),Z2676,Z2676⟩,Z3825⟩,⟨⟨Z1079,(R Z5104 u84 84),Z1079,Z1079⟩,⟨(R u120 (R u104 Z2070 104) 120),Z6590,(R u120 (R u104 Z2070 104) 120),(R u120 (R u104 Z2070 104) 120)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7755 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R (R Z4100 u14 14) u78 78)⟩⟩,⟨⟨⟨Z164,Z4688,Z164,Z164⟩,⟨Z1447,(R Z5362 u90 90),Z1447,Z1447⟩,⟨Z2316,Z6892,Z2316,Z2316⟩,Z3437⟩,⟨⟨Z456,(R Z4887 u76 76),Z456,Z456⟩,⟨Z1712,Z5762,Z1712,Z1712⟩,⟨Z2507,Z7159,Z2507,Z2507⟩,Z3644⟩,⟨⟨Z879,(R (R Z4995 u14 14) u78 78),Z879,Z879⟩,⟨(R Z1897 u53 53),(R Z6362 u28 28),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u62 Z2789 62),(R Z7596 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3868⟩,⟨⟨(R Z1126 u118 118),(R Z5150 u84 84),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z6702 u116 116),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u62 Z3181 62),Z7820,(R u62 Z3181 62),(R u62 Z3181 62)⟩,(R Z4151 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z4746 u14 14) u76 76) u78 78),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u126 Z1530 126),(R Z5402 u90 90),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u62 Z2354 62),(R Z6980 u116 116),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3505⟩,⟨⟨Z599,(R (R (R Z4916 u14 14) u78 78) u84 84),Z599,Z599⟩,⟨Z1746,Z5842,Z1746,Z1746⟩,⟨Z2579,(R Z7444 u28 28),Z2579,Z2579⟩,Z3715⟩,⟨⟨(R Z942 u27 27),(R (R Z5019 u14 14) u78 78),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u104 Z1954 104),(R Z6455 u28 28),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u117 Z2862 117),(R Z7648 u28 28),(R u117 Z2862 117),(R u117 Z2862 117)⟩,(R Z3983 u76 76)⟩,⟨⟨(R u71 Z1163 71),(R Z5197 u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2166,(R Z6746 u116 116),Z2166,Z2166⟩,Z3257,Z4232⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25850 ok25850)
