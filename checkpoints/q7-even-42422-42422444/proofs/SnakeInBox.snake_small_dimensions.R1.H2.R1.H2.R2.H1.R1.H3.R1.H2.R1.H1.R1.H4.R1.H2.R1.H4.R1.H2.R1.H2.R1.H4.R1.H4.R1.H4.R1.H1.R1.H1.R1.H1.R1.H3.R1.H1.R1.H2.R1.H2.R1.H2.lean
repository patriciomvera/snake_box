import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s35925 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3490133) (lf 8191102048734865047574) (lf 90117)) (node (lf 11476967587) (lf 8486511165991677591580) (lf 11476967587) (lf 11476967587)) (node (lf 8486466157489704943750) (lf 1144050653250650164) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1603338648727339044) (lf 134700107366420) (lf 1603338648727339044) (lf 1603338648727339044))) (node (node (lf 106507) (lf 85765799510027) (lf 7305658340891777351716) (lf 106507)) (node (lf 96768634470540) (lf 112155286896680) (lf 96768634470540) (lf 96768634470540)) (node (lf 16175079569) (lf 1008918473160097850) (lf 16175079569) (lf 16175079569)) (node (lf 69826572574767) (lf 666607518621007880) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1812127763) (lf 1116992772206690358) (lf 111063023288394) (lf 1812127763)) (node (lf 105015777091751) (lf 954857684640153644) (lf 105015777091751) (lf 105015777091751)) (node (lf 8191327264458147414166) (lf 8486511185782886891584) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16712130791) (lf 8191237149027105013768) (lf 16712130791) (lf 16712130791))) (node (node (lf 981871590588432522) (lf 8412490002516081475612) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1581121) (lf 918839882200645684) (lf 1581121) (lf 1581121)) (node (lf 69825498701915) (lf 9371972926716181774420) (lf 69825498701915) (lf 69825498701915)) (node (lf 3326231) (lf 6051252713483388846100) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1204359) (lf 3490145) (lf 7969885235038023893014) (lf 1204359)) (node (lf 94569074278532) (lf 1026915279751708712) (lf 94569074278532) (lf 94569074278532)) (node (lf 99739700883462732043010058) (lf 1035927976699035702) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 108203214782563847118798886) (lf 1103500666968145956) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 112711552868493) (lf 117656804573224) (lf 891802893152731172) (lf 112711552868493)) (node (lf 12819243183) (lf 1026937269984591912) (lf 12819243183) (lf 12819243183)) (node (lf 14430134467) (lf 1026938369496236090) (lf 14430134467) (lf 14430134467)) (node (lf 16040911055) (lf 6125039683181291503624) (lf 16040911055) (lf 16040911055))) (node (node (lf 46732801187861) (lf 131948912001035) (lf 999907975907491910) (lf 46732801187861)) (node (lf 9076653869361651826838) (lf 1026915279751938092) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332287332425) (lf 1144030862041055304) (lf 53332287332425) (lf 53332287332425)) (node (lf 136905708437688) (lf 6051198665889813790732) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1302559) (lf 1144000075715215388) (lf 1302559) (lf 1302559)) (node (lf 5033730115) (lf 126450682888244) (lf 5033730115) (lf 5033730115)) (node (lf 140202833862863) (lf 9372062999808240975958) (lf 140202833862863) (lf 140202833862863)) (node (lf 3408169) (lf 7305649324896429572116) (lf 3408169) (lf 3408169)))) (node (node (node (lf 4630618117) (lf 3342703) (lf 891813891624452122) (lf 4630618117)) (node (lf 8486322024707295297670) (lf 136347495333928) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 182524098150412) (lf 9150566945342316298294) (lf 182524098150412) (lf 182524098150412)) (node (lf 66527500755045) (lf 1103492972534120516) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1302673) (lf 105557411659783) (lf 1071957877524906022) (lf 1302673)) (node (lf 91882494649641645491191824) (lf 1117015860944044072) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 117112149942421) (lf 1080989262411497530) (lf 117112149942421) (lf 117112149942421)) (node (lf 974931) (lf 7969732104954111623176) (lf 974931) (lf 974931))) (node (node (lf 963857191810515078) (lf 1117009264881107028) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 483381) (lf 9150593961442522431532) (lf 483381) (lf 483381)) (node (lf 1117015867454570708) (lf 1144037459110920264) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 140203706269886) (lf 7969669056758351577100) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 12819095707) (lf 1026906483658801180) (lf 12819095707) (lf 12819095707)) (node (lf 55531042054213) (lf 1026937269984591924) (lf 55531042054213) (lf 55531042054213)) (node (lf 193520556818520) (lf 8855473108646722584676) (lf 193520556818520) (lf 193520556818520)) (node (lf 3424567) (lf 999900282278887444) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1237127) (lf 3449251) (lf 972878685319921696) (lf 1237127)) (node (lf 10994466657705893576714) (lf 123151745237032) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1695947) (lf 1080969471201902650) (lf 1695947) (lf 1695947)) (node (lf 66528037642281) (lf 6124949611188743929864) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 3288473613) (lf 125351036878859) (lf 855780693203468336) (lf 3288473613)) (node (lf 3959857203) (lf 954857684640104492) (lf 3959857203) (lf 3959857203)) (node (lf 103367511432038939215151126) (lf 1144019866924679232) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1108019663920054450) (lf 7305703361494888349704) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1261056276323024904) (lf 864776894657396764) (lf 1261056276323024904) (lf 1261056276323024904)) (node (lf 96111964126363120197550110) (lf 1080963973643681844) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 999920078253801626) (lf 9371972922318135263308) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3326217) (lf 101164465848332) (lf 3326217) (lf 3326217))) (node (node (lf 106113677893777) (lf 1035913683047874588) (lf 106113677893777) (lf 106113677893777)) (node (lf 1026937276964839556) (lf 1117012562409111604) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1859683) (lf 1103490769484300296) (lf 1859683) (lf 1859683)) (node (lf 3260743) (lf 828750302432985110) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 155659) (lf 3490135) (lf 7969786155846221561878) (lf 155659)) (node (lf 12013854883) (lf 9150620974244193681436) (lf 12013854883) (lf 12013854883)) (node (lf 57730333745223) (lf 1008906378532044854) (lf 57730333745223) (lf 57730333745223)) (node (lf 125909316706469) (lf 1103489670912180246) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1155211) (lf 954848888546885643) (lf 7010528450110397169700) (lf 1155211)) (node (lf 3288719403) (lf 125351037042728) (lf 3288719403) (lf 3288719403)) (node (lf 1080987069697327248) (lf 1117004865827602490) (lf 1080987069697327248) (lf 1080987069697327248)) (node (lf 110621361578709332299202606) (lf 6493929528659879837704) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 12013707411) (lf 9060286522) (lf 130854232637544) (lf 12013707411)) (node (lf 135802102669479) (lf 1035922479140782124) (lf 135802102669479) (lf 135802102669479)) (node (lf 9076798001593970114710) (lf 8855473088855513284672) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17114783959) (lf 8191246156226359771144) (lf 17114783959) (lf 17114783959))) (node (node (lf 15944730714125) (lf 85765799706652) (lf 15944730714125) (lf 15944730714125)) (node (lf 1441187619047604256) (lf 1008911876090232884) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 52232909938767) (lf 8412697199984778100822) (lf 52232909938767) (lf 52232909938767)) (node (lf 3244315) (lf 7010483405318030360596) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1335435) (lf 3391845) (lf 972859989864153110) (lf 1335435)) (node (lf 1368103) (lf 100059182432296) (lf 1368103) (lf 1368103)) (node (lf 120410416455883) (lf 9371864823832450269238) (lf 120410416455883) (lf 120410416455883)) (node (lf 127008828350631) (lf 1103490772168654896) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 6346382602072256233604) (lf 125353654517800) (lf 828759099599880230) (lf 6346382602072256233604)) (node (lf 16040452267) (lf 1144030862041055272) (lf 16040452267) (lf 16040452267)) (node (lf 8043744303020015894674) (lf 1144031961552699450) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 140203773452495) (lf 7231844327605877866504) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 954848892909928580) (lf 963875882433953856) (lf 1071978764487688286) (lf 954848892909928580)) (node (lf 136352328261814) (lf 7822338316140471222316) (lf 136352328261814) (lf 136352328261814)) (node (lf 5973385289) (lf 1117010363385823304) (lf 5973385289) (lf 5973385289)) (node (lf 1999068) (lf 828743704692031500) (lf 1999068) (lf 1999068))) (node (node (lf 6375612447) (lf 7822239228152575868956) (lf 6375612447) (lf 6375612447)) (node (lf 14161584323) (lf 954875276826345524) (lf 14161584323) (lf 14161584323)) (node (lf 122610245099679) (lf 9371972930014716657754) (lf 122610245099679) (lf 122610245099679)) (node (lf 3195179) (lf 828753600833699860) (lf 3195179) (lf 3195179)))) (node (node (node (lf 13221568645) (lf 3457393) (lf 6493992592248802672672) (lf 13221568645)) (node (lf 26940786663433) (lf 918834384642424872) (lf 26940786663433) (lf 26940786663433)) (node (lf 14832738501) (lf 9150593966940080570422) (lf 14832738501) (lf 14832738501)) (node (lf 62129454243913) (lf 1103512763743715396) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1433739) (lf 9328721972) (lf 891803992664358950) (lf 1433739)) (node (lf 132504104607919) (lf 1144039658134208552) (lf 132504104607919) (lf 132504104607919)) (node (lf 121510330671253) (lf 1117019159478976570) (lf 121510330671253) (lf 121510330671253)) (node (lf 679987) (lf 828753600028393480) (lf 679987) (lf 679987))) (node (node (lf 2214780949) (lf 1144031961552699403) (lf 2214780949) (lf 2214780949)) (node (lf 532525) (lf 9150611975841031946284) (lf 532525) (lf 532525)) (node (lf 1794139) (lf 1080990361923141704) (lf 1794139) (lf 1794139)) (node (lf 3252619) (lf 7010456379322219577356) (lf 3252619) (lf 3252619))) (node (node (lf 14966841503) (lf 1144000075715264540) (lf 14966841503) (lf 14966841503)) (node (lf 117111747289283) (lf 1144030862041055284) (lf 117111747289283) (lf 117111747289283)) (node (lf 193520556769312) (lf 9372026978707803340900) (lf 193520556769312) (lf 193520556769312)) (node (lf 3244351) (lf 855765300040679444) (lf 3244351) (lf 3244351)))) (node (node (node (lf 2751537157) (lf 3187075) (lf 7305793446681575456800) (lf 2751537157)) (node (lf 783720904639398026) (lf 136347495383080) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 13893198023) (lf 116553870278714) (lf 13893198023) (lf 13893198023)) (node (lf 16040878251) (lf 5534689829625983565832) (lf 16040878251) (lf 16040878251))) (node (node (lf 9731940489) (lf 136347495333899) (lf 891817192172601406) (lf 9731940489)) (node (lf 100067571941522) (lf 1080958476085526572) (lf 100067571941522) (lf 100067571941522)) (node (lf 122610110881991) (lf 8412634137495366893632) (lf 122610110881991) (lf 122610110881991)) (node (lf 2023543) (lf 882806691161735176) (lf 2023543) (lf 2023543))) (node (node (lf 50031738724379) (lf 1026906483658653724) (lf 50031738724379) (lf 50031738724379)) (node (lf 106115691372703) (lf 4832313396) (lf 106115691372703) (lf 106115691372703)) (node (lf 14832853205) (lf 8412679184486756958292) (lf 14832853205) (lf 14832853205)) (node (lf 3326221) (lf 6493929535256949604372) (lf 3326221) (lf 3326221))) (node (node (lf 864779649745649808) (lf 8486421093999130017820) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 98530627489893313900199942) (lf 1080987063388209204) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15369789635) (lf 134699302060040) (lf 15369789635) (lf 15369789635)) (node (lf 3457353) (lf 8191075027137100775446) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 548883) (lf 3440987) (lf 972878684648833046) (lf 548883)) (node (lf 1351717) (lf 94561892663336) (lf 1351717) (lf 1351717)) (node (lf 48933166948361) (lf 1116992771199549494) (lf 48933166948361) (lf 48933166948361)) (node (lf 134155788124324) (lf 1103472079396962336) (lf 134155788124324) (lf 134155788124324))) (node (node (lf 1155085) (lf 9060122664) (lf 7969786163542802956324) (lf 1155085)) (node (lf 3154468903) (lf 139646433034280) (lf 3154468903) (lf 3154468903)) (node (lf 5839167571) (lf 1008922871206674490) (lf 5839167571) (lf 5839167571)) (node (lf 16175194319) (lf 7305586267904576503816) (lf 16175194319) (lf 16175194319))) (node (node (lf 14161207443) (lf 116557561364538) (lf 8191246189211708604484) (lf 14161207443)) (node (lf 100617327796375) (lf 8412580083304722071596) (lf 100617327796375) (lf 100617327796375)) (node (lf 66526426882133) (lf 1117004865827602504) (lf 66526426882133) (lf 66526426882133)) (node (lf 16577650871) (lf 909801898499457032) (lf 16577650871) (lf 16577650871))) (node (node (lf 88521223348365) (lf 954848888547082268) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115288670369) (lf 1116998268757737524) (lf 106115288670369) (lf 106115288670369)) (node (lf 105785658223678075989245982) (lf 8486511197877514797142) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3195173) (lf 8191075026037589147668) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1597603) (lf 3539301) (lf 6125039693076896153626) (lf 1597603)) (node (lf 88859811084653856798556166) (lf 112155286732840) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13893198019) (lf 9150539923744552026166) (lf 13893198019) (lf 13893198019)) (node (lf 135805189808295) (lf 134703329247300) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 7527046286980775231620) (lf 94561490010123) (lf 792724800862027814) (lf 7527046286980775231620)) (node (lf 1450033) (lf 1035945568885194792) (lf 1450033) (lf 1450033)) (node (lf 1531272257522516036) (lf 1117012562409111610) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 62129856913457) (lf 720650714149552136) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 116558702747780) (lf 117656804573256) (lf 116558702747780) (lf 116558702747780)) (node (lf 16644571321) (lf 9150539918246993887276) (lf 16644571321) (lf 16644571321)) (node (lf 8120967257) (lf 1035947767908483144) (lf 8120967257) (lf 8120967257)) (node (lf 1720444884563640382) (lf 7453151215494289850380) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 4228112407) (lf 9371765730346996776988) (lf 4228112407) (lf 4228112407)) (node (lf 15235342531) (lf 1026932871938015284) (lf 15235342531) (lf 15235342531)) (node (lf 140202699579551) (lf 9372063002007264231514) (lf 140202699579551) (lf 140202699579551)) (node (lf 3260721) (lf 6494019607249497178132) (lf 3260721) (lf 3260721)))) (node (node (node (lf 11074183301) (lf 3391859) (lf 6494001599448057430048) (lf 11074183301)) (node (lf 57727649128485) (lf 1035927976698888232) (lf 57727649128485) (lf 57727649128485)) (node (lf 990904631520952460) (lf 105557948629050) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 57731273269289) (lf 134704670769240) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 1695879) (lf 116553870114827) (lf 8781650069469870669862) (lf 1695879)) (node (lf 132504104607889) (lf 1117024657037197352) (lf 132504104607889) (lf 132504104607889)) (node (lf 9003002017000365523092) (lf 918839882200711232) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2007251) (lf 7969741112153366380552) (lf 2007251) (lf 2007251))) (node (node (lf 5972959255) (lf 1117015860944044043) (lf 5972959255) (lf 5972959255)) (node (lf 368669) (lf 864791188308672564) (lf 368669) (lf 368669)) (node (lf 1558297154224209946) (lf 1144046255204073544) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3482023) (lf 828750301761896460) (lf 3482023) (lf 3482023))) (node (node (lf 6509830173) (lf 8486367050803601473564) (lf 6509830173) (lf 6509830173)) (node (lf 117111747289221) (lf 1035945568885194804) (lf 117111747289221) (lf 117111747289221)) (node (lf 15101321433) (lf 1103463281693196296) (lf 15101321433) (lf 15101321433)) (node (lf 3506497) (lf 7969885233938512265236) (lf 3506497) (lf 3506497)))) (node (node (node (lf 79791760605864921497911300) (lf 3383707) (lf 891800694129475616) (lf 79791760605864921497911300)) (node (lf 24741897609229) (lf 963875879145439272) (lf 24741897609229) (lf 24741897609229)) (node (lf 16040714439) (lf 125351037042746) (lf 16040714439) (lf 16040714439)) (node (lf 15973761194) (lf 6124985639985762959368) (lf 15973761194) (lf 15973761194))) (node (node (lf 10805715081) (lf 139647305891892) (lf 999906881764573252) (lf 10805715081)) (node (lf 1499191) (lf 7896026213243641315372) (lf 1499191) (lf 1499191)) (node (lf 135804250415255) (lf 9150539929242110165056) (lf 135804250415255) (lf 135804250415255)) (node (lf 8121147447) (lf 999900281473581064) (lf 8121147447) (lf 8121147447))) (node (node (lf 85232590957989897477251082) (lf 1144000075715117084) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 140200551833775) (lf 119852807700532) (lf 140200551833775) (lf 140200551833775)) (node (lf 15101305037) (lf 8265123246295321624660) (lf 15101305037) (lf 15101305037)) (node (lf 3260687) (lf 7305586274501646270484) (lf 3260687) (lf 3260687))) (node (node (lf 1008911880453079184) (lf 8486457122796149047324) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 98531217821735768159698950) (lf 1080989262411497524) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15504007331) (lf 1103490769752735756) (lf 15504007331) (lf 15504007331)) (node (lf 3342667) (lf 6493992586751244533782) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 1138821) (lf 3375457) (lf 855766399552307222) (lf 1138821)) (node (lf 55528894341157) (lf 954857684640038952) (lf 55528894341157) (lf 55528894341157)) (node (lf 99135754527523827993837576) (lf 8486367065097252634678) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 57731273252903) (lf 134700912672800) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 81000834017446539126980612) (lf 100059182333963) (lf 972878685588357156) (lf 81000834017446539126980612)) (node (lf 7449468967) (lf 1117004865827602472) (lf 7449468967) (lf 7449468967)) (node (lf 14698586323) (lf 1117009263874179130) (lf 14698586323) (lf 14698586323)) (node (lf 132507192058031) (lf 5903651732698609958920) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1220629) (lf 123154631229498) (lf 972885278631592004) (lf 1220629)) (node (lf 7010591510958326464662) (lf 954857684640268332) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510288983) (lf 1026937269984591944) (lf 6510288983) (lf 6510288983)) (node (lf 206716307161176) (lf 1071931485487693832) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 990879889489084564) (lf 1026906483658752028) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 106115624206496) (lf 117653516124212) (lf 106115624206496) (lf 106115624206496)) (node (lf 123710025195679) (lf 9371972927815693402198) (lf 123710025195679) (lf 123710025195679)) (node (lf 3227943) (lf 6272631656766815633428) (lf 3227943) (lf 3227943)))) (node (node (node (lf 2483101701) (lf 3162479) (lf 6272631660065350516762) (lf 2483101701)) (node (lf 819750800901554310) (lf 123151745187880) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1679437) (lf 9371909859828724056118) (lf 1679437) (lf 1679437)) (node (lf 1108012517094375590) (lf 1103489673596534846) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 647215) (lf 100059182432267) (lf 909828290939273254) (lf 647215)) (node (lf 62126769446953) (lf 1035947767908483112) (lf 62126769446953) (lf 62126769446953)) (node (lf 121510599237843) (lf 1080987063388209210) (lf 121510599237843) (lf 121510599237843)) (node (lf 202317723664432) (lf 828752500516749320) (lf 202317723664432) (lf 202317723664432))) (node (node (lf 100615985488019) (lf 139646433034251) (lf 100615985488019) (lf 100615985488019)) (node (lf 34638576115739) (lf 8412697176895033917484) (lf 34638576115739) (lf 34638576115739)) (node (lf 136904298930391) (lf 1026943867054456904) (lf 136904298930391) (lf 136904298930391)) (node (lf 140203773386943) (lf 8781316788803793485836) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 10805829783) (lf 954848888547131420) (lf 10805829783) (lf 10805829783)) (node (lf 1613893) (lf 1144026463994478644) (lf 1613893) (lf 1613893)) (node (lf 9371954918371161129118) (lf 8855473106447699329120) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3506485) (lf 855785094202769428) (lf 3506485) (lf 3506485)))) (node (node (node (lf 188423) (lf 3252619) (lf 792721502327144480) (lf 188423)) (node (lf 10920940888539839889416) (lf 112155286781992) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 7449731147) (lf 981890277923356730) (lf 7449731147) (lf 7449731147)) (node (lf 66527500738633) (lf 5460866824533992112136) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 7600842271574581133446) (lf 117657073008692) (lf 891813893100847152) (lf 7600842271574581133446)) (node (lf 1080969475564880016) (lf 94561892728876) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 48934106488855) (lf 1026926274868215872) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023603) (lf 6494019600652427411464) (lf 2023603) (lf 2023603))) (node (node (lf 5972860937) (lf 774704900767809564) (lf 5972860937) (lf 5972860937)) (node (lf 69823350956087) (lf 981884780365135924) (lf 69823350956087) (lf 69823350956087)) (node (lf 122610245066907) (lf 9371900864724097204300) (lf 122610245066907) (lf 122610245066907)) (node (lf 3178761) (lf 6494001588452941152268) (lf 3178761) (lf 3178761))) (node (node (lf 87046201075363972919820304) (lf 954848888547246108) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 954875284410613892) (lf 1008926169741606964) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 123709890961569) (lf 1103478674856214536) (lf 123709890961569) (lf 123709890961569)) (node (lf 3342661) (lf 972858890352525332) (lf 3342661) (lf 3342661)))) (node (node (node (lf 9195012228) (lf 3506559) (lf 6272640672762163413028) (lf 9195012228)) (node (lf 95119232770189) (lf 1035933474257109032) (lf 95119232770189) (lf 95119232770189)) (node (lf 16175079631) (lf 139646433034298) (lf 16175079631) (lf 16175079631)) (node (lf 1957999) (lf 7231790284410349322248) (lf 1957999) (lf 1957999))) (node (node (lf 1319057) (lf 864791193073483830) (lf 999907981276201030) (lf 1319057)) (node (lf 11437512780695877238806) (lf 9371765739143089799212) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 122609976533143) (lf 8412697187890150195264) (lf 122609976533143) (lf 122609976533143)) (node (lf 7986798679) (lf 8191210127429340741640) (lf 7986798679) (lf 7986798679))) (node (node (lf 711654513434574986) (lf 774704902646890524) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 1144019871287656606) (lf 131948912001076) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 14832738461) (lf 8486511196778003169364) (lf 14832738461) (lf 14832738461)) (node (lf 3211543) (lf 6125012668180596998164) (lf 3211543) (lf 3211543))) (node (node (lf 2885984291) (lf 8043744272225569259548) (lf 2885984291) (lf 2885984291)) (node (lf 963883583311200390) (lf 1117019159478976564) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 57731139264581) (lf 134702523645972) (lf 57731139264581) (lf 57731139264581)) (node (lf 3375445) (lf 738672809240461334) (lf 3375445) (lf 3375445)))))) (node (node (node (node (node (lf 155653) (lf 3539285) (lf 747680008495218710) (lf 155653)) (node (lf 12013838499) (lf 9150593952646429409308) (lf 12013838499) (lf 12013838499)) (node (lf 48933166964805) (lf 864791188308705334) (lf 48933166964805) (lf 48933166964805)) (node (lf 13134550210374361710628) (lf 1103469879702585366) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 221195) (lf 85771235573788) (lf 7969741127546529169444) (lf 221195)) (node (lf 95119165653132) (lf 116553870278696) (lf 95119165653132) (lf 95119165653132)) (node (lf 131956429406412) (lf 1026932871938015290) (lf 131956429406412) (lf 131956429406412)) (node (lf 69826438291535) (lf 5903633718300100444168) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 3422773267) (lf 1144014369970962486) (lf 999917876880851032) (lf 3422773267)) (node (lf 105015777091735) (lf 981879282807029804) (lf 105015777091735) (lf 105015777091735)) (node (lf 9076798002144061571222) (lf 9150593972437638709312) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16712130775) (lf 882780300735184904) (lf 16712130775) (lf 16712130775))) (node (node (lf 1286173) (lf 8486276978811053899804) (lf 1286173) (lf 1286173)) (node (lf 4362592289) (lf 954868679756480564) (lf 4362592289) (lf 4362592289)) (node (lf 69825498701911) (lf 8855473099850629562452) (lf 69825498701911) (lf 69825498701911)) (node (lf 3408153) (lf 6125039689778361270292) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1335431) (lf 3514795) (lf 8191246163922941165590) (lf 1335431)) (node (lf 125355869642914) (lf 1035922479140667432) (lf 125355869642914) (lf 125355869642914)) (node (lf 12175202411205714526218) (lf 1116992771199664182) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 108203214755541699262988326) (lf 134701181108260) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 95118293049477) (lf 119856096297000) (lf 8191327236412815376420) (lf 95118293049477)) (node (lf 16040468655) (lf 1035944469373550632) (lf 16040468655) (lf 16040468655)) (node (lf 14430134419) (lf 1035945568885194810) (lf 14430134419) (lf 14430134419)) (node (lf 16040911023) (lf 6493974564656153624584) (lf 16040911023) (lf 16040911023))) (node (node (lf 117108525670547) (lf 136347495383051) (lf 8781650087062056714310) (lf 117108525670547)) (node (lf 9076653868811560468630) (lf 1080958476085690412) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526963769429) (lf 981902372551442504) (lf 66526963769429) (lf 66526963769429)) (node (lf 1121531563521802424) (lf 6124985642184786214924) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 2214846491) (lf 819740897981153308) (lf 2214846491) (lf 2214846491)) (node (lf 5033746499) (lf 131948912115764) (lf 5033746499) (lf 5033746499)) (node (lf 140202833862815) (lf 8412724223781565628506) (lf 140202833862815) (lf 140202833862815)) (node (lf 3424553) (lf 7969732111551181389844) (lf 3424553) (lf 3424553)))) (node (node (node (lf 9463472261) (lf 3375473) (lf 101165405372442) (lf 9463472261)) (node (lf 26940786663461) (lf 139646432870440) (lf 26940786663461) (lf 26940786663461)) (node (lf 13758980293) (lf 8412724203990356328502) (lf 13758980293) (lf 13758980293)) (node (lf 57731273498697) (lf 1103500669115629636) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1433745) (lf 105557411659787) (lf 7305766428382346068006) (lf 1433745)) (node (lf 91882494649641645491159056) (lf 1035953265466703912) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 121510599237829) (lf 1117018059967332410) (lf 121510599237829) (lf 121510599237829)) (node (lf 974899) (lf 8191093033839028895752) (lf 974899) (lf 974899))) (node (node (lf 963870385950048390) (lf 1008923973335646294) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 483373) (lf 9371954890327439704108) (lf 483373) (lf 483373)) (node (lf 136354006221012) (lf 1035953265466703944) (lf 136354006221012) (lf 136354006221012)) (node (lf 1148553160883421374) (lf 6051225687487578062860) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 14966579355) (lf 1035913683047759900) (lf 14966579355) (lf 14966579355)) (node (lf 55531042086981) (lf 1035944469373550644) (lf 55531042086981) (lf 55531042086981)) (node (lf 1585320401457315872) (lf 9150621013826612281444) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3522871) (lf 101165002719252) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1368199) (lf 3473785) (lf 999900283084193824) (lf 1368199)) (node (lf 10994520702000933650442) (lf 125351036928040) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1695943) (lf 1116998268757737530) (lf 1695943) (lf 1695943)) (node (lf 62129453998121) (lf 6272523563778688778248) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 2214731785) (lf 125353654517812) (lf 891809490222497840) (lf 2214731785)) (node (lf 3959873587) (lf 981879282806980652) (lf 3959873587) (lf 3959873587)) (node (lf 122610110882003) (lf 7822338327135587500096) (lf 122610110882003) (lf 122610110882003)) (node (lf 2040053) (lf 7969786148149640167432) (lf 2040053) (lf 2040053))) (node (node (lf 1261056276323008520) (lf 85766739132444) (lf 1261056276323008520) (lf 1261056276323008520)) (node (lf 96114251527134608588390430) (lf 1116992771199516724) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 990912328639266970) (lf 8855473095452583051340) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3178765) (lf 5903633724897170210836) (lf 3178765) (lf 3178765))) (node (node (lf 123705863938193) (lf 1080949679992668188) (lf 123705863938193) (lf 123705863938193)) (node (lf 1630279) (lf 1144034160575987764) (lf 1630279) (lf 1630279)) (node (lf 6913040483) (lf 1103492968507588616) (lf 6913040483) (lf 6913040483)) (node (lf 3293511) (lf 7231844335302459260950) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 286731) (lf 3539287) (lf 792716004769005590) (lf 286731)) (node (lf 15235080355) (lf 9150666010240467468316) (lf 15235080355) (lf 15235080355)) (node (lf 48933166964745) (lf 1026920777309962294) (lf 48933166964745) (lf 48933166964745)) (node (lf 134155788370116) (lf 1103500666028621846) (lf 134155788370116) (lf 134155788370116))) (node (node (lf 1269899) (lf 981870486713761803) (lf 828759099465662500) (lf 1269899)) (node (lf 3288719399) (lf 126450682888232) (lf 3288719399) (lf 3288719399)) (node (lf 131956429406352) (lf 1144026463994478650) (lf 131956429406352) (lf 131956429406352)) (node (lf 13503584176538181550126) (lf 828744803935240200) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 14161191059) (lf 9328721978) (lf 882809987549134910) (lf 14161191059)) (node (lf 135802102669463) (lf 1080958476085575724) (lf 135802102669463) (lf 135802102669463)) (node (lf 1777753) (lf 9371981922920320254016) (lf 1777753) (lf 1777753)) (node (lf 17114783927) (lf 891787499989942280) (lf 17114783927) (lf 17114783927))) (node (node (lf 18143888187405) (lf 864776894657495068) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115691389105) (lf 1026926274868150324) (lf 106115691389105) (lf 106115691389105)) (node (lf 69825364451415) (lf 8486484176279750525014) (lf 69825364451415) (lf 69825364451415)) (node (lf 3277083) (lf 7231844334202947633172) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1597579) (lf 3424613) (lf 8781623039076013375510) (lf 1597579)) (node (lf 56627600613411) (lf 3892740136) (lf 56627600613411) (lf 56627600613411)) (node (lf 13893214411) (lf 7896161326730020814902) (lf 13893214411) (lf 13893214411)) (node (lf 135805726941383) (lf 1103500667773452336) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 7526974222789667537028) (lf 126452897726504) (lf 7010555472807673069606) (lf 7526974222789667537028)) (node (lf 12819226791) (lf 981902372551442472) (lf 12819226791) (lf 12819226791)) (node (lf 1744981) (lf 1008926169741606970) (lf 1744981) (lf 1744981)) (node (lf 140203773452463) (lf 7305631303900850290696) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 116558702747794) (lf 1008911878707740736) (lf 116558702747794) (lf 116558702747794)) (node (lf 136352328261814) (lf 9371864818334892130348) (lf 136352328261814) (lf 136352328261814)) (node (lf 8120901717) (lf 1144031961552699464) (lf 8120901717) (lf 8120901717)) (node (lf 2089087) (lf 7010429357724455305228) (lf 2089087) (lf 2089087))) (node (node (lf 2080595991) (lf 7896026204447548293148) (lf 2080595991) (lf 2080595991)) (node (lf 15235326147) (lf 963882476215304244) (lf 15235326147) (lf 15235326147)) (node (lf 140202699612367) (lf 8855473103149164445786) (lf 140202699612367) (lf 140202699612367)) (node (lf 3309867) (lf 7969741118750436147220) (lf 3309867) (lf 3309867)))) (node (node (node (lf 10000375941) (lf 3482023) (lf 7231862355198526914592) (lf 10000375941)) (node (lf 57727649128487) (lf 981884780365135912) (lf 57727649128487) (lf 57727649128487)) (node (lf 13758931085) (lf 8486529194683838267446) (lf 13758931085) (lf 13758931085)) (node (lf 62129454243881) (lf 1103500669249847366) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 1695883) (lf 112155286732811) (lf 8191327237512327004198) (lf 1695883)) (node (lf 106114751766673) (lf 1080990361923141672) (lf 106114751766673) (lf 106114751766673)) (node (lf 9003002018649834406084) (lf 1144040757645852730) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1666396739890462770) (lf 7010510420318724866056) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1543675913) (lf 1026943869403299936) (lf 1543675913) (lf 1543675913)) (node (lf 532509) (lf 9371972904725949218860) (lf 532509) (lf 532509)) (node (lf 52232909840411) (lf 1117019159478976584) (lf 52232909840411) (lf 52232909840411)) (node (lf 3318163) (lf 7969687071156861091852) (lf 3318163) (lf 3318163))) (node (node (lf 8191210140627843104918) (lf 864776895194464284) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 125907840311491) (lf 981902372551442484) (lf 125907840311491) (lf 125907840311491)) (node (lf 123710025212121) (lf 9150666050922397696102) (lf 123710025212121) (lf 123710025212121)) (node (lf 3277119) (lf 7305793440084505690132) (lf 3277119) (lf 3277119)))) (node (node (node (lf 2751602697) (lf 3219847) (lf 8191237162221244547104) (lf 2751602697)) (node (lf 1417261) (lf 139646432919592) (lf 1417261) (lf 1417261)) (node (lf 14966972619) (lf 117653516124218) (lf 14966972619) (lf 14966972619)) (node (lf 16040681643) (lf 5682263782215928414216) (lf 16040681643) (lf 16040681643))) (node (node (lf 10805715085) (lf 136348770959412) (lf 104465953521726) (lf 10805715085)) (node (lf 3557187605) (lf 1116987273641361452) (lf 3557187605) (lf 3557187605)) (node (lf 122610110881943) (lf 8265096213702441074752) (lf 122610110881943) (lf 122610110881943)) (node (lf 8523817079) (lf 891813890416492552) (lf 8523817079) (lf 8523817079))) (node (node (lf 50031738740763) (lf 1035913683047612444) (lf 50031738740763) (lf 50031738740763)) (node (lf 140200686117047) (lf 112155286782004) (lf 140200686117047) (lf 140200686117047)) (node (lf 14832853197) (lf 8486466160781729382484) (lf 14832853197) (lf 14832853197)) (node (lf 3162383) (lf 828744804740546580) (lf 3162383) (lf 3162383))) (node (node (lf 1008894837821505680) (lf 7896161312436369653788) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 98531217785703672605851654) (lf 1117015860944044084) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15369789603) (lf 1103463281961631756) (lf 15369789603) (lf 15369789603)) (node (lf 3490121) (lf 720658410730946582) (lf 3490121) (lf 3490121))))) (node (node (node (node (lf 548899) (lf 3277151) (lf 999900282413105174) (lf 548899)) (node (lf 29140078370853) (lf 864785690750451752) (lf 29140078370853) (lf 29140078370853)) (node (lf 57729259970569) (lf 1144014369366425654) (lf 57729259970569) (lf 57729259970569)) (node (lf 1892455) (lf 134702523744288) (lf 1892455) (lf 1892455))) (node (node (lf 42334217805837) (lf 3489988619) (lf 792723701350400036) (lf 42334217805837)) (node (lf 4228243499) (lf 954875276826345512) (lf 4228243499) (lf 4228243499)) (node (lf 6107603027) (lf 1026937269984591930) (lf 6107603027) (lf 6107603027)) (node (lf 16175194287) (lf 7969669054559328321544) (lf 16175194287) (lf 16175194287))) (node (node (lf 12013756563) (lf 117653516009483) (lf 891820485338775620) (lf 12013756563)) (node (lf 105015642742935) (lf 8855301941074556616748) (lf 105015642742935) (lf 105015642742935)) (node (lf 5973401685) (lf 963886874261880904) (lf 5973401685) (lf 5973401685)) (node (lf 2039929) (lf 8191327221019652587528) (lf 2039929) (lf 2039929))) (node (node (lf 121506840682645) (lf 963856087936040988) (lf 121506840682645) (lf 121506840682645)) (node (lf 869299194036617376) (lf 1144019866924613684) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 123710025195735) (lf 9150593984532266614870) (lf 123710025195735) (lf 123710025195735)) (node (lf 3227941) (lf 720657311219318804) (lf 3227941) (lf 3227941)))) (node (node (node (lf 7158066364012550996100) (lf 3359079) (lf 828750302701420570) (lf 7158066364012550996100)) (node (lf 88859811120685952419553286) (lf 116553870114856) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14698537163) (lf 8265105215404137693238) (lf 14698537163) (lf 14698537163)) (node (lf 1108016365720846534) (lf 134703463465030) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 253969) (lf 94567328546860) (lf 855785095410728998) (lf 253969)) (node (lf 35737416605737) (lf 1117010363385823272) (lf 35737416605737) (lf 35737416605737)) (node (lf 1531272257522515988) (lf 1144034160575987770) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 202317723713640) (lf 6125057697579801018376) (lf 202317723713640) (lf 202317723713640))) (node (node (lf 1237015) (lf 119856096297032) (lf 1237015) (lf 1237015)) (node (lf 4228341787) (lf 9371900847131911159852) (lf 4228341787) (lf 4228341787)) (node (lf 8120901705) (lf 1080983764853276744) (lf 8120901705) (lf 8120901705)) (node (lf 1720444884563509310) (lf 7969660049559096819724) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 6375596055) (lf 864776894657544220) (lf 6375596055) (lf 6375596055)) (node (lf 14161633475) (lf 1035940071326974004) (lf 14161633475) (lf 14161633475)) (node (lf 9371954918371161194702) (lf 8486529217773582450784) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 3309873) (lf 7231916391796985692180) (lf 3309873) (lf 3309873)))) (node (node (node (lf 13221666949) (lf 3424627) (lf 828753601639006240) (lf 13221666949)) (node (lf 57727112224777) (lf 1144014369366392872) (lf 57727112224777) (lf 57727112224777)) (node (lf 1695823) (lf 918839882200645690) (lf 1695823) (lf 1695823)) (node (lf 66528037642341) (lf 1103512765085892696) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1433759) (lf 116557561364532) (lf 882798992432857130) (lf 1433759)) (node (lf 864788446912544912) (lf 1144046255204073512) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 9003002018649834291348) (lf 954868679756546112) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2007219) (lf 8191102041038283653128) (lf 2007219) (lf 2007219))) (node (node (lf 5972877321) (lf 1144037459715145824) (lf 5972877321) (lf 5972877321)) (node (lf 1564735) (lf 100060390408244) (lf 1564735) (lf 1564735)) (node (lf 1558295504352788506) (lf 1144050653250650184) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3514795) (lf 7010483400919983849484) (lf 3514795) (lf 3514795))) (node (node (lf 53328528777233) (lf 8855301932278463594524) (lf 53328528777233) (lf 53328528777233)) (node (lf 125907840311429) (lf 1080981565829988404) (lf 125907840311429) (lf 125907840311429)) (node (lf 123710025179297) (lf 1103464381204840456) (lf 123710025179297) (lf 123710025179297)) (node (lf 3522881) (lf 8191246162823429537812) (lf 3522881) (lf 3522881)))) (node (node (node (lf 79174032212100) (lf 3408255) (lf 8191327234213792120864) (lf 79174032212100)) (node (lf 26941055082509) (lf 981890277923356712) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040845519) (lf 126450682888250) (lf 16040845519) (lf 16040845519)) (node (lf 15973564586) (lf 6493920521460625080328) (lf 15973564586) (lf 15973564586))) (node (node (lf 11879456905) (lf 100064618299446) (lf 107764488405060) (lf 11879456905)) (node (lf 34638307581975) (lf 8264961094718503436332) (lf 34638307581975) (lf 34638307581975)) (node (lf 122609976631495) (lf 9371900858127027437632) (lf 122609976631495) (lf 122609976631495)) (node (lf 8523800679) (lf 101164197412872) (lf 8523800679) (lf 8523800679))) (node (node (lf 85232590957989897410068490) (lf 774704901304713244) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 140200551833759) (lf 123151745237044) (lf 140200551833759) (lf 140200551833759)) (node (lf 15101304989) (lf 8412697198885266473044) (lf 15101304989) (lf 15101304989)) (node (lf 3293455) (lf 7969669061156398088212) (lf 3293455) (lf 3293455))) (node (node (lf 1008911880453062800) (lf 8855392004271011168284) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 118211393151171) (lf 1117018059967332404) (lf 118211393151171) (lf 118211393151171)) (node (lf 1859779) (lf 1103500665357533196) (lf 1859779) (lf 1859779)) (node (lf 3391821) (lf 828752501456273430) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1204357) (lf 3408225) (lf 7305793441184017317910) (lf 1204357)) (node (lf 88255274378863047984037892) (lf 963864884028997672) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12101532535098123534344) (lf 954863182198407222) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 61029808136231) (lf 134702523777060) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 81000834017453136398098442) (lf 3892641799) (lf 101166076461092) (lf 81000834017453136398098442)) (node (lf 7449600047) (lf 963886874261880872) (lf 7449600047) (lf 7449600047)) (node (lf 14295916739) (lf 1144030862041055290) (lf 14295916739) (lf 14295916739)) (node (lf 140203907735759) (lf 828747002958528520) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 3557007381) (lf 125351036928011) (lf 999906876395864132) (lf 3557007381)) (node (lf 9076653869361651925158) (lf 963864884029227052) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 66526426882121) (lf 1035944469373550664) (lf 66526426882121) (lf 66526426882121)) (node (lf 206716307046488) (lf 5534689831825006821388) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 990879889489084556) (lf 1035913683047710748) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 106115221553312) (lf 119852807815220) (lf 106115221553312) (lf 106115221553312)) (node (lf 123710025162959) (lf 8855473100950141190230) (lf 123710025162959) (lf 123710025162959)) (node (lf 3260711) (lf 6493992585651732906004) (lf 3260711) (lf 3260711)))) (node (node (node (lf 4630585349) (lf 3260783) (lf 6493992588950267789338) (lf 4630585349)) (node (lf 1035923583015338118) (lf 125351036878888) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 42336231399437) (lf 8265123229802647207990) (lf 42336231399437) (lf 42336231399437)) (node (lf 1108016365720617126) (lf 1103500668712976446) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 81605370723245044590002182) (lf 100064886702132) (lf 972878685722574886) (lf 81605370723245044590002182)) (node (lf 62125695639569) (lf 1117012562409111592) (lf 62125695639569) (lf 62125695639569)) (node (lf 119311307530437) (lf 1117015860944044090) (lf 119311307530437) (lf 119311307530437)) (node (lf 16175194289) (lf 7010501413119470108680) (lf 16175194289) (lf 16175194289))) (node (node (lf 118209782145171) (lf 963886877550231636) (lf 118209782145171) (lf 118209782145171)) (node (lf 34638576050203) (lf 8486484153190006341676) (lf 34638576050203) (lf 34638576050203)) (node (lf 136904298930389) (lf 1035951066443415624) (lf 136904298930389) (lf 136904298930389)) (node (lf 140204243271902) (lf 6051207673089068548108) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 12819112095) (lf 963856087936090140) (lf 12819112095) (lf 12819112095)) (node (lf 46734412161093) (lf 963886874261880884) (lf 46734412161093) (lf 46734412161093)) (node (lf 9371954918370892693662) (lf 9150621011627589025888) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3522869) (lf 882806691967041556) (lf 3522869) (lf 3522869)))) (node (node (node (lf 319495) (lf 3375481) (lf 855785095008075808) (lf 319495)) (node (lf 10920940892388331913224) (lf 116553870164008) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 6375989319) (lf 1008911876090232890) (lf 6375989319) (lf 6375989319)) (node (lf 66527500738601) (lf 5682227753418909384712) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1187857) (lf 119852807651339) (lf 972878686393663536) (lf 1187857)) (node (lf 1080969475564863632) (lf 864785690750517292) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 52232641470535) (lf 1035933474257174592) (lf 52232641470535) (lf 52232641470535)) (node (lf 1859795) (lf 828759097586614280) (lf 1859795) (lf 1859795))) (node (node (lf 5972959241) (lf 85765396955164) (lf 5972959241) (lf 5972959241)) (node (lf 69823350956063) (lf 1008906378532012084) (lf 69823350956063) (lf 69823350956063)) (node (lf 122610245001371) (lf 8486466156383682871372) (lf 122610245001371) (lf 122610245001371)) (node (lf 3211529) (lf 828753600296828940) (lf 3211529) (lf 3211529))) (node (node (lf 106113677910173) (lf 963856087936204828) (lf 106113677910173) (lf 106113677910173)) (node (lf 1026932878448541828) (lf 1026940568519524404) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15101304993) (lf 134702523547656) (lf 15101304993) (lf 15101304993)) (node (lf 3162439) (lf 999880488116797460) (lf 3162439) (lf 3162439)))) (node (node (node (lf 9664798854) (lf 85770967089180) (lf 6494001601647080685604) (lf 9664798854)) (node (lf 97318390243469) (lf 1080969471201902632) (lf 97318390243469) (lf 97318390243469)) (node (lf 16175079629) (lf 954875276826345530) (lf 16175079629) (lf 16175079629)) (node (lf 69826572574823) (lf 7305577260705321746440) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1450129) (lf 963870384875814966) (lf 108864000032838) (lf 1450129)) (node (lf 105015777091763) (lf 864785690750566444) (lf 105015777091763) (lf 105015777091763)) (node (lf 135804653068439) (lf 8855419045659984740416) (lf 135804653068439) (lf 135804653068439)) (node (lf 7986798647) (lf 855758702970912776) (lf 7986798647) (lf 7986798647))) (node (node (lf 8043492070650799079562) (lf 7527046286976412385308) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1144019871287591070) (lf 136347495383092) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 8265136760400524181660) (lf 9150593983432754987092) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3227927) (lf 828747003763834900) (lf 3227927) (lf 3227927))) (node (node (lf 6644080675) (lf 8265105201110486532124) (lf 6644080675) (lf 6644080675)) (node (lf 1035941177349128326) (lf 1144040757645852724) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 55531981545509) (lf 1103489670777962516) (lf 55531981545509) (lf 55531981545509)) (node (lf 3391829) (lf 6494001593950499291158) (lf 3391829) (lf 3391829)))))) (node (node (node (node (node (lf 286725) (lf 3359063) (lf 6494019608349008805910) (lf 286725)) (node (lf 15235063971) (lf 9371954881531346681884) (lf 15235063971) (lf 15235063971)) (node (lf 57729259987013) (lf 100060390441014) (lf 57729259987013) (lf 57729259987013)) (node (lf 1603336999258325028) (lf 1103472078725873686) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 352267) (lf 864776899422322716) (lf 8191102056431446442020) (lf 352267)) (node (lf 96768634421388) (lf 117653516124200) (lf 96768634421388) (lf 96768634421388)) (node (lf 123159128408208) (lf 1035940071326974010) (lf 123159128408208) (lf 123159128408208)) (node (lf 13503521126143398363182) (lf 6051207670890045292552) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 10134659219) (lf 105557411708939) (lf 118759604682840) (lf 10134659219)) (node (lf 135802505339063) (lf 1008900880973905964) (lf 135802505339063) (lf 135802505339063)) (node (lf 9076770979996205891734) (lf 9371954901322555981888) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16712130743) (lf 8781532959386884407304) (lf 16712130743) (lf 16712130743))) (node (node (lf 18143888236565) (lf 8855211860285916020764) (lf 18143888236565) (lf 18143888236565)) (node (lf 35738356162593) (lf 963875879145439284) (lf 35738356162593) (lf 35738356162593)) (node (lf 69825498701903) (lf 9371981933915436531796) (lf 69825498701903) (lf 69825498701903)) (node (lf 3522841) (lf 6493974571253223391252) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1597575) (lf 3539297) (lf 891795196571336726) (lf 1597575)) (node (lf 125355399856260) (lf 1116987273641295912) (lf 125355399856260) (lf 125355399856260)) (node (lf 12175256455500821782538) (lf 7822338321638029361206) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 131407143526599) (lf 134702523793446) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 112711552835717) (lf 123154362794024) (lf 972867686445547556) (lf 112711552835717)) (node (lf 11745452199) (lf 1080980466318344232) (lf 11745452199) (lf 11745452199)) (node (lf 14698569923) (lf 1080981565829988410) (lf 14698569923) (lf 14698569923)) (node (lf 17114718415) (lf 828750301493461000) (lf 17114718415) (lf 17114718415))) (node (node (lf 117108525670533) (lf 139646432919563) (lf 972888577166475338) (lf 117108525670533)) (node (lf 136902151184567) (lf 1116987273641525292) (lf 136902151184567) (lf 136902151184567)) (node (lf 6510288981) (lf 1008923970718318664) (lf 6510288981) (lf 6510288981)) (node (lf 136905573990584) (lf 6272559594774731063308) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 2214846487) (lf 7084369465202851627036) (lf 2214846487) (lf 2214846487)) (node (lf 13356277955) (lf 136347495497780) (lf 13356277955) (lf 13356277955)) (node (lf 122610245099727) (lf 8486511200076538052698) (lf 122610245099727) (lf 122610245099727)) (node (lf 3457321) (lf 738671709728833556) (lf 3457321) (lf 3457321)))) (node (node (node (lf 10000343173) (lf 3408241) (lf 882790196339834906) (lf 10000343173)) (node (lf 22542605918217) (lf 100059450884136) (lf 22542605918217) (lf 22542605918217)) (node (lf 14832738507) (lf 8486511180285328752694) (lf 14832738507) (lf 14832738507)) (node (lf 57731273498665) (lf 1103503967650562116) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1695889) (lf 9060286516) (lf 855775195645329446) (lf 1695889)) (node (lf 106114751783085) (lf 1080989262411497512) (lf 106114751783085) (lf 106114751783085)) (node (lf 121510599237781) (lf 1144039658134208570) (lf 121510599237781) (lf 121510599237781)) (node (lf 811091) (lf 738665112659066888) (lf 811091) (lf 811091))) (node (node (lf 963870386419851398) (lf 1035945571099918422) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 483357) (lf 8486529189186280128556) (lf 483357) (lf 483357)) (node (lf 136354476007638) (lf 1080989262411497544) (lf 136354476007638) (lf 136354476007638)) (node (lf 3187075) (lf 6125012663782550487052) (lf 3187075) (lf 3187075))) (node (node (lf 12819095703) (lf 1080949679992553500) (lf 12819095703) (lf 12819095703)) (node (lf 97926090784102505085681668) (lf 1080980466318344244) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 193520556818464) (lf 9371981942711529554020) (lf 193520556818464) (lf 193520556818464)) (node (lf 3391803) (lf 7969849205141493235732) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1630343) (lf 3506553) (lf 101165808025632) (lf 1630343)) (node (lf 11745468587) (lf 126450682773544) (lf 11745468587) (lf 11745468587)) (node (lf 1827023) (lf 1144019866924613690) (lf 1827023) (lf 1827023)) (node (lf 66527500509225) (lf 6493884492663606050824) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 3288473609) (lf 126452897726516) (lf 8191327243009885143088) (lf 3288473609)) (node (lf 12282388643) (lf 1008900880973856812) (lf 12282388643) (lf 12282388643)) (node (lf 119311441748167) (lf 7896125303430559924288) (lf 119311441748167) (lf 119311441748167)) (node (lf 2007269) (lf 792708308187611144) (lf 2007269) (lf 2007269))) (node (node (lf 1269787) (lf 954848888546983964) (lf 1269787) (lf 1269787)) (node (lf 96114251522628260181950494) (lf 1144014369366392884) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 999919527894007962) (lf 8043744303011894837332) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3195149) (lf 6051207677487115059220) (lf 3195149) (lf 3195149))) (node (node (lf 123708011454621) (lf 1116978477548503068) (lf 123708011454621) (lf 123708011454621)) (node (lf 56630687899719) (lf 1026943867054456884) (lf 56630687899719) (lf 56630687899719)) (node (lf 15504023779) (lf 1103500665089097736) (lf 15504023779) (lf 15504023779)) (node (lf 3342663) (lf 7305631311597431685142) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 548875) (lf 3359067) (lf 855785094336987158) (lf 548875)) (node (lf 12013887651) (lf 94561490010152) (lf 12013887651) (lf 12013887651)) (node (lf 57729259986953) (lf 1035927976698921014) (lf 57729259986953) (lf 57729259986953)) (node (lf 134155788370084) (lf 134700241584150) (lf 134155788370084) (lf 134155788370084))) (node (node (lf 1400971) (lf 1008892087498440732) (lf 7010555471708161441828) (lf 1400971)) (node (lf 4228259887) (lf 131948912115752) (lf 4228259887) (lf 4228259887)) (node (lf 131956429389968) (lf 963886874261880890) (lf 131956429389968) (lf 131956429389968)) (node (lf 16175194343) (lf 7010438362724686807048) (lf 16175194343) (lf 16175194343))) (node (node (lf 10403111059) (lf 112155286781963) (lf 891817186803892286) (lf 10403111059)) (node (lf 105015642841255) (lf 1116987273641410604) (lf 105015642841255) (lf 105015642841255)) (node (lf 53332287348821) (lf 981896874993221704) (lf 53332287348821) (lf 53332287348821)) (node (lf 16577781975) (lf 8781541966586139164680) (lf 16577781975) (lf 16577781975))) (node (node (lf 88521223397525) (lf 85766739230748) (lf 88521223397525) (lf 88521223397525)) (node (lf 106115691389089) (lf 1035933474257109044) (lf 106115691389089) (lf 106115691389089)) (node (lf 69825364418639) (lf 9150566962934502342742) (lf 69825364418639) (lf 69825364418639)) (node (lf 3293467) (lf 7305631310497920057364) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1335443) (lf 3457381) (lf 999881587628425238) (lf 1335443)) (node (lf 56628540153895) (lf 105557411659816) (lf 56628540153895) (lf 56628540153895)) (node (lf 13758980291) (lf 8265096208204882935862) (lf 13758980291) (lf 13758980291)) (node (lf 135805726941351) (lf 134701986414640) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 7527046280383705464964) (lf 136348502523944) (lf 7305703377987562766374) (lf 7527046280383705464964)) (node (lf 16040452263) (lf 1008923970718318632) (lf 16040452263) (lf 16040452263)) (node (lf 46734814781461) (lf 1026940568519524410) (lf 46734814781461) (lf 46734814781461)) (node (lf 9372026984762097385646) (lf 7969714090555602108424) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 116558232961156) (lf 1026926277217255488) (lf 116558232961156) (lf 116558232961156)) (node (lf 16644513974) (lf 8412670155297269645356) (lf 16644513974) (lf 16644513974)) (node (lf 66526963769417) (lf 1008926169741606984) (lf 66526963769417) (lf 66526963769417)) (node (lf 69826438225983) (lf 7231790286609372577804) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 4228112411) (lf 8412535038512355262492) (lf 4228112411) (lf 4228112411)) (node (lf 13624729795) (lf 981896874993221684) (lf 13624729795) (lf 13624729795)) (node (lf 140202699612319) (lf 9150621008329054142554) (lf 140202699612319) (lf 140202699612319)) (node (lf 3178801) (lf 8191102047635353419796) (lf 3178801) (lf 3178801)))) (node (node (node (lf 11074117765) (lf 3506545) (lf 7969732118148251156512) (lf 11074117765)) (node (lf 57727112241161) (lf 1008906378532012072) (lf 57727112241161) (lf 57727112241161)) (node (lf 14832738445) (lf 8855473083357955145782) (lf 14832738445) (lf 14832738445)) (node (lf 66527500755017) (lf 134703462809670) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1302663) (lf 112159514787892) (lf 972868785957175334) (lf 1302663)) (node (lf 132504104607917) (lf 1117019159478976552) (lf 132504104607917) (lf 132504104607917)) (node (lf 9003002018649834406036) (lf 1117024657037197370) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2023669) (lf 7231871349203642138632) (lf 2023669) (lf 2023669))) (node (node (lf 5972877333) (lf 1035951068658057312) (lf 5972877333) (lf 5972877333)) (node (lf 434221) (lf 9371981911925203976236) (lf 434221) (lf 434221)) (node (lf 1558297154224275530) (lf 1144040757645852744) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3350935) (lf 6051252709085342334988) (lf 3350935) (lf 3350935))) (node (node (lf 1318945) (lf 7822284264148849655836) (lf 1318945) (lf 1318945)) (node (lf 125908377182403) (lf 1008923970718318644) (lf 125908377182403) (lf 125908377182403)) (node (lf 15101321437) (lf 9372063014101892137072) (lf 15101321437) (lf 15101321437)) (node (lf 3309887) (lf 7969876226739257507860) (lf 3309887) (lf 3309887)))) (node (node (node (lf 4899086345) (lf 3416479) (lf 882793494874718240) (lf 4899086345)) (node (lf 26941055131685) (lf 105557948629032) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040714443) (lf 119852807815226) (lf 16040714443) (lf 16040714443)) (node (lf 15235375275) (lf 5903624711100845686792) (lf 15235375275) (lf 15235375275))) (node (node (lf 11879456909) (lf 139646432870407) (lf 909834889216999492) (lf 11879456909)) (node (lf 3557072917) (lf 1144008871808237612) (lf 3557072917) (lf 3557072917)) (node (lf 135804250415303) (lf 8486457142587358347328) (lf 135804250415303) (lf 135804250415303)) (node (lf 8121147495) (lf 909828288926007304) (lf 8121147495) (lf 8121147495))) (node (node (lf 85231410240267290920763402) (lf 1080949679992406044) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 140200686117039) (lf 116553870164020) (lf 140200686117039) (lf 140200686117039)) (node (lf 14832853149) (lf 9150548947436481200212) (lf 14832853149) (lf 14832853149)) (node (lf 3211535) (lf 7010438369321756573716) (lf 3211535) (lf 3211535))) (node (node (lf 1008911880453079196) (lf 8043735265026314502172) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 98531217821732469624815622) (lf 1144037459110920244) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1892579) (lf 134702523580428) (lf 1892579) (lf 1892579)) (node (lf 3162443) (lf 6125057705276382412822) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3318163) (lf 101165136936982) (lf 77978150488493595035746308)) (node (lf 55528357437477) (lf 94562832187432) (lf 55528357437477) (lf 55528357437477)) (node (lf 57730333745161) (lf 7822284278442500816950) (lf 57730333745161) (lf 57730333745161)) (node (lf 61029942616135) (lf 1103489671583268896) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 80999653353768227677749252) (lf 9328558120) (lf 882806693040783396) (lf 80999653353768227677749252)) (node (lf 7449468971) (lf 1026932871938015272) (lf 7449468971) (lf 7449468971)) (node (lf 6107619411) (lf 1035944469373550650) (lf 6107619411) (lf 6107619411)) (node (lf 140203907735783) (lf 8191029983444245594120) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 14161240211) (lf 119852807700487) (lf 909834883848290372) (lf 14161240211)) (node (lf 135802505322663) (lf 9150449846254446313516) (lf 135802505322663) (lf 135802505322663)) (node (lf 53332287348809) (lf 981901273039798344) (lf 53332287348809) (lf 53332287348809)) (node (lf 1693419988264484952) (lf 972852293282758664) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 121506840682637) (lf 981870486713958428) (lf 121506840682637) (lf 121506840682637)) (node (lf 106115624272048) (lf 112155286896692) (lf 106115624272048) (lf 106115624272048)) (node (lf 123710025195727) (lf 9371954913417183887446) (lf 123710025195727) (lf 123710025195727)) (node (lf 3162407) (lf 8781370836397368541204) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1089541) (lf 3408231) (lf 7010483408616565243930) (lf 1089541)) (node (lf 88859811120685952352403462) (lf 117653515960360) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14698504387) (lf 8412679167994082541622) (lf 14698504387) (lf 14698504387)) (node (lf 1108016365720846502) (lf 134704671424600) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 647185) (lf 94561892663307) (lf 882806693175001126) (lf 647185)) (node (lf 62125695672361) (lf 1008926169741606952) (lf 62125695672361) (lf 62125695672361)) (node (lf 1531270608053633044) (lf 1026943867054456890) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1657386792662138928) (lf 6272631650169745866760) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 5838921751) (lf 123154362794056) (lf 5838921751) (lf 5838921751)) (node (lf 3959840795) (lf 8412679162496524402732) (lf 3959840795) (lf 3959840795)) (node (lf 123709622509781) (lf 1117012562409111624) (lf 123709622509781) (lf 123709622509781)) (node (lf 140204310388959) (lf 8191020978444014092300) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 6375858207) (lf 85766739279900) (lf 6375858207) (lf 6375858207)) (node (lf 15235375299) (lf 1080976068271767604) (lf 15235375299) (lf 15235375299)) (node (lf 8265145767599913156766) (lf 9150612004428334268512) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3391797) (lf 7969786154746709934100) (lf 3391797) (lf 3391797)))) (node (node (node (lf 13221798021) (lf 3473779) (lf 7969741125347505913888) (lf 13221798021)) (node (lf 57727649128457) (lf 105557411708968) (lf 57727649128457) (lf 57727649128457)) (node (lf 5302214727) (lf 954868679756480570) (lf 5302214727) (lf 5302214727)) (node (lf 62129454227529) (lf 134705073422430) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1695903) (lf 117656804573236) (lf 972870984980430890) (lf 1695903)) (node (lf 1080969475564880044) (lf 1144050653250650152) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1761367) (lf 963875879145504832) (lf 1761367) (lf 1761367)) (node (lf 2023651) (lf 747672311913824264) (lf 2023651) (lf 2023651))) (node (node (lf 2214764553) (lf 1144037459110920203) (lf 2214764553) (lf 2214764553)) (node (lf 35738356244535) (lf 954863182198259764) (lf 35738356244535) (lf 35738356244535)) (node (lf 122610379350219) (lf 8265096220299510841420) (lf 122610379350219) (lf 122610379350219)) (node (lf 3547567) (lf 7969714092754625363980) (lf 3547567) (lf 3547567))) (node (node (lf 53330676293661) (lf 9150449837458353291292) (lf 53330676293661) (lf 53330676293661)) (node (lf 125908377182341) (lf 1117010363385823284) (lf 125908377182341) (lf 125908377182341)) (node (lf 15101321377) (lf 1103469878763061256) (lf 15101321377) (lf 15101321377)) (node (lf 3547567) (lf 891794097059708948) (lf 3547567) (lf 3547567)))) (node (node (node (lf 79174032212100) (lf 3441023) (lf 999887085186564128) (lf 79174032212100)) (node (lf 97318390292645) (lf 1008911876090232872) (lf 97318390292645) (lf 97318390292645)) (node (lf 15101190349) (lf 131948912115770) (lf 15101190349) (lf 15101190349)) (node (lf 15168258218) (lf 828743704423596040) (lf 15168258218) (lf 15168258218))) (node (node (lf 1187977) (lf 100059450884107) (lf 909835988728627270) (lf 1187977)) (node (lf 11437512784544503578662) (lf 8412535047308448284716) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 122609976631447) (lf 8412679173491640680512) (lf 122609976631447) (lf 122609976631447)) (node (lf 8523800663) (lf 1071957875511640072) (lf 8523800663) (lf 8523800663))) (node (node (lf 120407194837147) (lf 6715389547731715719196) (lf 120407194837147) (lf 120407194837147)) (node (lf 864796144030826654) (lf 125351036928052) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 14832804045) (lf 8855419056655101018196) (lf 14832804045) (lf 14832804045)) (node (lf 3326223) (lf 675621314945531924) (lf 3326223) (lf 3326223))) (node (node (lf 1335331) (lf 9150539909450900865052) (lf 1335331) (lf 1335331)) (node (lf 127008023044291) (lf 1144039658134208564) (lf 127008023044291) (lf 127008023044291)) (node (lf 1859747) (lf 134699570495500) (lf 1859747) (lf 1859747)) (node (lf 3457357) (lf 7231862349700968775702) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1335429) (lf 3440993) (lf 7969876227838769135638) (lf 1335429)) (node (lf 125905692565667) (lf 981879282806915112) (lf 125905692565667) (lf 125905692565667)) (node (lf 12101532535098123517960) (lf 963870381587365942) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 65427854647335) (lf 1103489671851704356) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 95118293082253) (lf 105562176487464) (lf 882795693897973796) (lf 95118293082253)) (node (lf 11879702699) (lf 981901273039798312) (lf 11879702699) (lf 11879702699)) (node (lf 14295916691) (lf 981902372551442490) (lf 14295916691) (lf 14295916691)) (node (lf 140203907735727) (lf 693629116385280008) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 5704491029) (lf 126450682773515) (lf 8191327255104513048646) (lf 5704491029)) (node (lf 9076653869361651925142) (lf 981879282807144492) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 5973401673) (lf 1080980466318344264) (lf 5973401673) (lf 5973401673)) (node (lf 136905775325369) (lf 5682263784414951669772) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 990878240020267148) (lf 1080949679992504348) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1597507) (lf 123151745351732) (lf 1597507) (lf 1597507)) (node (lf 140202833862871) (lf 9371981935014948159574) (lf 140202833862871) (lf 140202833862871)) (node (lf 3309863) (lf 828752501322055700) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1409392645) (lf 3285391) (lf 828753601236353050) (lf 1409392645)) (node (lf 1035927981061849222) (lf 126450682724392) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 182524098199620) (lf 8412697182392592056374) (lf 182524098199620) (lf 182524098199620)) (node (lf 9076870067985174806694) (lf 134702925938750) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1187979) (lf 3892740107) (lf 999900283486847014) (lf 1187979)) (node (lf 91880723694654925561987088) (lf 1026943867054456872) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 119311307530389) (lf 1144037459110920250) (lf 119311307530389) (lf 119311307530389)) (node (lf 16175186096) (lf 7231862342004387381256) (lf 16175186096) (lf 16175186096))) (node (node (lf 118209782210711) (lf 1008922873824018516) (lf 118209782210711) (lf 118209782210711)) (node (lf 11584834533905444192282) (lf 8412724198492798189612) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1117015867454570708) (lf 1080987063388209224) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 140204243271870) (lf 6272568601973985820684) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 14966595743) (lf 981870486714007580) (lf 14966595743) (lf 14966595743)) (node (lf 55530505183301) (lf 981901273039798324) (lf 55530505183301) (lf 55530505183301)) (node (lf 9371950412022486253726) (lf 9371981940512506298464) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3359031) (lf 891813891221798932) (lf 3359031) (lf 3359031)))) (node (node (node (lf 581639) (lf 3408249) (lf 882806692772347936) (lf 581639)) (node (lf 1400875) (lf 117653516009512) (lf 1400875) (lf 1400875)) (node (lf 7449731143) (lf 1026926274868150330) (lf 7449731143) (lf 7449731143)) (node (lf 57731139051561) (lf 5903588682303826657288) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 1140957193) (lf 119856096297012) (lf 101166881767472) (lf 1140957193)) (node (lf 1466419) (lf 94562832252972) (lf 1466419) (lf 1466419)) (node (lf 52232641372183) (lf 1080969471201968192) (lf 52232641372183) (lf 52232641372183)) (node (lf 1859763) (lf 7010555456314998652936) (lf 1859763) (lf 1859763))) (node (node (lf 1261056276323024916) (lf 819740897712603164) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 69823216705591) (lf 1026920777309929524) (lf 69823216705591) (lf 69823216705591)) (node (lf 999920078253867210) (lf 8412724216084984234060) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3227913) (lf 747674510937079820) (lf 3227913) (lf 3227913))) (node (node (lf 123705863954589) (lf 981870486714122268) (lf 123705863954589) (lf 123705863954589)) (node (lf 1026937276495052932) (lf 1035947767908483124) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15101272225) (lf 1103486371437723656) (lf 15101272225) (lf 15101272225)) (node (lf 3211591) (lf 7969687076654419230742) (lf 3211591) (lf 3211591)))) (node (node (node (lf 9664798852) (lf 85765396856843) (lf 828753601907441700) (lf 9664798852)) (node (lf 792728653582860428) (lf 1116998268757737512) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 15101173905) (lf 963882476215304250) (lf 15101173905) (lf 15101173905)) (node (lf 62129856897103) (lf 7969660047360073564168) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 1204243) (lf 1008906381149601846) (lf 1071965575314260038) (lf 1204243)) (node (lf 101717107957927) (lf 94562832302124) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804116066455) (lf 9371927879724791709760) (lf 135804116066455) (lf 135804116066455)) (node (lf 7986667575) (lf 7305793433487435923464) (lf 7986667575) (lf 7986667575))) (node (node (lf 981871590655615114) (lf 7822194192156302082076) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 9371810785588483047582) (lf 139646432919604) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1826911) (lf 9371954912317672259668) (lf 1826911) (lf 1826911)) (node (lf 3277079) (lf 7010456383720266088468) (lf 3277079) (lf 3277079))) (node (node (lf 2886000675) (lf 8486466129995403804700) (lf 2886000675) (lf 2886000675)) (node (lf 1035945575395639430) (lf 1117024657037197364) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 57731139018789) (lf 1103490770289606676) (lf 57731139018789) (lf 57731139018789)) (node (lf 3424597) (lf 828753600967917590) (lf 3424597) (lf 3424597)))))) (node (node (node (node (node (lf 548869) (lf 3424599) (lf 7969759134248457289750) (lf 548869)) (node (lf 11476983971) (lf 9371972895929856196636) (lf 11476983971) (lf 11476983971)) (node (lf 40136939708425) (lf 963870381587251254) (lf 40136939708425) (lf 40136939708425)) (node (lf 1603338648727093284) (lf 134702523662358) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 614411) (lf 954848891969896476) (lf 747687705076613156) (lf 614411)) (node (lf 1433647) (lf 119852807815208) (lf 1433647) (lf 1433647)) (node (lf 131955221430416) (lf 1080976068271767610) (lf 131955221430416) (lf 131955221430416)) (node (lf 13503584177088541343790) (lf 6124994647185017716744) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 10403094675) (lf 105562444922938) (lf 122058139566174) (lf 10403094675)) (node (lf 101717107859607) (lf 1026915279751823404) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076798002144061472918) (lf 8486529200181396406336) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 17114783975) (lf 7969885227341442498568) (lf 17114783975) (lf 17114783975))) (node (node (lf 18143888236557) (lf 819740897712701468) (lf 18143888236557) (lf 18143888236557)) (node (lf 4362477601) (lf 981890277923356724) (lf 4362477601) (lf 4362477601)) (node (lf 69825498701855) (lf 9372062998708729348180) (lf 69825498701855) (lf 69825498701855)) (node (lf 3195163) (lf 828750302298767380) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1204363) (lf 3375461) (lf 8191327228716233981974) (lf 1204363)) (node (lf 125355869642884) (lf 1144008871808172072) (lf 125355869642884) (lf 125355869642884)) (node (lf 12175256455500754599946) (lf 8265060179407863906358) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 131407143526567) (lf 134701315325990) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 112711552966797) (lf 123151745089547) (lf 828755801064947750) (lf 112711552966797)) (node (lf 12819226795) (lf 1117009263874179112) (lf 12819226795) (lf 12819226795)) (node (lf 14698569875) (lf 1117010363385823290) (lf 14698569875) (lf 14698569875)) (node (lf 17114718383) (lf 7010483398720960593928) (lf 17114718383) (lf 17114718383))) (node (node (lf 85771907383428) (lf 105562176553024) (lf 999917871512141912) (lf 85771907383428)) (node (lf 12886417590) (lf 1144008871808401452) (lf 12886417590) (lf 12886417590)) (node (lf 66526426865737) (lf 1035945568885194824) (lf 66526426865737) (lf 66526426865737)) (node (lf 2007261) (lf 6493920523659648335884) (lf 2007261) (lf 2007261))) (node (node (lf 4228128799) (lf 819740898920677404) (lf 4228128799) (lf 4228128799)) (node (lf 13624713411) (lf 139646433034292) (lf 13624713411) (lf 13624713411)) (node (lf 140202699612375) (lf 9150593986731289870426) (lf 140202699612375) (lf 140202699612375)) (node (lf 3162411) (lf 6494001592850987663380) (lf 3162411) (lf 3162411)))) (node (node (node (lf 11074084997) (lf 3441009) (lf 6125057710773940551712) (lf 11074084997)) (node (lf 57727112241189) (lf 864791188308672552) (lf 57727112241189) (lf 57727112241189)) (node (lf 13758980237) (lf 8855446061760190873654) (lf 13758980237) (lf 13758980237)) (node (lf 66528037642343) (lf 134703328591940) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1302667) (lf 4832264203) (lf 8191246172719034187814) (lf 1302667)) (node (lf 132503030849709) (lf 1117018059967332392) (lf 132503030849709) (lf 132503030849709)) (node (lf 119311307415701) (lf 1080990361923141690) (lf 119311307415701) (lf 119311307415701)) (node (lf 811059) (lf 6494001586253917896712) (lf 811059) (lf 811059))) (node (node (lf 7896026205551422750854) (lf 1117010364392734806) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 532533) (lf 8855464070661142249516) (lf 532533) (lf 532533)) (node (lf 136354476007636) (lf 1117018059967332424) (lf 136354476007636) (lf 136354476007636)) (node (lf 3195139) (lf 828747003226963980) (lf 3195139) (lf 3195139))) (node (node (lf 14966579351) (lf 1116978477548388380) (lf 14966579351) (lf 14966579351)) (node (lf 97926681115941660810297348) (lf 1117009263874179124) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1585320401457315872) (lf 9150666049822886068324) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3211583) (lf 8191210134026410508308) (lf 3211583) (lf 3211583)))) (node (node (node (lf 1122313) (lf 3539321) (lf 855771897110446112) (lf 1122313)) (node (lf 11611234467) (lf 131948912001064) (lf 11611234467) (lf 11611234467)) (node (lf 1958095) (lf 112155286896698) (lf 1958095) (lf 1958095)) (node (lf 16040878283) (lf 630578721601978376) (lf 16040878283) (lf 16040878283))) (node (node (lf 3288604689) (lf 126450682724363) (lf 882809992917844030) (lf 3288604689)) (node (lf 12282388627) (lf 1026915279751774252) (lf 12282388627) (lf 12282388627)) (node (lf 119311441748119) (lf 8265060184905422045248) (lf 119311441748119) (lf 119311441748119)) (node (lf 2007253) (lf 855785093397463048) (lf 2007253) (lf 2007253))) (node (node (lf 50029859676187) (lf 1008892084880736284) (lf 50029859676187) (lf 50029859676187)) (node (lf 106115691372719) (lf 105557411708980) (lf 106115691372719) (lf 106115691372719)) (node (lf 15101305051) (lf 8265105231896812109908) (lf 15101305051) (lf 15101305051)) (node (lf 3244301) (lf 6124994653782087483412) (lf 3244301) (lf 3244301))) (node (node (lf 123708011454609) (lf 7822338307344378200092) (lf 123708011454609) (lf 123708011454609)) (node (lf 56630687883331) (lf 1035951066443415604) (lf 56630687883331) (lf 56630687883331)) (node (lf 1876195) (lf 1103503963624030216) (lf 1876195) (lf 1876195)) (node (lf 3408201) (lf 7969714098252183502870) (lf 3408201) (lf 3408201))))) (node (node (node (node (lf 286739) (lf 3391835) (lf 882806692101259286) (lf 286739)) (node (lf 15235113123) (lf 819749693805658152) (lf 15235113123) (lf 15235113123)) (node (lf 57730333745221) (lf 1080963973643714614) (lf 57730333745221) (lf 57730333745221)) (node (lf 1099004218327990436) (lf 134700510019610) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 1663115) (lf 3489988615) (lf 7305703376888051138596) (lf 1663115)) (node (lf 7449485359) (lf 136347495497768) (lf 7449485359) (lf 7449485359)) (node (lf 1728595) (lf 981901273039798330) (lf 1728595) (lf 1728595)) (node (lf 17114734831) (lf 7231799291609604079624) (lf 17114734831) (lf 17114734831))) (node (node (lf 12013723795) (lf 116553870163979) (lf 7969885260326791331908) (lf 12013723795)) (node (lf 105015642841239) (lf 1144008871808286764) (lf 105015642841239) (lf 105015642841239)) (node (lf 48934106603593) (lf 1080976068271767624) (lf 48934106603593) (lf 48934106603593)) (node (lf 16577781943) (lf 7969903241739952013320) (lf 16577781943) (lf 16577781943))) (node (node (lf 86322065875085) (lf 918820090991247388) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115691323553) (lf 1080969471201902644) (lf 106115691323553) (lf 106115691323553)) (node (lf 105785658228184424664121374) (lf 8412724221582542372950) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3277089) (lf 7969714097152671875092) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1597587) (lf 3506533) (lf 6051252716781923729434) (lf 1597587)) (node (lf 88858040197222780681601030) (lf 4832264232) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14698520779) (lf 8486457137089800208438) (lf 14698520779) (lf 14698520779)) (node (lf 131407143297191) (lf 134702926594110) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 7527046286980976582794) (lf 139646432772107) (lf 7969786164642314584102) (lf 7527046286980976582794)) (node (lf 16040583343) (lf 1026938369496236072) (lf 16040583343) (lf 16040583343)) (node (lf 48933972254741) (lf 1080983764853276730) (lf 48933972254741) (lf 48933972254741)) (node (lf 1974385) (lf 8191075019440519381000) (lf 1974385) (lf 1974385))) (node (node (lf 954848892909928580) (lf 1035933476472012864) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 136352328261814) (lf 8486457131592242069548) (lf 136352328261814) (lf 136352328261814)) (node (lf 6510288969) (lf 1026940568519524424) (lf 6510288969) (lf 6510288969)) (node (lf 1720444884563640414) (lf 7305577262904345001996) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 6375596059) (lf 9150404801462079504412) (lf 6375596059) (lf 6375596059)) (node (lf 14161600707) (lf 1008918473160097844) (lf 14161600707) (lf 14161600707)) (node (lf 140202699579599) (lf 9371981937213971415130) (lf 140202699579599) (lf 140202699579599)) (node (lf 3211569) (lf 747678908983590932) (lf 3211569) (lf 3211569)))) (node (node (node (lf 13221601413) (lf 3359091) (lf 738678306798600224) (lf 13221601413)) (node (lf 26940786647049) (lf 1026920777309929512) (lf 26940786647049) (lf 26940786647049)) (node (lf 121509793800333) (lf 9371981917422762115126) (lf 121509793800333) (lf 121509793800333)) (node (lf 66527500754985) (lf 134703731245130) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1433735) (lf 116557292929076) (lf 999890383721447462) (lf 1433735)) (node (lf 132503030833297) (lf 1144040757645852712) (lf 132503030833297) (lf 132503030833297)) (node (lf 9002984002601856041108) (lf 1144046255204073530) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2007267) (lf 7305658325498614562824) (lf 2007267) (lf 2007267))) (node (node (lf 2214780937) (lf 1117015861950873696) (lf 2214780937) (lf 2214780937)) (node (lf 434205) (lf 100059450884148) (lf 434205) (lf 434205)) (node (lf 1558297154224275482) (lf 1117024657037197384) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3449251) (lf 6125039685380314759180) (lf 3449251) (lf 3449251))) (node (node (lf 4362346525) (lf 7896071240443822080028) (lf 4362346525) (lf 4362346525)) (node (lf 125908377247941) (lf 1026938369496236084) (lf 125908377247941) (lf 125908377247941)) (node (lf 123710025212065) (lf 1103458883646619656) (lf 123710025212065) (lf 123710025212065)) (node (lf 3350935) (lf 882786897804951572) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4899282953) (lf 3359103) (lf 8191246169420499304480) (lf 4899282953)) (node (lf 26941055131661) (lf 918839882200645672) (lf 26941055131661) (lf 26941055131661)) (node (lf 14966972615) (lf 123151745351738) (lf 14966972615) (lf 14966972615)) (node (lf 15973761226) (lf 6051198663690790535176) (lf 15973761226) (lf 15973761226))) (node (node (lf 1187981) (lf 139646432870411) (lf 972885284000301124) (lf 1187981)) (node (lf 1387137825643986964) (lf 819749694074175532) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 119311441649815) (lf 8855392024062220468288) (lf 119311441649815) (lf 119311441649815)) (node (lf 8121147479) (lf 972878683709308936) (lf 8121147479) (lf 8121147479))) (node (node (lf 85232590831888008332066826) (lf 1116978477548240924) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 140200686117023) (lf 117653516009524) (lf 140200686117023) (lf 140200686117023)) (node (lf 15101305045) (lf 9371909876321398472788) (lf 15101305045) (lf 15101305045)) (node (lf 3244303) (lf 7231799298206673846292) (lf 3244303) (lf 3244303))) (node (node (lf 8265006124671624773776) (lf 8412670146501176623132) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 98531217821735768226848774) (lf 1035953265466703924) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15504007363) (lf 1103489670241091596) (lf 15504007363) (lf 15504007363)) (node (lf 3195211) (lf 6272631657866327261206) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 1106053) (lf 3342687) (lf 7969849206241004863510) (lf 1106053)) (node (lf 55528894308389) (lf 918828887084204072) (lf 55528894308389) (lf 55528894308389)) (node (lf 12101532535098123534404) (lf 7896071254737473241142) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 61029942616103) (lf 1103500666699710496) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 81000833945388945089052676) (lf 100064618266664) (lf 891813892295540772) (lf 81000833945388945089052676)) (node (lf 4228243495) (lf 1035940071326973992) (lf 4228243495) (lf 4228243495)) (node (lf 14430150867) (lf 1080980466318344250) (lf 14430150867) (lf 14430150867)) (node (lf 132507192058063) (lf 675614717875765256) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 7748434236364146507923) (lf 119852807700491) (lf 8191327254005001420868) (lf 7748434236364146507923)) (node (lf 135802505322647) (lf 918828887084433452) (lf 135802505322647) (lf 135802505322647)) (node (lf 66526963769431) (lf 1008922871206674504) (lf 66526963769431) (lf 66526963769431)) (node (lf 206716307161192) (lf 999873891047030792) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 720662262378037388) (lf 1008892084880834588) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 106115624272032) (lf 116553870278708) (lf 106115624272032) (lf 106115624272032)) (node (lf 140202833862875) (lf 8486529212276024311894) (lf 140202833862875) (lf 140202833862875)) (node (lf 3211559) (lf 6125057704176870785044) (lf 3211559) (lf 3211559)))) (node (node (node (lf 872488965) (lf 3457383) (lf 7969714100451206758426) (lf 872488965)) (node (lf 127005875298467) (lf 119852807651368) (lf 127005875298467) (lf 127005875298467)) (node (lf 8043708269824413548682) (lf 9150548930943806783542) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1071983720075411622) (lf 16443179112) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 647199) (lf 94567328596012) (lf 891813892429758502) (lf 647199)) (node (lf 62126769446957) (lf 1026940568519524392) (lf 62126769446957) (lf 62126769446957)) (node (lf 1531272257522401300) (lf 1035951066443415610) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 202317723713584) (lf 6493992579054663139336) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 84023517546408279781031942) (lf 126452897726536) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 3959775259) (lf 8486466138791496826924) (lf 3959775259) (lf 3959775259)) (node (lf 136903762043093) (lf 1144034160575987784) (lf 136903762043093) (lf 136903762043093)) (node (lf 140204310388927) (lf 666609717644263436) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 10805829787) (lf 918820090991296540) (lf 10805829787) (lf 10805829787)) (node (lf 8338874188302428700867) (lf 1117004865827602484) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9371954918371161194654) (lf 9371972933313251541088) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 3473717) (lf 792714905257377812) (lf 3473717) (lf 3473717)))) (node (node (node (lf 73735) (lf 3506547) (lf 747685506053357600) (lf 73735)) (node (lf 10920940892388331929636) (lf 4832313384) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 6375989323) (lf 963875879145439290) (lf 6375989323) (lf 6375989323)) (node (lf 62129454227497) (lf 134706147213416) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 1695919) (lf 117653515960331) (lf 855785096081817648) (lf 1695919)) (node (lf 1080961229026328720) (lf 819749693805723692) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 52232775721031) (lf 1008911876090298432) (lf 52232775721031) (lf 52232775721031)) (node (lf 2023635) (lf 8781397851398063046664) (lf 2023635) (lf 2023635))) (node (node (lf 5972959253) (lf 1117019160485757030) (lf 5972959253) (lf 5972959253)) (node (lf 69823350956091) (lf 963870381587218484) (lf 69823350956091) (lf 69823350956091)) (node (lf 122610245066955) (lf 9150539935839179931724) (lf 122610245066955) (lf 122610245066955)) (node (lf 3383707) (lf 828752500785184780) (lf 3383707) (lf 3383707))) (node (node (lf 6510092321) (lf 9371810766343270563868) (lf 6510092321) (lf 6510092321)) (node (lf 1026937276964839618) (lf 1144031961552699444) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 15101305049) (lf 1103472077786349576) (lf 15101305049) (lf 15101305049)) (node (lf 3195205) (lf 8191327227616722354196) (lf 3195205) (lf 3195205)))) (node (node (node (lf 79174032212100) (lf 3473791) (lf 1071944679627227168) (lf 79174032212100)) (node (lf 97318390292621) (lf 1026926274868150312) (lf 97318390292621) (lf 97318390292621)) (node (lf 16174932173) (lf 136347495497786) (lf 16174932173) (lf 16174932173)) (node (lf 130857051963562) (lf 7010429355525432049672) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 11879587985) (lf 100064886734902) (lf 972886383511928902) (lf 11879587985)) (node (lf 11437512784544503578646) (lf 9150404810258172526636) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 118211661586583) (lf 9371909865326282195008) (lf 118211661586583) (lf 118211661586583)) (node (lf 8523800631) (lf 7969849198544423469064) (lf 8523800631) (lf 8523800631))) (node (node (lf 120407060603027) (lf 774704901707366428) (lf 120407060603027) (lf 120407060603027)) (node (lf 1144019871287656622) (lf 126450682773556) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 14832803997) (lf 8412724220483030745172) (lf 14832803997) (lf 14832803997)) (node (lf 3162391) (lf 6051225691885624573972) (lf 3162391) (lf 3162391))) (node (node (lf 2617548835) (lf 9371900838335818137628) (lf 2617548835) (lf 2617548835)) (node (lf 127008023109831) (lf 1080990361923141684) (lf 127008023109831) (lf 127008023109831)) (node (lf 1876069) (lf 1103472078591655956) (lf 1876069) (lf 1876069)) (node (lf 3490125) (lf 7969732112650693017622) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1597573) (lf 3473761) (lf 882787997316579350) (lf 1597573)) (node (lf 125905692565637) (lf 1008900880973791272) (lf 125905692565637) (lf 125905692565637)) (node (lf 1663051) (lf 1008906378532159542) (lf 1663051) (lf 1663051)) (node (lf 108203214782563847118798918) (lf 1103490771363348516) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 112710479126669) (lf 9060286504) (lf 7969885242734605287460) (lf 112710479126669)) (node (lf 11879702695) (lf 1008922871206674472) (lf 11879702695) (lf 11879702695)) (node (lf 14698602707) (lf 1008923970718318650) (lf 14698602707) (lf 14698602707)) (node (lf 17114718439) (lf 6051252706886319079432) (lf 17114718439) (lf 17114718439))) (node (node (lf 5704687637) (lf 131948912001031) (lf 972886378143219782) (lf 5704687637)) (node (lf 9076626847213796245654) (lf 1008900880974020652) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8120901719) (lf 1117009263874179144) (lf 8120901719) (lf 8120901719)) (node (lf 136905708437720) (lf 5903624713299868942348) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 990879889489035404) (lf 1116978477548339228) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 4765294659) (lf 125351037042740) (lf 4765294659) (lf 4765294659)) (node (lf 123710025162911) (lf 9150666042126304673878) (lf 123710025162911) (lf 123710025162911)) (node (lf 3326247) (lf 7231862348601457147924) (lf 3326247) (lf 3326247)))) (node (node (node (lf 2483134469) (lf 3309935) (lf 882806692369694746) (lf 2483134469)) (node (lf 1035927981531652230) (lf 131948911951912) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 182524098199564) (lf 8855419040162426601526) (lf 182524098199564) (lf 182524098199564)) (node (lf 62129454243941) (lf 1103490773510832196) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1187975) (lf 9328607284) (lf 101166210678822) (lf 1187975)) (node (lf 91882494582086001678942224) (lf 1035951066443415592) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 121510330785941) (lf 1035953265466703930) (lf 121510330785941) (lf 121510330785941)) (node (lf 974947) (lf 7305649318299359805448) (lf 974947) (lf 974947))) (node (node (lf 819742003734659206) (lf 1035944471588290644) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 532539) (lf 8486511174787770613804) (lf 532539) (lf 532539)) (node (lf 123159866687700) (lf 1117015860944044104) (lf 123159866687700) (lf 123159866687700)) (node (lf 140204243140798) (lf 6493929530858903093260) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 10671579287) (lf 1008892084880883740) (lf 10671579287) (lf 10671579287)) (node (lf 42336097181701) (lf 1008922871206674484) (lf 42336097181701) (lf 42336097181701)) (node (lf 1843297) (lf 9372063005305799114848) (lf 1843297) (lf 1843297)) (node (lf 3408183) (lf 972878684514615316) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1122439) (lf 3424633) (lf 891813892027105312) (lf 1122439)) (node (lf 90067113590792198824411146) (lf 119852807700520) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7449862223) (lf 1035933474257109050) (lf 7449862223) (lf 7449862223)) (node (lf 66528037642313) (lf 6051162634893771505672) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 2214731789) (lf 123154631229492) (lf 1071957878195994672) (lf 2214731789)) (node (lf 3691421747) (lf 918828887084269612) (lf 3691421747) (lf 3691421747)) (node (lf 103367511432038939215151174) (lf 1116998268757803072) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1728691) (lf 7231916385199915925512) (lf 1728691) (lf 1728691))) (node (node (lf 1261056275651919880) (lf 85765799608348) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 69823216672799) (lf 1035927976698888244) (lf 69823216672799) (lf 69823216672799)) (node (lf 999920078253867162) (lf 9150611993433217990732) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3293449) (lf 792710507210866700) (lf 3293449) (lf 3293449))) (node (node (lf 123708011454623) (lf 1026906483658915868) (lf 123708011454623) (lf 123708011454623)) (node (lf 8412670172895966150788) (lf 1080983764853276724) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1013431976714764448) (lf 1103489669972656136) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3227975) (lf 6051252714582900473878) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1138699) (lf 85771235524636) (lf 7010510435711887654948) (lf 1138699)) (node (lf 96768634470564) (lf 1144019866924613672) (lf 96768634470564) (lf 96768634470564)) (node (lf 16174915729) (lf 981896874993221690) (lf 16174915729) (lf 16174915729)) (node (lf 69826572574799) (lf 8191020976244990836744) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1543675923) (lf 1035927978913873974) (lf 972888582535184458) (lf 1543675923)) (node (lf 101717107957911) (lf 918828887084318764) (lf 101717107957911) (lf 101717107957911)) (node (lf 9076798002144061571270) (lf 8412724209487914467392) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 17114800375) (lf 7969876220142187741192) (lf 17114800375) (lf 17114800375))) (node (node (lf 981870491076804746) (lf 7895981168451274506268) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 1144019320927797406) (lf 105557948629044) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 53332690034775) (lf 9150611997831264501844) (lf 53332690034775) (lf 53332690034775)) (node (lf 3293463) (lf 7969687075554907602964) (lf 3293463) (lf 3293463))) (node (node (lf 11208532131) (lf 8412724189696705167388) (lf 11208532131) (lf 11208532131)) (node (lf 1035945575865442438) (lf 1144046255204073524) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 1603338648727339076) (lf 1103500665894404116) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3473749) (lf 7969741119849947774998) (lf 3473749) (lf 3473749)))))))
set_option maxRecDepth 524288 in
private def p35925 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4a9623280d880e703cc011c023003a01ca951c79501314a86079929f80be01ea03ec9a306b226ca024c04900f94a761f18632a537021490352998fb61d6241ac85110691db605d87ef0ed94a5e1d18426a40b481405d5295852247b2949c0fb251d4a463ee87ef90d61fba947c08d053a03623b5c05701761dac434875900e20014936528d859e0362945c72d0b214a2607d9284a50f14d41ec528580c60a7c06c527f835a020c93f528381f60362940c4d5240d49fe080927d85e6481a93dc0c505b149e6178837ea4ef00dc04c527181ca1154938527581ca116c30c92708edf02ec3b7875d00e11dd63ba80baa4e7131c2a3527184aa10343a4c0570e9149be3b580ba99fb1cb41c2854b19f949b61138230a4cb499405d485190da2144365526b86ae2912934c1a10182034c396868906c61abc1c082d8a40b481411952678e5a0d8a932c7710f9720f43e547ab902a1eaa931c0d7091549861008280a4bf04148f7525d87320cc23f2c7cf0fc9496e0c89190a4b30d044da47958f2a02ea92bc201044149563b680baa3fb0cec05d91fd02d9494e1a08cc0a4a3041403081c5027d493e3ae876684bf0cec12f524d974e0d0463c524b892a15fc2a752498afe36da8f1c06323c5491e24984b0a48b0d1c5b4524384ae1e944315241820e067a3e2c86d0f89459e02f804522cd48fe1668220a47b0a7c11c47a590961e928ebc4930a56475a3a9c7531001478e14f91e2a47712342e152398dd61c5a91bc873101f21b4407518b8b86123438c485f90c2217a3b9c77301752026404882310f11fee43687fa8f4f1e9c8c582bca46b07941cc52338dea160c399523183820dfa8e7c641228d21be438886f239d48be00c8074a45b119c06c51fb88e616e24bbc34112ed47be03081c523dd1ea605d91fb0f5148ae1a08aeca453011c03a52278ba21412912c05f01ea01ea911c1c901b148860fe861b0469487e42c87988ebb21643ae407980be011403c520780b202ec9038136a43b03e42ee81f0a41b03541bf42bf8f52483415f521b808a07ca3b2c86b0ec947ce36591f3104d485e43587a8a40b48143cc520383ca0e6a3cec05b242d1e563b588690ec51d360708273057d1d2e3f280bb0e9a1dd23a2c7950f3a1d143a587590fc6480a3efc76f01751d2605d876b0ede1d143a487590fbe480e9018070a43321643ef521783fa08c290ac3a309ba0fc2909c04722c90b0616080baa423025415e920f8eca483643587aea417023c904c46101b11dee42c877aa40f1dec902c8590edd0b063b982c10f671d2c3d95203800e0faa3bbc8690eed1e2e41e878aa3eb47d43ca520190d21e523c3c86b0f0d1f6e43487daa3ff02ec8fec78723f721ac3b6417d811605f28fcc0c105a547de082813e8efb1df441e879aa3eb21a43ac51f390e2213a8f8c74b0f3947be181813e844f1e7405d874b0ee5088e111801d044d06060458180a3db07f41174181821a06028f5c2bd01761eb4434876aa3d303048f3c0c306fd479603182ab23c707fc11c4849898e04b23a8c751109144ee375873122761c528f0c01f006208828efc04900e901de0748076a3bb03cc16b513f811606021bcc6eb227d0dde1bc80d306ed476e34a873c8f8714b432f919c8eab1d543e151d98dce14dc39142098412082c37051a98af246a28ebc4b323ab200438c87538ea621928e9d1c10eaf1d5c43751d183a2170a8e7c6eb0e65473642e87b590da1ed23abc75710b61c628e5c7050dc60c9439151c9960e0d04573471f8dc61c7a8e3c6eb0e3147168bf8032a3871ff425951c18dee1cca3dec8710f7946fe2e091bd8ff621b440d51bb892612ca8dcc56b0e5146de09a82f690a7214c36547fd90c21ff28dac6ff0e7946ce07c839aa3631fe4406c87110191d3e3a787c105ed46be3fc880590e220128d6c39923570b4416480d8a353078404f819aa34f1bf428c91a5826a13828d1c6cf229546861538268a33f1cbc359886f10e2210a8cec71523371704246c85f10c22072241c483018a1232305c6e50c1546662879197892212c28cac01b005e0f62279c4f909e6045a8c9c109024d45861d69160a3230414093518f998e193c533518d824e00b4112518b90d21eb28c4c0c501aa07aa8c3c06507f61c341fc51858fc2460e41e877ca303032c0688032a2ff080c10286e08a031c34280806508d20fea8bec06508d20fe28bdc6ff0e0616ca8bcc47301b145de08584a8a2eb1b5436d8502a2e711948b8c1bd0b6917162c085c483e703c48b241ed83e603040f647258dc61c928b7c6e30dfe1c8a8b6c5d522d71194245516980be459e0798076a2cb017c03b516385461ab28b0c08f08d210da283c5070dae14028afc5db0e5145762e68728a2b706f40f585cf0e51456628185010e1a455a8a8c08f074e45428abc4630b6f01941d283fa8b6716dc06a85b2a2ab06f42ea84650b71454e02f846307f501d602f80f500e945462218461086d453e23183f8a29b1b448a5c5790e5145261038268a28f1c5c300914590ba20a64368828a2871b448a0c5710e5144fe38b913d8e6244ee42d913990e221ba89bc6ef0a3e1c620bdc11502f544d6332852d0e3544ce378871893a7274c19f834b1389274e4e9834518c144c624d849d006544be10382a5048144b62bf84950a9944ae28a83e5082d) (ReplayFast.packedGroup 6 0x17ac01953918b0215428e1c083010e4dd424991c310214e3e153837aa71b15ac9c5c6e50e514e260eb85c8a70f17ac2f48032a70b148c2598119033e07342e45383893215729c0c6d70ab94a36163928ca6ef1a7434d9376a6ff1a7406c41dd83c6077406c537d859a0e6248ec5e70c19239e473834112394dee0438081087d4de642f8718a6ef120406c53758926154a918c2a724614dce02d87e3243247c43ef800b04614dc6043845910454dbe04480eb01b14db600d8220a6d715e48d480d90112066a9b4c56b0ac54d9e1d283f8906b20d43105365809e02aa1b2c33b06c94d8e0288224a61303e498453618eca1f729afc3a3081a4a661f5929900e14d760de80f92549214e02c84dd10a6461409b47778eee1d8a9adc18b01294d663728224a6af00ec0728255082601c29aac5ed0cdd0d8614683850ee61f241b053538ae6067a021c04301554d462d2849f0ab94d3e0df810d02f14d36384873ca69706fc09f5349893e159c2c9855ca68f041c0db818d02f14d161d292eb89f24baa130c17902fa04542ae41f984da07e4130534385ae035c243533189de050c998914ea683175c39452c78bea4b1a99ec2a326794cfe312862b0dc14cf635d82d8a67703dc0c8804b015604c499cc575266f1b9c394533581120672999c5770e514cc617f830b265f0ec41d786e0a3fb021414991fc8ee30214149833b0ee147d68fa8230a65b1774241532ba5160f62994c46307f54c9e34d873aa64b0a8c39e532388de1002990c3a509de453a98fc061038a036298ec5d503e14c6e384859d0e7d493e9278096a32301448c85319838e04fa98bc6a50e754c561c58374a627006c8b253118bce182a987c1c505420e2c1818374a61b1a3c33952b180c24ac2985c0d709094c262ea81ee82db0cec0d6816ca60f08142f38224a60b0a840e492a6a2f307248bc53038d5a4c062f68674a5ff0e7c1f452fd8d22036297dc4d502814be602a83d8a5ef184c1fd52f5828200bc1fc52f385e208ca978c317061e1b82342c28b0c2e1ac43425179855e45e2977c46f09f20ffa976c5e70ce94bae23783f8a5d315d426652e788c61212972c3a507b14b8e01883daa5c31b8c39452df89ba04da96ec4eb02894b6e1d28400a5b315d439452d788e216da96ac7090e754b4e15782bf88e20362130c289057e0982968c739055e0df2967c0ef089602b2954c3a507b91e9e042826d03f21e9a951c0f903d54a5e0ca8728a5170eac1d486e0a4ff1c242ce873aa4ef01148b2527590421702938c28b048649b2937c12d0aee066a936c0e1007e09cc902526981f21212910c493242b0eec25843218e220c6a18cc3190db20c82908c45f24d11e9e14487a6a40b0204908518d81024a8a438c05b24d921b602d920490d7021c9384869851649d23a2c05d0e89140628085028f33016c3cc425f810a097a430c087252d216622f928a90af0a5c93f485580ba4882429c4572429212e028918c90830194954483f810249da41ec051044101c602b807082db020c0b6422f80b608ba04cc08101310986042826082df020c0b74173810605ca1f6c05d07d90fae02e83ea812b020404a4423810e108a1f4c05d07d10fc602e83f087df01741f74171810605c211ac05b046908c602d82308467016c119413780b204da210c087084110960438424812f020404b409b8102026a131c08504c5109e043842690732184429480790c2201a3e0c8610f811e8e43087a29057218441547f390da1fca3c9c8590f25208e434926e8fdb21a441c47d590d21fb23e9c7d50fa51eee3ea87ba8f0b1f543c2482190462082400c82310011fde41187f68fd7208c3f54837909620da3fac84b0fe91fa642587e8905b212c416474790e21d1a419c87110651f3e3e78840902f1f3c40b47d98f9e1f6240ac815107d204e41e88128f1f20f43c7401590d600523ebc86b0fad1e4643587908d97215c365484f90aa1b2a3a3c84f0d9500563a38014a59b0cec0d6829306c14a5602d9294a47b018c91e51d98e0647628d0c08d2341464e0289192a29f01948a7516d81f245b221bc08f086d02c604480b0815b0224056460d8dca183211cc063047109060318240847b018c11e423b80c608ea11fc063047d09a60468268a29302348a444cd8dce13321fdc06507f504fe030813e828b01840a2414780c2051a055c089015502a604480a8815f0224057414380c2050a0a0c0610281184637286108c1f1b9430744d38dce134a267c6e7099d132e37384ca89a31b9c26847218dc61c82391c6e30e4505ee045817a82f3022c0bc417f811605fa1fec06507f90ffe03283fe87f301941fc52cb8e021c7a8bec3ad22f944be031912e8f4f1e9c13052c9837247de03091f6a58f17cc01952c580c206e409f52c3851a039c1c282bca2e717548b952c18bba07b2932c021005e0fea2c4c58b0b1249941b252bf8bba122a95ec1bd0ba607aa95dc5d303d910060328400a57316e42dd849f0ac547b634787408f9b03e424347c9902a1f323ccc297035a0cec8f683650f3221643e447f18f9e1fc295bc08b03864a9a95ac217228d4ace03181b9060e04fa958c1b901b14abe0ff82248f53007403a47718f52098a05dc771017501de021805f00ed4ab602381f2a557011c8b4407b8182033403d52a981f6118c06c52a781f6)) (q (ReplayFast.packedGroup 6 0x1c82a6ac249048a422aa69c06500c653462f28638a1b3092486c54cfa90a4e52a66c5c12997201440c54c98922531c8d791a6a98b1aeca6254c7823e4f3aa62d1b50dfe0e2c39054c3803a08e2a60c28b10e11d163a28230a97f15b40cf54bd853208c2a5dc577099552e68c083faa96f11c41fd5059a0b2092482b54b581aa03140f854b38d4217b431954b1874e10daa57c70b0e7915662ac913ea95b082411c54ab8a9605ca080c1ab020204daa54c3b50dc1529e1488234831f014c1ed4131831e04c2a51c1b1026d27be2b5842926a1233e37889ef0b3a233ca518c61294b0d1c5bc54a3a91e303a467c6f113de0cfc37688cea943066c9a99463820e44fa312c59d24fe4c6c29a93e12896518c964830f092e1b9c27f84cb22ae189437049ef8dde32941a08bd2919f49fc98d88cf06d61a7c68448cfa4fe1a7c6264887910e046c08f89ee910f266408e8bc090f7233c43d811f110d233e08e811b119d3e867d08fa309b23d92a4fc85d105217faa4ec69529371c1c39d54998dda1c52a4bc497292b1c443705493878212dc3ff8803105a1eec30294918d8e0bbaa47c70b06d61cfa8e6c49f0aba0f8428446c38ca61b0c41686010d7e1b1c38b91cd05dd1b0e3db886305de1b0c38b548d893217542ee855f268e4ecaa45c1bb27ed522610b82ef0f6e1ee441688010c021b1425954878dd61c52a42c5210caa520e1e093aea903211435c547f885e11429dcc60d0c1601549dc547d8bce0994338547b8e2213faa3cc5810a9951de0538280a603023c0469300a8eb0ac435a54739d9242d420390b6a8e320ac423546da8da51be0478019011a00a49768224a8db22cc8fac089011a0a0a45fc11905dd22de8fa8070916722cc45f88b6a3b71c1c8ed546b842a181aa34c08f011615b42b054678e021c82a32c539288522ce1a188b2a8c7125c2ce87090a05518689c8730a8b3023c04692ed011200ac00c9458a8bf2004258545d8112009c00c808b025a0672a2dc68d0d793dee7c38f7b030e3ca281cc567207121fe43f832ca8b30f7422848b3868222caa2bc0890032023401482250505513e044808d0501511e044808d059a0a0245dc089011622ea45fc34d117d4f862b78535273d423622c90898d1220543b9507f9f02061c790507986ba0de281cc08f0116165c2b04ebb8cc21c5a45dc57303ca066a43fd447019202f40478019011a00a43719165047221fc81d8391071a22ec81c88bf112a41e411088b31d76085497688e29d77023475d5079872202349f05039a0760e44a274ebba07241e419d907f1d7609248465079a1123fbc1799078a8ab195c300544f811202341408341069a22da47bc525237522ee45d88f69efb023c0458569289d21fe7be887f11053df61a28f7ca36f1bf48db54538922144c25954518dfa04d4289811d09c246bc259526f8f76200a81dc089004e0064045926f032d40e6044808d01163d0c81c826f2075513e24c8562a89b022400c808d00521ca4a20d35905054d7e22a935ea06b0064014822485ef0bdc7c4c7550e2d3d4e047808d26193d267a494411f1206247a9474f8e9e21d27a4cf492069219e17b87558eaa219aa25c59d0bbd21fe1a0887ea89316042a748bb868222eaa23c027018e04faa22c7530965510e3818722907320e443a4f7d869e22fa7a4cf7d03163d22a20c185030e3caa7aac1891ea91d2e3a583e8a87f0a94103823aa87b0a7ca19543b809e02b2a1ccaa115260ef45415437841a083c3705435810a0a243b9543383fe08eaa18c45507460fc49488426a85f174c2dd542d81f61222a15c0f707220b4aa14c4590746186c1f854278c360fbaa12c255217d508e14b81b50fbd508602580ed04ee02b2a0fc6f30e61507607b941b83760362a0cc0f7282f06f406c541588e20ffaa09c29d04ea50461008268a81f0e3c1ba540d9ec200f47e1486f90de216a8a2d1450e2d500e0309402a80b5014197540b8d6a50263a88862a80b1c0c0dd9404a80f3ccc0a98f1aa80b07c429c83270e45500e0328506a80311c439d53ff89d20ec439d862507f54fe638193f8a7fb152c21053fb80a204b29fcc5390b3a140a9fbc08d054e03629fac2ab04714fce07f81011e394fc6089913ea7df015401953ed8bde4fae38786e0a7d3117430a83eaa7cf06fc0868146a7cb13a423783fe87c311a41f053e383820a9c1ba42db81da02b216ac2db01860b529f0d2970501474e1ae91d2a7bf15e4053819ea7bb4f749ef8a410cae2fca9efc6610ca628ea9eecbfd147e196c5f853db85420dfa9ecd30507354f5e9e785830ff24f5689c872e961f2df41a68b0ea7a726e41a58c54a7a3178c30053cf8922143425953cd9066209a9e5c58324664f262e193c7904221e29e2c7fd10e94f0e2b784caa7831c1439053bf893e157a098c10702f104ae098801b02554ef624c84caa77703bc24443e1875a0fea1ebc3d7003e0f829dcc3a707b14ede38f86d50c194ed62c085c2a76715a424c84cca76310bc9a453af8ff620a42ff86c509614eb624887fb09614eae24c84d0a74715ac37585e7085e15749d1866ea75314b438c53a78e220c729d2c5830a2e170a9d1c6790afa1cba9d0c6db0c1a182c02a83a907b14e7e24b84cca73b0f3c307539b8bce19ba9ccc1e5072d4e5e2b5842f0ab94e5640d85c0a727) (q (ReplayFast.packedGroup 6 0x22844a385150b8e253c2a2894b00ca017c785494b8c9a19644a692911295251e4a080d1019a02fc03288ad223a12142ba84cb092e440a4a0c5150b8e253c4a0893d0a4e151c2e3894f00ca447c74a864d1299250628a863b0b8e253c4528065098e0f3c4a58659223e22b628a85c71159229606880bf0909228628a88a08c7718ec28a805f00ca39ec7e980d1019a02fc7ea84151fa217442e3894f0916193432c894d129624ac94885ba8c77034405f863b080e10342058dfb1fb23f3c7ed85d11bf9228603788a48c7718ec45085c712031c0c29c871e9143017c73f805f1142102474048ad8a66253a450c05f1cfa174402f88ac8c77017c73f863b0b8e23f42a28e7c8c77017c0308e690baa39b40a885d11cf9145602f85bf0c76171c28a88a1115b39f406880bf090a017c6e89298914314542df85c70c76019402f94eb1bc24d8478345158b7e171c31d80d1019a0194031806100be142c29685210a2a49cc4a0894712ae141c73588a10b721c449d9890129d63b3c11688aca9eb1edc3d28258a9e719e403280630c2a18dc4ab866511553c1678c84051e0953ae31d94eaa9e3179430654eb81a202fc24285c729d653be2a394ed8dce3e42a75c05f29d21ca46f484091bc953a601080170aea15e409754e78db61b54282492f925e3b52a71c7eb10c9510e3f78796a4e714b42908515128e2504892c70d11413f9606880bf080e102c88c91270916121421c84430842449274ac0d1019a02fc032911d091624ac2dd870d1d2918ee31d80d1017e01947f29443082a104c9398e4b1bfa443a939c5c700ca49cc71f9360a88714bc0328e4d0b8e447c9b0cf910a8d3f962e380d1017e101c206840b1fca4464723848525334b642a34fe58816171c31d9273081a034405f848508923944394463b81a202fc31d8407081a37ec7e78dfd910a1212210c3a308aa03440668613125616ec2dc84d50a9210841f8463b81a202fc0328dfd1faa121420988851f9518de31d86d50c6d37ee01280170dce1b941ee8dfa9f1b01940308fe502963e32948c70d29a544a6375872ea24710bc3375103893216d2868c38d03e13a662e3854692571c1c4954421a5221082735c709114139762b487289cb7396c7368e59030e39aa72dce5b1cba062474c4e5b8316061472d50cf8026001494c508180de19441f28f0aa0c7178c2ff5055859a0e6a811c06100be408a484c341121140069b080969fdb1c1419287209fd3047c25b492985be24a27d6c4d91fd93be6840824f21593abe12182451dc53a5606880cd00ca01842dd90cf0b7124d67fb8ec1029e4132498c24902b23e6a44bce89029a39ca391cfff029e41522e3c723112e171c38f49298bc64f4437d91f291fb23f44a1852f126123f628c851d126922860328061092e141244bc0d1019a1c0c7d647238e46171c032806300c2141c45088fb11fa409c8658e95064a24a444b4e958b8e23f40309027114223ec06680bf03e2053c8394929849a449a47ec5c7114224a447e88fb00c2033405f81f102b63fa247ec06300c224a480085c711421c8c19292cb0a3223f44a6822d114924a62e388a102a623ee032806100be3c4c74a84d91e11228603085c700ca141c391805f1286418c4508f1311f624a406680bf00be075c0f88eae91f7018402f8e95064a23ec0a88ef9071a3aba450c5c700c2019428388a100de24c2831c06100c6017c8658ed302a64002391c5c720c60184032850700c6440c87c9013217a136439187010e0a251447d822d1141433e24f8504a0c70344066872328863eb637f85ba913f3bbc0a88e8a8b8f171c7d6889ea0473dac8118e7500c2017c816c1491d15408e0308f6b00be3a927b5d023029e05547b550239f0e052c7f04fc7846a1df409b4fc18042005c0964fad81a203342dc86e301a202fc8dc84849f231314394489f913e1b8c06880bf25b2121247fc14f20c5227e29f87030e4214fc381806500c2142436d80630c7223fc7d68021002e04b47e0889f0296053c7c84fc180c2017c74a8fc11d5d23fe7d680cd017e019402f8021002e07c41c68325025a3f1c7848f171df223fa7e3c065113e052c7e38fdb1fa60bcc47fc61911fd227e0328061205a408c206824d113d3f060a48e7e9df3018402f8e9505e63be249dcef12026052c7e048d59276047c46a4fad80c6018402f8021002e3b4c800814b025a3eb2863d123219e431c30a90d0a24744a48908617224544a630c861b2251532e9ea8818a4eb49d439954c58e5e49d693a8878925f090c772492da996469a495c06500c61a5431d45c78a16171c06880bf09165314446c68f0d79221622487288b8f1b8c44885c7111a2212493c5770af20f62446c1d7039e223406880bf1139221606880bf12560744442889da29612122e3c0cd017e07c437f80d100ca018c02f848b29c6171c493806f1d563a8475886190cba24bca69892c8b8f171c41287d31139538e032806300be24d40378eab1d423ac430c865d129a534c4a5489d80c6017ca738eb120ae538c124889ca9cf018c02f94e71d42092c44e8ea2a9cf0954a70889d87121aec1a991b4912322741a38890a9cb3a841258ea2a9c7018c02f90591d615386126825520a1537e13a82d2a9bb20842e354db8ada1ca2a6ccfb71ce609347d34897914204d444b54d78dfe) (ReplayFast.packedGroup 6 0x4a7a782c46b0ab616e2780c5f3085a19ba4b4c9691e0225cc10b89809e03084c10a899892d325644b4821912b507a607b81e903e23ba62b98728928f0a7c11d48ad8a261464452c51f1af5187637685e3293e1c5a068c61b2979005e030861d002e0344452840b081a40a2452c06100be3a4c2048e9681a3251c00b861d01a2101c20688ad114a1ca40308449203d03464a380d1017e121400b806100be187477484491e013ba602f80611ba61ca2748c579033d251e00b861d128e101c9a088ad80c222b4704494780c2017c00b8dd3268124fe2ee88e58dce10863718546802f10840a5801690f715d42684017802e21ec210861d00be052488888e4927b1b44366850891cb24f44728544927b017c3718f051f82101475448e58232034405f88e50a8e125c49e84d091cb1b8c29b85c70afa3ba480d88e48a2b1b948a0401790f6145430e84211d22052c00b84c3128d005e4568025002e0f7447285e529a6406c38e854291cb018c02f8fc111ca18647828ea091cb24fc08f88e49f83017c7828eb09f1b1fec40d85c89e97123c2844e91829210823abc7570e5d250e0fb89429cd717446fec5490b69253e110860e91ab391c394489d831606147a5487b8842052c210814d10f51f4641087d090f7017c6f2861d0842046406680bf02923ab44a7887b03e2176c2ea84d328063c4c26e88d490f7046444e85db09a621ea44ec0d1019a02fc44e494f80be10840a48ead00be37948af80d1017e37f228ac42100be14544a7814b029a3bba4a7c5150c3a018402f8e8b0816404228ac4210232408c02f861d00c214547458e07080e253c80745158842052c28a805f0842052c6ed81192046253e06880bf0bba37f230ece6b084218740a5806500c2253a735ce6b115a3c147484e6b9d2218740328e6b1e0a18ea43dc1e510f53c1606880cd017e3b7e2ee889d913a07aa735c065115a39aa766c4131c7d3a46210861d1d2204647c64e918c3a05542104e6b9c7e104c72648a1848a423a30ec06500be10840308e910c3a019402f88a11e0e378406880bf1cd62274032805f114217747834e6b819a02fc6fdc5dd03d5251638883229143017c0328061029a3a4230ec1491d551086032805f0842187473588a122063f944a28fdb1cf525167f280d1017e122c032806300c2017c22d91171cf23b347478f031bf606cc26e86191d52446476f86bb1f8218dc78289450a6e53ca88cc61904960a2c073937307e2003400994c0a22f3f9402f84051fb63a0228ac06500be1452888d1110bba3aa2888c05f0bba101475845158a2a3baa881c8a10c3a3f949a0501b80ca018c38686389fcb017c01080170dce04b46e84fcba8121aca780ce8f080a3a5a450cfcb08263c0430e80651faa22847edc021002e3e440964fd38e1a142204cc27301313f2e0328e6b1e023f2c030901b1c7e3f4c0a78dfb20d13f4e0328e6b1e021874030901b0bba053c8344f098bca182a780c40d080e39ac780861d080e39ac2068f090bba053c8364f09881a101c73580611f9e3c24787c14f203d3c26450906d1bf737ec3944f0180c2407a77ec7530e353ba603280610db61b542844e6b8c3a39ac2eb89469cff538c20b4e6b81a202fc2428449128d23f636f86d90a11187630e80250042005c47e85710ae615bc1ec8e6b025e39fa74cc6ef0e3139ae0108017025e019402f8e6b1cf610447e54e6b8816100c73c48fd8c3a10842be940301a202fc24284491cd623f473fc06500be39f47e884071f9939ae30e80d1017e53a42424dfb819a02fc0c981ea929f408420a9024928f22b439448498812103c77e461d80be18744248dd10e51212630e8849080e37ec394484980ca01847b881531fa118ee31d910f082a444a31dc411128d187645087288b9b101c206840b2231108631d84210c3a21247358407081639fc4a785cd222d39fe4248e6b0c3a39fa74ac1fd10e139fe203840b0e5222b47214e6b884218744248e6b00ca173473f8e4b0e511e76148879c9cff212420a84210c3a39ac2e680651c9a1ca2735c065223a1054890495390de48e24a7c025002e13242b883d892833c2c2018f029093108430e884912824574032805f1bca37842018dde929b39fc7834943848653024a0c4210c3a2124456915c92571bfc38f48fb8d3e1cf2456c025002e1b9c37283dc9093017c0328f091e26102478b461d884218ec032805f0c3a17447848f17080a212478048a18042005c373812c8c3b108430e8413080e01942e891208c3b108431d85d10c3921262638fc08c3b019401080170c3a2124888461d881a3f04263911a8843108431d85c729dd145677984051dd110864508515084222b4206840b0c3a3f944a6461d80c6187486648ad884214542e3894f00be23ec4a6864d115a3c5247dc0d1019a02fc892894311f616ec495848a8c3b171c4a783e50c3a186c4a187151cd6216c9ea8952927b15d42424421914214542e3894f00be24f42938941084239fe77f84051e29108628a85c7129e24f4293805f12823c4c4508025002e0f6421c805f01a202fc24584431e1e018c02f8ed11e2a108430c894c928314542e3894f127a149c4508025002e25041ee895787b2252e3728884928310342039118914314542e3894f00ca017c4a088a1127a149c74c8f07221e251e209911e9143)))) (q (q (ReplayFast.packedGroup 6 0x5906b208be30afe2f5ab20c5830b022f2ab1fca2d06922832b1ec545099558ee298851f179958e65748349171d58de14e80ed05ad58d6b1a865f0cc228bab1aca3f0cca2e8ab19c6610c9e2fdab18c47322e158be05e80c703e240eab16c51f0a663492b15c0c50b694cd60459334ac53035c06282d6ac4f0edc019562588e61cf2b11c0d70b6958862bf95892259587e0f08398ac3b1b5c25d871ea97317ac2f294b8ac37162c89456198cf6191c35956178c7218d4b0ac47107f1584e8bf8220ac2305942a9560f839a0662b06c811100e469aab5c4972ad5582e4038810ac1319e435e4b3b869a2cea59fc34d167d36262c08d88ac0f086410b8a1eaad714dcab55605853e1af2aefd5df1721580e38785f10dc1580610c8217144957fe2c585811b2557f632c8a6cabf7086450e55f98b16363aafbc215148557d638686e0abe7084c55e500f8e1e403aaf8c569093257be02a805109a157b610c95d8abd7085c70d545fa8be20baaf4c219042e284a4a7c34f129d2d161a68b44abcf08e431e55e5823e12ca58ac3471629578e02a83dcabc30f0c9d74b15869a2c52aefc34915d5577638186e0abb71b343678632abb3084c55055d795c20d444c855d58a52524aad3d5a7105d574e10b8a26aba3160c39755cf86a2266aae6c3511331572e36b873eab9320cc42d55c78a1624aa8e7c5e30dda473aae2c6ed16bd570e2918be6a727184430683d32725570610a8a32ab7f2084adec5830b8156ee387831eab7314fc38f55b78e061c7aadac49f28f556ce401878502c556c637f873aab471bb4ad154a9876652a2ad7c5110a46363a1dac031003e0ed2ad6c0fb05a526061a6897c929f0d344c043b5876a0e9c4a755ab87b2183aad4c04d0155569e40084b6aa4b4ebca9255a5842e4f42ad1c6410e2d56861e19196ab3f1c34319559dab3a0d3c1a08880ab3b21f41a288bc91130d3c444559b8e121b82accc7010c79565e332864d15855286386863ca4b352841a79258ab2b0d144c65593811e44c426584cd074e048c01955918ca619645d14d398a6214cc69c448d8b86123438a4d898b063622a70d59129c14de63759378a68f4d1c2ef5591868e0d04628558f8682323aac6c3472b170d046305589901e4e52aa1c3412a85561e29193850e35561619f8b76ab07560c5bd4b8996e60cfc5c45583867e2e4264cc3411931318e1a08c6298cb0d046325581868e31661a08c5899670d04659557f96e20cfc5c34cf9868e33e2abec5230a4e3502543c6610cbe2a1aabdc11f2af30b7c1775577894200caabac11f23ad33ce1a38cf2aae70cc470d5571805e007c09653858af2217443287fb10424e12ab7c57125c155b61a28994aad71c0c27f5569900220baab3c7070c795596323955110bf217c43a54998c8e5262ab1c65f0e29558633d86472275557e36484b2aabb03e4245555b8ca61ad2aacc34f13e5555e42e871aaaab1794aa65553908a1acaaa8c6f30cf61cbaaa7c0fb05b1553638086329acb16042c18d64aa97128c37051b189264dd48d884b0aa93162c6c85547a75e217295ac65b2569551600f8224aa870d1c63155418a4612daa9fc33f16e954f61658284aa7354e4a9dc341068e3152a9ccb6d067e2e0aa9bc0d303e154d62e49533891a1c6aa98c33f16f954be4378718aa5b0f048cc552b843e183a42fc85f247154a60db80d8aa4f0d3c4df552590ba521a462c0171189548e29085231a8d548642e8714aa07542ca81551f865a0e5a653c341194d54765bc83451339546e37f873eaa331484291850d1a5107be0db81eeaa2b5454a8bc34f068226faa8acb732a270d144cb5511aa1a543e1a0834f137154364c8834516d9542e1a3834f068226caa84cb75068a2662a81d5032a0f0d2c19f8988aa0b0cfc515550393160d145b354e196fe52ae19f8b68a94326341a28b68a84715cca5053ff89da4ffa8e9c6f723a547f60d691fc8ee306b43b8520581c2481230ec6410c394166a709058a7af016ca1148538dea4f5a31dc1b310a50d961498364813300fc04c45cd8b9a18eaa4bc1af295551fe2b5947ea91b15bca4654518dce525aa13c45d284d5076150941ca85f1244a28535b837a50ba01ec03d26b5097e149825eaa0311544304859836a216242ac29510a93c160e18f04a8b315c4a2c54ff83720502312c7090c4953f631f93d0a5a30724968534b821a4d2a984c1bd261120fe06e883e8ab3070c2ac5149854a4522a7dc61b0e8953e623982a901b153de23784e926cd53ce1a38341120953be3238716a9d71c8438f86350c660aac180846f09d24d9c30794e983fe08e2a29c11f28a5515610b9454a97b1b5c38f54a786d652baa4fc645042a4f42a02c29f047d500e016801b04494f560ff823ca7a710dc97653618dba18e294cc6b928121c6a948c38d2809433e1c881e88e8b433c3a2527388e6072439c85b8a06f07f4a534f558b4e4efa4e6d3d3067e0d144e6489d913a3d5481b51258ade1332881c6552205447638785e50c65446688c86470cc22a2a88cca8f0c96352a88bceb11d2e05247405111a206351c3308a88a207198c32f8ac695030f0c1e08a808ab304542ac502383ee0a5c117404381d2010a80dc4990abd403e370928b1fcb17c40194fdb97e6330e1a08cc29df30e948a748a19df209244504fc181e2) (ReplayFast.packedGroup 6 0x3ba434889030bce182c3068279232a5bce24280c101f25bcab45cc772b070d045d2557d94820d1c53e4d7d8afa217a6a9cd532afa35f24a2d2730b7216cc0e389449b0f22b41a3964891e723cc64d4cf18dbe0c6a603c35706b2301a456c8ad19be33c42908d02915b22b4293852319ad354e6a98d870a4236faa69c52718d53bde77b9016804b179c012860c9ae3359c2c58d709def052c77b540d8a4a5a2a9c7d0a929aa3b6a8c0c2e92515319619f8a6a98c7014c0964927924e0d1c19f8b7a924f318c5c848f386822f22448cc65172504262b992e08137042408586e0804b179c3058025005e087c49392e12b06026a315d58b0cc25bea04dc025005e00844818279043e099c132808d0bce1b94315809b05ce1c143708115021644c40cb819d0ae615e4a5a86ad07b23c2204dc32701351dde23386ac8c570cc404dc4670135108e173831a81370094010890304f2504c3358265011a060c372826b0d5a1ddc36b862b22023d8486e90fb01c211541d1809b0872108a3bbc26b0bce240c1328267282609e401286ad01fa00bc0c186e511220ddc11c8f6121ba585c87590bf01c2135425186e10212043ca069015012a0bcc3bb94a291230b9c9f581150222042c18e819703760dea012c9032826087c133808d23020094019805f00c60334a69938f0e021c3c19488f311220ea6b7c90a9049a3b6a012c5e712060234132866b23021a8430586e5004a0f2c1d48423ae32120c8ae97128137108c3ea809aae3715e422857198906121c0609702ae2f0cc418d5711a27e065a8c0c90304f2087c335826704ca179c35680d508e6460430583a9079a5c44b89c56d0ab95c4689f97112e255c5617082df18115c4e06a80c5025a07c40cb5711a27e15cc9fd819c9207179c372867508da182c1d3914b11f3536c21b48f380c243ac85f901505e623cc47c8357120531166238c450c962932b87c33f16f15c362bc8482ade744fcb79570ba8ee1222643c341190d5c261a08c808ee307f43b85707868232f2b37c5812cdd36ee560822d1b755c1604e819aae07077406c809d28455c06253855eadfb167c09e8508ac9b0d5c515558d8e2e48e4b265583ab065634aa186612df933361a08cccab075c04ac186612a0b5414516570196f20cfc5c756ff868229a2b7ec3472df70d0452a56f98496095476456f796a20d745b356f5845a2d3ab79d3fb032d5bc63728ee890bf217c89456ef813a0b2c1404d6d9ada14a42898d28addb14cc5cb56eb8a5614cc58c4b1b8a3e14cc58d56e98e1a18d26b6cd6d0a3a347a98cc505263213fab73c6410ca62fda591c6590ca62c8ab72c331063d5b8e1d283fcad8b5b145fe56e18cb2196c3298a8cadb7162cb6d56df869a28dab1cc2a106f92c4eb1c8b12adbb1c3c31a56db892a4692688c3c31a215b1e08c96c6adb300640969334adaf01bc7605493823e524ab6ac34d17715706ae08ae0ada71bd4270872eada303142de54fda3e653f2688c3c11a215b3e1de865d28d534361e18d0cad9b16843a04d0d878234329bbd3770e755b2e23e847501b15b262bb84cc9b1f147c6c74d698a2e35a2b63c091033d5b1632a8ba4ad871c343708fe58bde3f92a97c34d143d20261e484d089c320242704a13868e0d3450953798dd654ba43ad23326f221d2513ca43069a289ab60c41f0a995afe1a68bc8a46f1604a24923723815af6ab49246ad771a54a4e93050d791f563ea8762ad7316bc39d56b7ac3e0362b5ac50b1002491ab59cb3d069a2f92a30d4611085575608f95d4ad630d345f655d38432574aafdc2172bf5522632b9488a99f1484a6756af96960d345fa53c9a7921ccaafbd5d3069a57daae9d5d315d95ab628695a0ad5715e497056a98bc62142b53c14b201158e61a3963896272c4c5c754cba996170a589c34d16255a963c28824ad4703c40cf5553a90a554ab50c22d0c415a7e8da84732a355a7623585b4857f019415f569b806212a2b4cc53725955a5e1e08b94ac1b4ebc3f3841ca49712542bf960d24955a569978400ad2706640cd9691809604b2b47c2ad29595a36305805504415a2e29785191a255a2629485131a4944f689e8718ad0f14bc68f568581aa1212a75c5e529d55a0e33c857d2b615a0606b82a9269a16d43a0567f8222050ab3ec84d0b8124b649685c0acf71c1c39e560bac1644b2b3ac5312ce959e615a86b4acef128437056758cc20ad494c56738e421c94381853eace30074016812cacdf0eec29091bf248d59b606f876500792136410884ca34f12542bf91a6acd70ee4923566987764662b33c57d0b81599633c873aac1f0594b075663823e23dab30c5e50c1d597e2be854cacbb10f43fa87fea3ab1bc48ea9246acb7466c38c5659803a00c41ec53eb8dca17949f5544989265122aefd6590c9a193c5414b15962a577ab2ccd1b0cca2a8a617c6f10dda30bab2bc6f70e61595629285291a7d35f62988d7caca70b7c37882f4a2b34b248ac48ad915a33aab26c6ed17f55926a8c8ba517d614845e35519aa3214942968b96aa332e742938bbe915b14b466948a5914a546429888ad1ad92296452964d2c9159462c194c8914b22946b3564f8a36345ab26c5110a4e3492b25c3f90c6d592669f850f1b25591e37586f10dda313ab22c53317395626925857f2b11590e37886ef16ad)) (q (ReplayFast.packedGroup 6 0x604638185370e3d603e11b822090eb145c43a580d823a12da41cc5ef07ea18e2399c8390e65602e2b692e0ab6756cc25b580988d610dac03c6df0db2140ac02c3bd30071acca3885feb00332d41ae8c42afff17b431a458d8b1a02eabfec4610d2219ba911c47f24455fee1b483929cff39fc38a57f9886a1572bfbc8630ea25862bfac0552ebd4eee22393baafe7169cb9653ad8a224eb2bf8c61b0c2e43ea176c8290ff6181c17684b48e9f1bdc3a791c0afdf46f425857eda6ba118c27f5209836e022c07c92088edf015c3b757eb841208f2bf4c0f500be072495257e7811a0a9406c57e588aa0e8c1f457e384d2083c33752df83664b7a7b4c155029e3da2bf0c5e70ce15f7e3478670a03715a480d57dd8ff61f9a868c14f1fed033606680bf21a15f6e0728070a0271bd43a7923291ff404c47f8ef0afb3107c33742f585c60bd2bebc49109bd242633c8756918b231400b8908a317148c8c557d58ea251d2a04d4090e2d5f4e0a581491d615f46764861b1dd55116a228714af9f0b3435e53ada38e4eb442e57cd80ca018c030870f2e221b7419157cb8c5e5c921b2c1ad06c95c6e053971aaf930d1ca83409981c2026201ec0df007940b62b3902cae0315b4b8053bd8ad24ef2a7fc10529fd18962b78624a4230a6c908508d810e42321b0c1a706c124c61228930a9d71c04a7557c785960b1406c57c580a6465409457c3a32a318abe0c8290c0d1aae38386ab0e795aeeb5d91daaf7f19e435957bd80a60f62bddc0f924594dfe34d937eaf735ed439e873f072e0e54bdbc2a328315ed61b7836d01b1521e0f3839890df21bca4357b38b024702a9ec09d2a795ec60278053032d5ebe33891490c795eb6044808f08a15eae045808f0ac525362e6894caf5304ec28297470a055e9e9679734860b0c1437057a58dae1b6408b57a38bd20f3430557998ada5e62bd0c15502923a22bcfc6dd0daa0c72bcec62d0dc15e6e0f29352af335c4c2b1935103860362bc6c46109095c463878638ade752d493455ff86822912012d655004956ae2f5821d0c190096b9b86e5004a1ca26d3c0c32a6d36360db913e876b067c0cd810727f50096ad583b51b1a15b42b98da72f1a0094218802f2de5369e308919518c6369ca5880249b4f0354a5a97109ae357fc6b88da6af2f31b4bcac34117355e4e19f8359169d5e4625083b6af1f5a142dc5789af125922bc6c56d2eb60092b3bc7112ced5e2e5df924717b10096012939aaf130d04b9f578786161b82bc2c33f15b15e0e3278d26a05b164c9df4f6b9ed63a948168e74af03070c0cb577f946628bc1dd8a30aefb0d04645577b87f616e428457798d1a19c2aa5c70d2a950dee0dd837b03e15d7e047975eaeef4b3ca4a577588864ee2bb9c34118ad5dc61aa8b64aedf18dcb74917caedb19943268aceae0305dcb805495893e5252b25d6e92c954ae695c8560aed7151ca3d5769853a0a8c33857678bce53c434694130ce10ed61da938aaecb0a7413443b58af215dc2b6975907695d8e0df8140ae57179c306972b2e67015430551f981a647e2ad5c6e51dd21b9499986e50e5215e4ad581e12e661212bacd7452e665d62b46c6dd04065a32b99c69108c24e6aad5c5790dca56ac16690550732179c196830505f64e84370571fae3e14ac1a1973319214c2e061930aaec3070489f55abab564db49fd95ab26da15e42b68d8d032e44fcb42c0c12d094db6016936cab571b94ad58728aebf0e9c019575d874e5d6e2308436ab5715e42b68d8d2eae0ed61da95aaae7f5ccc637852719215cce291973eab5756ac9cd572f869a5cba915c343245556ae2f39733003a00c4ad54cb197c20d0465843b5876a179cbad95ab086e007406b8268aeab5d547c78e7d029e3dcabadc5e70ce219d43489759876a10dababc2cd05095d567568e9302aa3f9a756c14902963ab2ba9c32d20a95d461a18ae487670ecc21b574f86fe0e62a98c31f063607140a0489191220d1ca9849038bce240aba6c4970a895d2e1dd8440ada30304b685749855608eaba3c46f07f55d0e37294da9f8b0d1c5b94d8dae8601347e28d8d044217ac30557458bce4e6c33a82012e653f163728ee9014e02747e297439b1a1842ba0c1750abd3f1613d972090cf1bac43391c69def3bdc7e254d58e1e4b3c3704d4d9a9a193c548526b868629a253fca5314d60d5453f4a5594aa49ac523538fa71e3ae4a6a907cac5b14c4b164c5597060d0462a573f8a5a31a2b9ecbbf2e770d04648573982221b821bdc0c301820deab9bc57927155cd6388954a9b1b36345a057338cea1a4c134572b8bce19d492b860ca59f0b94b954b41809e4b3a592c2ff0dc114865928b410a422cc2b98c4f109ce1b82b97c34116095cb624f9712ae3f5bac6bd538fae3e4e3a6c6cd8d04f21824481c9030ce15cae1738032ae53119424250e1a1c23bec12490c4ae4f3a5c26e8f0a94ab0d641ae8a54ae4b0ab411d57238a5614c468b5721890a119c35e513d8dd644f2b43c4650b751d5e37587569b1b3634b2ac5772715363602780a707b217a43064d718b0636326b2cd651ae135eeb2a96871af55c7e12782431d915c763928705064d5c6677990dd049242fab7dc71109460b9c37040258dca4ccc01256f9adf20cfc1a38a2aadf35bec5164c6598ca29fa012c6e5004a) (q (ReplayFast.packedGroup 6 0x17443908ec70d261a3475b84e30a7d3ade3718308925f53644978e8104923eba759c149201533de0a490029953044c0bc492fb18a092c7384251925e09447a78eb3125e09447a78eb6987332a461c835519ed61de51695e914ed3b1e2e398cf08ca1c7cc2d8537318e16ccb4281c330ed0946497825104a6091c7634eb384963acac6ad76931a71a4c35e58d18e061b5c232917b0b765a140e19820b19f1b8c39498750ade45eac66c34b067e26d2c65d3c5248d631e29d85370b7562be9dc83d6b1330074c5745c792563d4c34798992b6215f42e885c6a607631c2f286950e0e4c0c31958c78bca1a5438398c70c65632624b95f49ef3032405e8089011a0b64140489d913a3de2b6cc0271efa5b62c63c6e5017a3c2444292e6a573032c063808f01164ae2c62c24d04aa3e9ac61ce6f04a239cac60c27104de3e6a981c0cb00561a5493f83f8a0ff08e431a507b8db21b74319505ba60619ca806d05b029e4032817c03724093dde83f8f769e9b3d3481781891f013d3e126825504a641ea786c6191e19398e0c48f4e9cbf398cc608e5f04da3992c60c26f04e23ada9b0c6d926c162fe2dd85670ac562f6047808d0ce93b6626383dc9d6b032c06385b9120216f2731ce631d6a09cc76c58838e0e17b4c4154f5a9ea0bbac5dc031005e0ba2c46c5e53119165621485950ab962e6046808f25d954ae1ea952ab16f0a0c076c0ed0155601632a9804a5ab169c96a58b5a88e22cac59d6e717de191c5f858a783fe5f2ab03d8352dd157ce014808d00320224a2088b2abdb156c8b855eb94722f9410a8ae49c07581caf98b3c93eb380c37286e713ea2862701c6e50dce57b24fac2171659078e371814d02ae05640f18e131c063754198832d06064a841cc41e39f82078c29585330a6205640ab81190dc61b9c6ed833113ea62cc68b49f583c614ac29986e713ea046c5cb49f58dce27620f1c15902ae1b8c37389f51af6046437286e30dce62cc0f18331095e384c6ed8aa7178e35fc95695ea93eb629c4fa41e38dc662cc1988e311c26376c0f18048b1670794bcd80771ba962c602a8225315f00c41ee56b7af8e5adac56c44701de118424358ab83ca177a8f9d1f30bfd512e98d927f28960db41b797bab14f1b8c295811f023a267ac51c44b26c9548e2d793269b6b629cc5186cd0da25fb406c45218dc61b9cb2486e50a4208646bf95231b6962a637286e72551629e36686d1037a06e42814d798a6235e24fac6e30dce2f1c08d89f4b14b27d408f899eb1471b34368806100ca1412c50c5e30dda4ad2bd5c7270da2032cbd585b4b13f1c3c191589d8bda19c2c4dc57525c15a8637d96a0b1331a3cc3986bcb12f606ca0286bcb12b42fc80a82f321d5624e04e8284b123107c9aa588f8dce4ccac46d8350c79622e274917cb1130dcc0a05887a75e5482c42c6e10c7a62061049880b1071a7c31952e3803a4b8ac40c2ab061a08e2058c04b016161fe34f94a6a9d746d4a7595b0af4f5e9c01957b788e65edac3ec69f2b6116c638485b10e7d1d561ae86f10c9e0bd43aa9238aa4b0eec32c9524b0f711cc2359354a1631c1c34f863485eb08b417a492fa16224bc76250b1a16209241229092a163421c12790b0b0f3139ca56587789326082c3ac6e71cb961cead89305236944a62c09128b0e31bbc2bf919c89c3124437a92330b0614342705867a7c215bc29a88f780a6132a2e2c8f7237a1712bbcc6f11d7540ce2f697789e8f619c8198f46b0df041c085855eb0db15dc268519f8c7e19ec379919eb0d71a349aa5869811a0aa4bdd586783163d1a7a2c18b030a3d12685c297046533c636b8cf09833342c62f835d183153ee22e94faa67b0e4499e586581ba01c2c31c46307fd422e845909b21ba090c85f508ba116094412390a8a117422c125907cb0c35ed439f585f877a17fac2ec0f90bbd616e29d871e9eff071cbd085bd06ce52ba7a8cf511e453de67998f7f030e3e3a7a8cf79030e3e0a7a3cf51030a3d1a819c1892065371e6e58dc7158e2b4431f8accb0b32b1c520821914496156109821517e55026a0486b89b97372cc2a8ac50c8e2b0ac2bd85716ba084c57a5857842e085456b58558c82194c5654dcb8c9e196c3308dc09b8f372c6e3864b1b85372e32286571b953d7632e8dc68f1f09247ae41d983b21e3c3d8489f913e056c0a79010b0a74db409350d1b0a6056c86858539d8205447424309847e08ec1848208b0a300b4093584b8bce612ac27d17f26c561362b79336b0975da4953584983820982c23c14f1ee961160a88e68b0870eac1ed5437a86e4682c20c0fb090d60fe3778b98b07b1bc43778c1cb077030406a8486b06f006cc1b4b0b86822c2abd0c1c702893da67b497a11ce560e61898307072560de01783daa30300c401791808fb3052479447698fb21da24e8ca0103ae2742c1ac207054a08e2bf5d7eb047e0444069813eb06708fc0698144b06306e40cc5763821a5d8ac17c0f103e160b60a2814301824c4ac15c469075a1002c14d37307d6609e006801310e134161298e70939f075c0e889ce940b281468281d113ad28160eb81cf1409609622f85c0b047117c3455821885e4da2c0fc5670b2e157a33fc67f0b0a1cbac0ec1050285606e156823eb03307140a258178ff6514ac0ac59508c21572c09c2b10d71) (ReplayFast.packedGroup 6 0x20c0d080d301761dd43e587cf32021a24309823f287e0bc41b28f24b203035406086af257d63fe0068f2507e2184ca1f58fd84ea0b5ac7dc6b105853f1e17882388d0b0194a3680d927ee0a1c15582a11e4a3c8c79381fd1f8e08c43cf87cf0d0963e62388400afff51b4c7c8f2b052a5ffc79258f9851a0a6cc7c429585120a54c7ccf271e7203ec2339284b1ef08e401681428953018c18886e12516044489884a8a86b104c969c3fb074a3cb27e3d46d0c32185c79792d31e71054630982a51e4a0a7c79382ad1e7201641439435102a054434486b11e6d054606b80d30e561cb479a85bb0baa174478f81511e65002e0d8805905e600243ef9207243e003c11a40098012002c7e348b7810a07f44a194c11e42092445b58f5850e0a7c1508f231e5607f41798101846a1df408058f3a2ca3962c78cf1b06263caab9cc10f2e714b461c592d0b1df053c09f8f1ab1af135426e98d6a2a74c547944f7b9ef6454ac76d2131e4163ae02f80f301b163a620585d11e65639e0c18178b1cb069c1468822b1c7021414987dea5270a2c1488f2725263c92c70c4670e7217442dd58dfa65e453a9f7d28b27dd637679498db860e3c6ac6cc1c70281635e0a38f1aa64f116c9938f34b19f06ec0f458c5860e3ca2bffd8352fd30c04794574180b61dd443887f10026109a74ac0851d295c8e1219719849255ce79092291cb1510630d845d2432487c1f5801301a14c9e22a8f31011e5fa271dc617000238ea45bd2131cb10006000800b116d4c26032946d26ba1a648b652c59fc23ca2961c1c5028a04fc275801b1e66102c957c0751cb141fe39c837e9fc306847f08f1f258a04340a28f1d035a3cac1c6929101860dd27f0c1a326963c727bdc01f00e93d8e30d839f08ba0fc20ecd2c3070a069c0ec4d7b9af63d7e29997229e8f14ac2988d769e7f2bec665c34306922d9a627cf471ef5306660c8ccb06aa313a79dcc1906b20d5c60644ed89da13943704e53a0c23a940a98fe09c83054c0ac815b1ec509c61a08afe84df09bc138826d1e7d09be79d826f1fe138e627e86e09c0f04f4388850292fb381c4be811f12e5381e08d811d15c137e62b6974095f70d1c1a6834115f537be37292ae825f5ffc37182cd066204ba6f6c5a1264d04be6f68e390dce0b3c16382cd1bde04bc6fc8e410296381a720c089256211e4a5a412f832204ba6f7cded1c721b9c16696911c2605546fc4ded9bde394c01c86e30dce0b3413583311bda037471b825330ca1d6c3b28095030604ac6fc8e4102b238d275aca77068e28ea718c6e31c6137b637183311bd9394e75a8e529c630cc47184eb584ea1b3c35d8670825f012c0974e53859a1b8cab94e49a2fa19ba722ca3d0682299271dc299049a1daa71cc6e3059a0cc401080271c8a4a3471d81051c0e38e416782cd1c92053c7094e4988f207c2722ce390dca500c70d80391c7604147038021004e00b436686d30dce0b1c13580d5029e04ac7098183283a064418e8e2f1bda08e406e80951c4a1d9c12282f3243e408a71dce39059a1b8c1988df91c7638d4720c2cd0dc60cc40a581551c0e384c0dc921c9bf31b8c1988df89c7738e437182cd066205646fc4e3980360b3c16691652e3137bec628def1c72391c71f840d244a377a71ccdef059a1b8c8ef83311c6638dc2068dda9bdf631436786cd0dc60b1c16686bb1bde0ca471898a922ae007483f4def8d9e1aec6f782770ce137be7af82cd2e320b1ca36884108c663147228ef922fa0fe46f78e411c7638e4a204e45b19e1054166813d261138eec678415058e51b423182cf059a4c7c9844e3984ea633c20a82c70d76631437286e30dce0b3c166826b1c7239249398e529c731b3439e803701ba020402b946d1082068417886e50dce116471d918d01761dd421c87cb0f9e0f5c9738e431c3a38e42e882531c8a48443968eb49c771b4c371829b1c7238ec77c84ef31a30cc49d358cfb18a1b9436786e71c8e0f5c35d84430cdd631637182cd06625ffc2098e36afff0b347af97198dc60cc46ed550b8dc653961948e36a88300c400f9440a6131b8c98483311c0d4c2637186e7029e0cc47098e350bba151a939c3d71ed311ec2a34f5f859e4a7a7acd2a11bd11a1e14a86869e9f1c04763c68d2ffd3ace759909b217e09147794eb39d6609341238eb89d6741f41298ec89ccf5014c1a90329ccb176c9344e6193e2047c4cd478f8f1e399c732824b1cc1399e12682551eb11e3e7af878f1ccd0ea61d497188b73171c3718ec722ba634438f98c50a7e13ac93993090b721af47a7950b244a04ac67bc92f20b23da488b8cf704923aca7b4cf69049a09540a48ffa9ed33da412581491d0d416682c94e51d61542e2e39273318a542cbe48a2ca573047c08e89a09d6f48941284eb59592190c54845b9a4e6171c371915d31a21c7c76387290a7e13ac271872108ca231435d80fb2e5215ac2228eb50b7261ac337930501a63adc95c58c7b18e411c1268e9eb18f094c1238ea0a4e7171c371915d31a21c7c76387290a7e3fb493986bd2f9e03ec1649729088a5f8c33952738dc6457439484650d261aec93985a90ad649a4ba75273a2aa49cc1cc58c58dc64574232980b2d565e3aa6cd4d903ae07444b054d994ea073c4b352b98dba0c8c193500b8b724ae406c4f4f8e3e))))) (q (q (q (ReplayFast.packedGroup 6 0x1c34c5f84fa83a7009c010802301b202d40b7810d1e3a18c47918111021e00bc2c781d310763cc20e9c02f016a074c1618f2f02de043478e8083052a06b43188f2300b6043c08880270042008c06c858f0eea1fc41d1805b004637ac213854909f61b84334877089f71cd427d85bc83a702d40b7810d1e3a020c14a81ad0c623c8c02d802f021e04440138021004603642c787750fe2074c3c580fd1bd63cd471c8f310a96525c19d8f250cd21b8421383a31e5e13f4c7c4e399e3a20ee02d866b0ee31dc4792458f9bd6163c79a845b08ae3cbc79887b1b1f2199c71c458f804637ac1618f2f0b1e1154798458f90761204333868f0dc213ec2dd42c389f263e20e9c02f021e044405a810d1e3a06b404182950c623c8c02d816f0176009c010802308a603642c78f350f621e6c6f580f9254e03d478f8f271cb20e1412482c30d5e074c79784551e6220ec309879d0cd63c9241dc6ad0cce1cd437041d39bd6074a2c7cdeb08b63cbc0e9d33f296d05be01080270046036c91640b5821a3c740d686311e460a5407e8021004e008c79c932301b6036423184651e5e3cd430d872d016a20ecc1140b588ca3cd42308f310a9602d43c5881302de163c0c185bf03a6462478f53239e72043478e81ad0c623c8c02d8083052a63dc27987df24324c8c26a99051e5e3d8ca138f2d23be3964c83c40d1e6d64160179328a647043478e8083052a06b43188f2300b613cc3b98815005e4c8c79a99050c360ff479759058e5a0a54c11532389e600bc9918f2f2f4218c4791861b00b6043478e8083052a06b43b991f105e240dc11a886d1e4a07dcb918f2128263c9a279c10f021a117c22e84591e6a3cbc79884f3305563de01198f70e1a1c3c0a258f78222043c6f585ed0dc14b16087810d005e117c22e8f351e5e13cc8a74631b18a63da314c6290c621b82949cdeb2f3a3ce422e861301063cdc20692c50e910a56143802d25260a5411c590381f25fa607a97359e3e4c860a78e58852b5fa479c93211e5e4a4c07e8027004637ac17882e73206184c313869f0d425e74b9a8111094e3c6c2de8f350c763cc433582951e49640e949828731f700b411d57e9a5260a1c016823905365fa47955321a52663ec99082e7252600bc6f5829b05263ce4792862f0cd25cd4c7c57e9afd24a4ac7dd293050e63de0168238a30b04dc8c297e4af3b189cbce529380423c8c14c8f390046119c9494295852a0a4479157db8e6e19a437057878e761b5433756158e560dfa9f9d5b1065d4cf60da8fe106063caa998c02302814ace14c84dd0c360402943c2a326fe036416c8473291d4a0612497daa45f0b9c088978680bf0abc02f802301e60e2c91782d906fa1a6c06c5211854648b23e7d2291e411a261f186790c6d09b69598f28838f47c481b4023a4223cdc01180e31e3e039479380d501821a243e78f390bba02e635d848a804702e40118f23049a06840e38f2f0c321034c14829727e63caa0e3c0231e4609341368f35017206846f581c71e62021c34487cf1e724fcc79593d7243e4a0478d84ef2c2a00bc9988f28a5030a5c179886d045e184c00792812829071e1d680231e46093406a83e1230e184c0e38f2d0076104c038875924021e7479285ed0cd618d20e3d17d07c2110cb4293e10bda62ba05cc0231e46093406a80c1038e3ce41368f3508b6115c7978f310172104c1f08f2d08861a3424340b9838e3ce405a826d1e6a116c79780b90eb2115c79883ad00e21f3c01a803b1e5a45f422192872d09071e22f8a911e6a071ca0340b9a40202e40118f23267a184c3ce82331e4a63dc78d82f31e5606ecbe558f7838e3cd422b98798cd63cc299ed33d1e6a09b60e381bd04d95f2e0a78f1ea7e706ec0e2826d84da3c7a99ec45707c23cc2103c0e701ca3c7c7e08e5880f70a3cc7d402380f6081c72c98c50045081e03d80d31bd61a243e78f391e520c1c11f98f70c5a61e203dc07b040d4c86bf48f2a840f081c79c86891cb1081e78d80c101a6081c11c97cb05e23cbc94f8e59029e3c7c79481b7037a06ec78e93f31e6a3cacc8192de840f030400e9165040e3964136c14f1e35081e0ff82071e4a4c840608f1f036e06ec78e8f2b1e520cec99e8f251e423c9c13e826d1421640e3bc8781242e1f94c8181f503fe081c7908f2504be09ac136942b1e4d640e11d97cb0c263cbc79b845b081a6402011c0d3047203040115321b2063c6c06080d3264239648b2801d318a08e2990d9031e36034c7949321060e53a2c81c0d332060bc403d8e590d12053c0378f391e3e4c840db81bd03fe50cc9f98f352f96184c79792df09ba116c3c087e507dd640e06080d3047200740ff916526423962acfc1c30e7d4c8679082531e6d484603d8e588f9f3ccca03815b03723c7a344cf370f9e3c7c0dc94070d123ca23e7c15b1e523ccc344ca910cf2034c3e78f230d123c6c1838239047e63dc10584ef2b3d2a4622e845f08b23cbc79a988b1e611f3e30b824d053206843e78f1b03723c7c0718e3b081a104c79793211e591f3e14c81a1029e3c7c0db81bd03763c7479a8f2b01060bcc119886d0f361e7c07287cb0f9e48447934689829e3c7c0dd8f2b037a3cd43968133280e19e402c868900da1d040358a90b20313741f7468983763cac14d81bd1e6a1cb422f81b71e3a) (ReplayFast.packedGroup 6 0x1f94318863b1e4e5c8c0688013026a0fc231dc06b1e3602ec79186311e520bcc795858f00464c52318c22f1e5e11740358f1b03560a5404180590eea1f943b991f101763c8c30d823590da08d4b91801303ee3c9c1f58f2100de4aac72c458f845e3cbc22e80bb1e46186c0358f1b0356020c14a80fd0042009c01182f1021a481c43684dd2e463cd49538f26821b08bc797806b1e3603f401080270046036c06c846508c23cd431d8f30817700b405d810d040e251c793410d8176163c0168631054a0aac14f8f251e563c9c086816c8c6302ecc7d458f845e3cbc0358f1b0042009c011845308ba3ce415697bb06c35fa406c416d845e3cbc0358f1b010606ac07e8295240e136479984dd1e6a01643b987c924aa1e1c0b6833b259a060c1b0838125763c7a05dc165045e01ac78d8021004e008c2c782ad017605ae2298630817701ac11781650b1e0ab40b78f1b0356020c7978059052a03f40108027004602ec8c1816b25be3cd4344c4730c63640c06c458faf4a41ec31986db022d13f698a8f2689f70a841538f271e4a081c1248e9489e701ac78d8021004e008c98280fb1e564a141798f22845f118c00d92af00d63c6c0118deb045e053c78f80f91dbd08be0359406800b01c4002822e80030934000886c884b1df481b42c3804621020d1c29f02d700b47e34111a40e0436178823c816b1e343e487ab0f12487c0fe82f304be08bc15992cc80d70a5407e802f1bd6043408781111e3a020c05a81a300d63ce415182af05520ab47938f2b1e4a3c8c103833b00b663dc0b58f2f05863cd43d88f31292e115c8ff416b816a01ac79c82ad1e4605ac1548f2503fa0a5400d80c305463c9c13182310803186479b4263849263ca0b5c0b500d63ce41568f23021a3c741578f2b05523c9419d81fd052a20ea035c0b502d63c9c14e829f1e4a3c8c131879700d6184c3ce92a109f63962035c2630f2e02d40b58f27053e3c8c02d810d1e3a0a7479281fd0346020c14a84f324aa100479780d1254201ac72c4401816a035c9324263821a3c7405a816b1e4e0a84795829d1e4a0cec14f8f2303fa0a543b8416b816a035c088810f005e00b46f5816b1e46098c7978629080204ec11e426382d63c8c10382631cb21094794810d1e3a043c0888295005a0c1c949823c884b095479b4263816a030c989416bae46081c0d180b501ae043478e8083005e05ac79a845f04c6396418b8f2f25ee081c061894331d90c5e103861b12861f3a131c1a300b6043478e8083052a1f7c90c877323e2008c1318f2f0c360344436801305e20fc426a814484c7068c0868f1d01060a5405a80d70046098c97a8f3709de105479942638ed61dbc30981af80764b4a0b5c02f02d611749758f2e82d7081c00d92af0346016c0868f1d01060a543ef80b501ae00bc011816b1e5e186ca20886d08160bc496e8f32834702d406b80c3021a3c7408882950042009c01180b3016e06bc0d181ad1e6a3c7c79591791f8250741558f391cb23c9c791824904c63cbca7d840b080e63a47998f2d2e5213ac90e844326d23dfa131c0230d0a3cda0b5c4f907f102d601380210046109406c927902d63ce4962810d1e3a068c131816b1e72009c0108023084a036406d86311e46016c04182950ee6205405a868a84c7098c7978425005e4bda05ac10d1e3a068c21282631e5e00bc39592f70c623c8c0868f1d01060a5401380210046109406c80db09fa02d471c8f2a84c705ac79c84fd004e0084011842501b2036c05a8f2b0c623c8c02d810d1e3a020c14a861b08ba03e478f81a30ee621b440a82f12c2a1a2a0b5c4fd004e0084011842501b2036c05a8f2b0c623c8c02d810d1e3a020c088810f052a00bc6f58861245a3cc47f083170b1e1b84334837f1e4a0bc409d81fd252a1e5c90f92170fde1f7c131816b0d110c5e01180b5062e3caa7f0cdeb0046043c08880b51e5648b479888610c264cfc7f08f2ea45b199c18b86e09fc313f401380210046109406c80db016a3cac3188f23021a3c7414a84551fc23cd491681a324f303e478f522d810621b4c1482f125853f8604181af1c7349e44364861804e0084011842501b2036c05a8f2b0c623c8c02d810d1e3a020c088810f052a00bc6f5872b0e6e1ce43708f35035e199c79884570a9602ec3ba88130fe2164426a86898bda109cc7c83a31e5d13f605a8f2b0c6213f479143178e6e0c5c1bf44fdae463ca49878f26884b109405a8f2b0c623c8c0868f1d0222008c0b78f3908c611942308f2f1e6a1594798861b0a9613f472c80e501c63c9c78f838f243a3ccc20586891a6113f67e08f1f01ce4a8479344fb849a3cda212c0b51e56109479483031fc11096230810d1e3a020c14a84530c623c8c02d87750fe2074c798845301060a5402d87750fe24e6c212854b08ca3cd2212c453005e006c2138425074210e41ed8f2c83a7114c238847308da3cbc79a84fb1e6102d63188f2300b6043478e8083052a06b405a816f03a6114c238847308da1dd47978f351e621fc427dc54b10c1074e05a816f021a3c740d686311e46020c088810f052a009c0118deb03a6184c99f8f2f1e6e13f471c8f2509f619ac79a8f3108b6152cba04e39852a07f419d879d10771e5c3b8d21704c513f6011824b049a3c9cc758e5889f719a4335869f0dc2)) (q (ReplayFast.packedGroup 6 0x3cbc0358f1b09b23ccc26a80091e6a02d478e8021004e00140d281b11e3e3cac9ae85d30186035c9ad917106da05dc0f74005821a3c8c1178f2f000a3cac02c82a1054e0abc7938f251e7202140fe861b2e46530202cc4d500b206ac0b58f3880b301ac78d810d1e46044479482f1000a3cac1178f2f09b23ccc0048f35004601a402c84fd12865c6202cc10d1e4602d478e806b1e36016414a802d1d2a21c479281f723424f8c790941304d60e048f58f2680d31354011861b00d104460028f2b045e3cbc0358f1b09b23ccc26a80091e6a008c0888069b1c23ce2002c22f1e5e01ac78d84d5021a3c8c02c829505e6044479c81ab0fbe49543ae921f03a60f941f3806920460014ab94069821a3c8c0358f1b00b203f400d822b002a01a495741d380d63c6c14a80590fbe487c90c810d1e4608bc11a8f2e822304440868f2300123cd405a8f1d045e3cbc14a80210c3605ac436972303474adc793416b845e3cbc0868f230c3619e40048f35016a3c7401080270046021404388e71e4a3cc4235855b01b25b4433695668223043479180091e6a02d478e822f1e5e008c06b8111010a021c7928f310552156c79c85bd0cda186cab388e68223044479380c3021a3c8c0358f1b00b20a5400d87df243e05ac79c82a91e4a098c94a416b845e3cbc14a861b2e4608ca088c10d1e4608bc797806b1e36016414a82a3053a3ce4792861b010a089c81b410d80123cd41178f2f00d63c6c02c82950046043406b82a505560a7c7928f2b1e4e02140d882070eea1fc40b7816b1e3e044426a84d90b6a174c799411182d63c7c7e08e590222184c0358f1b00b2043414f8f27040e0a541528f25010a0aac79581b10fbe48641178f2f320e0fba0b5c06b1e36006c0a792ae8223002479a810d054a3c940428295053e3c9c103806b1e3601641558f2b03621dd43f8816f0ee61f2406b80fd005a008c0b58f1f070a04440d884d50b7a1cac09a836282df02d478e822f1e5e15242ad95011e6105ae08682a51e4a021414a829f1e4e081c0358f1b00b20aac79581b10eea1fc406b80091e6a02d478e822f1e5e05ac26a84d91e66174c0a891711e621524a80416b821a0a7c793820700d63c6c1558f2b03620a947928085052a03f4016811082a311acaf6410d80123cd40358f1b0042009c011935d08ca0d8202fc021004e008c06d92a4801300b40048f2300be0aac7e380091e46017c155806b1e3606cc1178f2f09ba02d478e811502260a5407e802d1bd64b7c3c087e5021a481c0428087001a3c9479883f10c26090433683150dc10436016810c80bf0024791802d1e56017c0a882071e4e0a7c086c10d0c2608ea0a8cf2b02a208bc79780fd00d63c6c02f92df0f021f943bd80091e4606cc26e80b51e3a044c02c8295005a481cc71800d1e4a0fc415286130356090479c831d274e1c2c396894882a308bc79780fd00d63c6c02f92df0f021f943bd80091e4606cc26e8059052a054490398e331fd054605a8f1d022a37ac1038f27053e0c24309810c80bf002479181a31e4e081c178806b1e3606cc117857d016a3c7408a802d047a08e47e98150801301ac78d800905e6074c795400982d63c9c1178f2f00be3ce430d816f00d63c6c0d984dd052a03f40868009240d074e0b58f27045e3cbc02f8f390c3605bc2be802305e23ca41c593f306f905be1178f2f00d63c6c07e829d05423c9479582f3084a4b7a02fc16b1e4e01ac78d81b3045e3cbc26e829501fa008c151816f0356481c02f82f105e63c7ca078f2a8357021404398791e49017e0b58f27054605bc0358f1b036608bc79784dd052a03f4903814f0fb20bc41798e5900be3caa0b5c01b02d64aba0b6c61b2e4602ea0b5c20700d63c6c0d9822f1e5e137414a824901a3100405dd373304e0fc205ac0b501a23ce4010802700460a8c94180d108ce3ce205ac0d11e72119c793820700d63c6c0d58295010601640b68775102e02ec791816b05e63cac17880b501a23ce4011907f1e6a0dfc1178f2f00d63c6c26e81ab005e37ac39585910a92152c798843702e71114394416d80d63c6c05d8f2302d60bcc79582f11e4e02d40688f39045e3cbc011845b20fe3cd20b5cf27016a08bc797806b1e360084013802302d63cac0b68453264e05cc06c416d9e4e05ac795820701a23ce40358f1b0356020c1178f2f052a03f4011920709aa137426c8f3531c23cca0b5c0b5040e034479c80bb1e4601ac78d81ab010608bc7978059052a0084013802302d649543b9885702da1fbc3e484d509ba13647928f351e66074c06c866b1e620e8c21385492da216d439585d306c60e1478f416b80d63c6c0108027004605aa0b9c0f92e6902d610380d11e7202ec791806b02ca5e9478d81ab045e3cbc14a80fd0046035c15782a91e563c94179833b016a05b40b9845b0a923cd435385bd23f6128c91340d181763c8c0358f1b0356020c1178f2f052a186c22e80d10b1e3c9c10383170c62396417984fb1e55163e06880d7045e3cbc05d8f230c3601ac78d81ab01fa008c14e82a11e4a3cac0fe98f506760bcc95984d509b2215479a8f330f2e1e1c735817281a308bc79780bb1e46186c0358f1b0046163c0688207021a3c9c17991531e5503461178f2f08ba02ec791861b00d63c6c0d5808300b20a543b9877523e2) (q (ReplayFast.packedGroup 6 0xe0028023000e02dc001400780423c8c20092251cb20004124828b040e074c79b400380064bec0018061002e115422d8f31000e3cd200bc00100423c8c14592251cb2092410380d0800f11949128e590046482c003840731d2033a003c00100423c8c14592251cb2092410394fb1e723cdc15486191e4a1e743cf92010fca1d641f680072501000e00080211e460a2c9128e590492081c78d8f29016a184c00b8f391e6e51b420681d310d6116c7988f352e6a175408980031e5603348bc400384920bcc685879b2402460c3ac94a300064a02089c5d509aa13648b981511e6615540ce92bc802f02d430992251cb200040108f231e360a2c1248207004653ec22e816d0816005c74a84d509ba3ccc7928f350ba211948b585bb27ee476a05acf1b00020084791828b244a39641248207016a3ce430d845d02da239c09a886c816b3c6c00080211e460a2c9128e590492008c79b84670c321034473886b10d23cc479a97350baa02d4792879d24021d649ab80cf9e5a110c24240b5926e61a2010c0b5054a3c941568f390002081c9128e591e6e0954358802103f23c82010c001016a0ab479c8f370d62489472c8255054a018c00281ff00425fd47968413151a40cc1f08a8b0c2a3cba010c1ff0002489472c80b5054a0ab414380d70192018c0028f3100424d5c796805500660eac33b40bba06601aa05ac0630046482c79880bb016a3cba05dc0630046118c05d40b580c6008c05a8f3508ca02eea3680d8816b018c79b8001244a3964011946d01b2119c79c8615051e21ac794933d03663c6a000cf2700023cda059c0bb0e5101ae221848680d30a74c7e405f853a537a000d2251cb20014011946d0002184c0e3805f1e4604dca1e82271e4200e42318f2f0c2a103479c807108da11cc3ac8f311e6a1f6cbf28f2909ba636cc6b405f800251b401186170c323ce479782a3057d00069128e590002018c791824d11560004032806300c24d8402f870f063e018478d92251cb2008c6f581aa80bf3ca4000805f00ca018c31b80cf00464b441c5837d293a0b6202fd2251cb2018400280232f9a501cc778f291e3e0e4490e4001a44a39640118deb000209341298f231e423ca48f18113219e3c7a000c1a51e7251b49128e59004606bc0358f230c6e0a64034928f01b23c9405982a1010a1e74795879b243e204c05a805f1e36501c0d882f31522000205ad2251cb2104c20a8f2d1e6653dc54893d71e6901ae0d28f3928da489472c800500464a1422981ef1e5e118423297ff1e623cd405a91e31e4207dc09f806a816b489472c83a300b21f843e58087081a008c6f582f102d61d24071806b1e3e0c4c05a81e883df0a7ca3682c2835f51b401181af1e4604dc14f943d1e42089c0fb81ee844f489472c800501c601ac1368f1e83fb082411d41f7a44a3964206803908a60014011935f00e23cc43ac846b0fb63cd41f7990131ba635a0d7c1a51e7251b49128e5900460a64034928f01b23c94059879d24021d640d78f2f08ba074a0d7d2251cb250d49128e59035e01c2034c29928da489472c802301ae114c03481d303df210479741d3881a1d12034d2251cb20014011806b00d21f8c8f892f3027d0696a3681a4838f489472c824d04a63c8ca1e8f208357433cbe541a5804600220d1c005266105be0d48f1e82d706cc0da98f0826f008c9444113829e6372088c03901b6056c0388f1f049e03dc793410da2ae3cb207ec141027e139c2788b248177121c2b8848a816b3cac1c09266816739640718f1f040e3c9c06d80050046035c151829f053a3ce47918f250c2e09343ce879f0fca02cc797840d00b2509c1d1839f09aa3cc479681410886501c2ee8484816739641038f27053e3c8c12682a31e72185c14e8f250f3a1e6c40982a11e5601ac02fc0050046050409f84d509f20bc479a872d10b21e642a4805e80d7038c78f82071e4e008c7948391243a501a034c02301b651b41038f2724223ce442080d91e5e118402c83a31e61017e89f8f1c80b310349f440218046018cbf38f250ebe1ecc3ac87ed00ae51b406c9285055a0aac7938f391e56081c12a86b108b24dc403d835b0d0d002607d9210800b37ac0358f1b045e3cbc05a8f1d02260454002845d08b6115479c8f351e62156c33386e10e6a455478f9225264100160358f1b0042009c01180091e6a016400286891e7100160048f3500b202d478e8021034608bc797810d1e46186c0048f3500b2017c002806b1e360a5401080272e4602ec0d2935d1e3d0166002810d1e4608bc797806b1e360a5402c80b300d23ce430d800b1e560a841538f271e4a5c8c3ce879f0fca50a47b18f3122a23cb2059c0d7000a043479180091e6a08bc797806b1e3603f405982071e4e13cc151829d026e3ce4792877f0c36071a034c005021a3c8c0358f1b052a03f415782a91e563c940d882f325350166002810d1e46002479a80b51e3a01ac78d829501fa156c798808700b201a479c82af1e5606c493e4069816a3c740048f350ab63cc42a48005021a3c8c1178f2f0c3650c202cc0d7000a002479a806b1e3603f405982071e4e13cc09b87790fde05ba002c10d1e46002479a822f1e5e01ac78d802309aa13647998005040e017c79380d70ba213cc151829d0b6a3ce4792861b206e510c0b74005845e) (ReplayFast.packedGroup 6 0x21423afc5a70e93127c9cb474580820f143b480968d530ee4c36468b823e2cb2344c5171d311a1e1ab92328d0b088c93082248cef0d04533466d8682298a31dd26b144918c66668bfc8c5b2ffc1a08cce8bdf31d42e9c3411745164609284c72c4d163e27597a08043179c011861128fe013413c802089fb5ed42d8937e89f71c1c2d086a90e7510961cb83952f6e1cf2200c401084a2a5227ac0532ae20f72279c09104de3fbc139900488bb4cbc1fc4459973e10ae5ca842787862e5a212d43908020eec5444401950250e21f8ce61023a046c5e143ef8d1e529a1f6d81d24be16c409f43e788ae4ff21bec19b00960662085c10b2aed0d8e075804b01550d8699783fc86b728140f69060862f301c60b43158b02532a189cd711b7d0b0e161863f0c922a22161ca8b0caa2b0a15fc6430ca22b12152c5991bf10a76018826905523c0214ac5f5004509b613682951d4609148284295849e090c750426da0923a7c124904684c71bd4ae896d310a621e40a494dc846b20a43da94910c0108ce842824d1d8508c65ed8a3715c6527c5ee422f8d1e1cf2115c69325f908a61e185fe844f0f4443d42078bde0fd431941f98d8212ca0fbc06f1de507be1b5931a83d300bc00f812683a7074c08e811f1339074e4f9811b1789071e0e389ed02362ef20e3c11d023e26520d8c52b1af106be047846b282d06ae505811b17f906960f580f70729068e6c585831b4906060e1969c82df070c89f416d8dae1b7c18e416bae4a19c20a8c1bf0301044e1668394822318fc2f1980280c74e6cc21866e800b018c002410d81f645aa05bc89f1ca502a633c97e080f71c3403d810d193d01ee054870d0e0e1c0436b807b226e217441480cd077202dc65a81130222181a089c07b0dae1c04383870d0152033405b8cb514c2085c5b941118cb6298205bc3cf004a120a03dc07b022202da054d73d00f602dc08986e90a2212448e3885b100a469403d81130a221b5c387870d016e02a40b5870702a21c042be97011bf2051c0b6835d02de18b40d182f30a7a009463790290cbe32e20d1c541026a3ffa0b7c07b0afa05b439680b70e1a05acb80870f0dae37e40a381130a221c042a08135205505b60b5856d0dae157c0b2855d00f6044c28891c710b61ef405b80a902a21b5489e867902da5dbc114965316e505b6288913d0cf2471c42e87c505c60cf412e97e082a3054465a416b822602a403d870d0e1e05ac6bb8da32b5e162cc00937882d7044c05b807b0e1a1b5430583b9275a3594b2791d3192105461a08be482271c340898c9e826f60d4bb740a98e1a1ba4054885d0e2e196c55686e90e32144454f40a9816e01ec05481110152044e386810d86822f32054c70d021a5cf464f87fb01522c1428887fb01a2203c03d8491195632042c592470a9a0ee420f971a81531c3464f80d101523202088c35d05c604d428f8866821b0d3405a40d18a225682067d89d04fe19e4a3a40cd8aee58f205bd88f0e1e307c386807b016e48e442e87fb18661b3461696692296309a05fc6cd0e5102ee579834d16b502de38780b71886196c52640b78e1e1c1c3808c1f004a197c62340a98e1a1c1c36b9821272e05d405440b586862dca054d87b0b7501ee3838bed0e0e5c1a032c6590c0d01860e485ba804710bc33a402181de02a200bc6dd0daa0c6a009c2af283500360958f6a80171ab42368674800f35ec7df400388564d52000c0031e36640c000400583fe4fba001c00101f6068c0018f2f09de3ccc9128e59000203e40ad8f1e80073c9c0038f230516489472c82490346135400287590fb6480400184010462004c1f64003800a1d6479380071e460a2c0d184d5244a39642058f33080213ac0018f34800b0014011813f244a396479380071e4609240d184d50002036c05f80bd000a37ac388800b1e6a13d42758f33081604440388f21007601848bf93ef1e59002e14592251cb20924000845b001606a493c400b8002036c0684007800a008cc62813e8007116c3ed800101b6489472c805707e2003407c816f1045000600380031e5e019400080211e460a2c9128e590492081c02b802308c6002c79b946d01b20aa47928085002e1f7c74a875d0c264d5c08640178016000c797806508c6008ca3680d9055e005a005cf3700163cc40438f3900063cbc231800700020084791828b244a3964124820700ae008c35886170d0a3cac00b908d26e221b41ac87ad00f5005e7958463004606c40da81a71e363cd478f92ef09f245b42ea91db0b75002e0018f2f07c2184c01080031e5e000479c80171e56001c791828b244a3964124820722fa13540058f1b09de13e47998f35036a3cdc20a8e3a80c30014011813f05fe3ca200bc0031e5e0eb4231800700ca489472c800100423c8c124820700464fdc792914f07c2184c05d879d116e3cb4900803b0eb24a042088f3309de622c78d81b31e69001e9128e59000e501c0038f1b08a6000c7978065244a39640118a911e72005c79a84571e62482c1f0814f0d324afc78f401795223ce40038f1b00063cbc91284e92e6a4c24a0a400780063cbc03292251cb200040108f23049200140118deb027e050417884f709de13e47998f3508be115c79c8f311e6e51b41d6920b082a0aa4792929524021d649409357006a3cb4967900f22ad)))) (q (q (ReplayFast.packedGroup 6 0x170435992d38afa5992968c51730e14b368518f13048a432a7d3cfa71ce609147cd52c585625022961c64520c54afe2b38728a57715a49d552b9ad4e3ed2959ce8704863a127fdc2451ff54abec63904f1d62091482b478fa0b2062c3c740ad815a065a952c59323994a6e372915ea52b145c54852938afe1702947c0a705091f463e8838898c7131c6314dc3849e3b4231fc5e30c7e17fa566c1e12e09253e4a795cd15cd05ee24c817a930b26141a78ae8951f2a3c5668dc30cba352a566c6510c8a351a547ca8f158e190c566507b8dba1b6436f86392d1e41ea896c41f22594a2634f94eaa50b625c1168ed4a50708b43288ed4a50315dc269527d8dce026c2608d6ea4f317ac0ff860ca34b0dcc2d844fd89fa5ed49a6511195ca3dde2918ae09c07380caf54f439e863dda7a6c08b2a513d0e7a6818b030a3d0a881d641234a2f627aec6e71a8b229472840f181e20e6a568c34116012b1656896e1222235143328ac495a3440c6a78f5d15a1440e88191110cae2a3a933d4f107b9499639d837ea4770d045cc45578aae11ac1d943658c9e0d928c2c4dd230948b62b784d28f8f44c42684787acee5e9a1b2ccc706822fda0d6c1ad06ca0cec3e3878702e1489e37084a5894e129290fc5730331129625280328b7b1cf42de4aad8a22148c5565217808e089283bd07720e2186c82b5211aa9e035c85849a58bce26943d6520f8e7e004c2ef41f98ff607e2903c44f26c94806be4898aa3ff013411251f1868a0d044cf51d18bea099c33851c58ba2120a8e0c08d29f132a60e08ca886ab030406a848a80fb01f41aa89c8a34b2fb42c58bcca33357e46db4d2b8b0215fc6955175acce4e5a504ca0912de19044b54a098c8a196c50449d793ae45d24bbc34f069a25da8c1c215042e2bb28acc49f0a05455e88497f1217d4556c608000860b4b3c1825153838a06e41cb91f8a26f1cf4bdb873ea19f065c0cf856d2ec1021604282890fbd42c607d848a9a7f1354b1685191a7d42361e195a7045134a6b168d290a5e364a844c50f23325f7420b50858c86178cc2f507f885e4d523a6c6552aa5026604c920f0e99414629191baa0934b3c01985f528a1411e376864f0e2d40de23684369edb39841424e779cee054c7b649f7a57227dc08d8bc8822f04ec08b502da05a196c3328cd8a05b57f453b49d7ae8e539a4d2c6a326a901f603e835586aa275c1ae89a4a057046c08e8b6ca047125c9e150138ff646ea807d8a5023a046c5e34f398a6a3ce49f0500daee22df27b1cf6316e926c6ac896c486ab0d5c1aa89b0a00b19ec3594fef9f2639b412a8f849fd73e4cbe98fea9fc309f47e9d43f04a13f1e17f85049eff2f944cc81d517153d8e19f8b8a9eab127c2d38f550e124d3c2814293852e0a4c8534f3fa39a3cf6275934f277d3ce68168593268d3cdea8e8341069e27122d7c5af28013cd61ae92329e670d748e04f31979e0d046504f2d9e5a3cbe5b7834513253cb61a78341137532261a08c889cff197c73f4db19ae236c2009c0f900253cae28795be857f192415f43ed820a0fb2794c6e731913c9e0de931c9e4b159cc0a4e5381a6394a791c249284921e62b7887886c31b3c1b040b981f602e2790c571017d3c7e13b9636840f1c341034f1d84d63cfa404c575101116562b385949e3717b48584edf859a09fa76cc0c72f553b0e01b986490731c3441c4ead88c24eea751c56927050d8e0c883629d2b1c24a914e6b892e619a730c0ef3145251623989449cb31bd4b6d4e5386da5a0271dc5772b2538e60a68eac9adb1c44b7e479d8f3a35b26f5c5e9297136fe17296029b171964acb43af874a0ebc268479788c61e5a69bcd231a6e160c6964d7981d64d922adc46907c245f427286292c9506062ad81809adf01448e24d67824e04ac02993bc80d711840354d65836a1cb484443618daa1b741b04d17855608fa4a4c5e30c8214444a44d0b8786148cc434ccd8a6254cc8e84387870e54d2648d5470e35310e3a886b2982f178cb56863f2ad208a2592c58324e9188e32e86fd07ca178c1168622961b0d4c8db4b0583c20e6a579c35d2ac10bd637d82f4952b1a54a5348ab826a22aa548d23b1d312a062c09274949b19741e0960c940b1c04aaa94d129e227ce15694e8929320ec8cb49438dde148cb2d493788ca03042dd48b78ad64b82455c35d05c6404a44fc1d70a4a170a43dcf6b25420e6a43cc53b099921c69ec939890d7502c38b4869877a219e037841c90c307a41ed4857823a511242ac5733155214e293922090a3178cb50401388ce004a3c6c78d2785202e3c2880a90830f0cad0883baad217fa40ac651045a4322409c5272a4920162cb95b08fe3617424347efa01a3b9a05cc46701711fb6386850484c309842b047e38fc203642d698608fc316ac98b47d9af3210cc06c87cf8b5237e23e5c69f26a91f26385831b31120c7a3d9c10f05d11ec62958d6e8f5b19d433782a90d591e7ea3086b2822319ec088479d8a66147c2958d128f375034b448d170a3a359a3ccc57509951e5e2ee926889e7014c76c426f89e609bc79e478da2b2177a3c4c5e52be91e0607b81f08eff141408293188efb014c263919502591dee18e831f055607f23bcd0531ffa053c76447718a761c923b7c5e304511096212873e8ed70d04586476985c6) (q (ReplayFast.packedGroup 6 0x1b34347822f2ffa0994911873a9a2b029cb8d819d083e5842686c5ed2f5d31469228c5099bf308c5904cdb868228ba66cc8c50a72512a66ac34116a5308e1a1834115b92c8657e834d16d1213e42786e3022a452c5908c2186825652590c6e322962c164da8933869e2da2427d373158a213a46acc710ca631d2427d4e1022a2354ac1811529c223541a08b9b068a0d041a181150926232456e898d014e452c366884f2b0e2e72427c8c5109d235663b88c518da124c4858b69069a0d3c57e89b5014e452cac386cd18de213e0f29423018203542d198608507029c1414337854e5f8c1d99436822b0cdc2e381148ab34c3469f97de866f0cdc9a345578aae223219bc115066e156442787070d2a52748ed94a706da17b4c35987b22c22c1421b484f918a235442789331a2a34d46868d310c821bb44a48d0b1a4634b474a848109f9213e46a88c51ea62c8442784951a263a5427e82d11119213e1f78c1b05c6347c68d86410bc630bc347884f105a4f4454197cf042a2c62590c3ef0786124c5908d4b1846178c17186fb151e47ca590c3ef0d1e2c8460ec65b0c822a2a590c49307862c8461082e30de247cc68585e11a7619bc93f841f1a4e59740684b218786178c376894923e6342c1718c1f24fe3072582c0312bcd235634783432f9e2c822acc33726be0454347855907ae0f0c46a87070bda61ac8ed9161076638c4c4248d58ab20f0c08a868f11aa337c66d86ed1292190466a8d0b24fe335a46ac33f066d2036462868f111a3d4cbc3866f260a1b54117455999b20cda2abc8c50e1652bc982873a866f04546388c6918da31dc1e194e118d21a3c1f7855723aa301219ac8c5084a0dbcbdc97c7160905a632b8a56822b0cd499f833526e205a419b855902a223541e181151a6634c431f882f100224ac28584b12b42123c69193f90905045646a83c302d20cdc2ac86ff02a20594249892b0a16491c3fc880d0a9e15f4ad8951b0d4a5d840e0802f022a05f41fd850913c3042429f48d5a6620cd60b483370ab20cd463345598dfe1b8cc3e85ed0ab2070c9f886e0866f0ce49a3833726e205a419b8dc702a20f5c69783c3203e442c46a90d31a62352c82282290d7e342c69d8573068a2782885c3c31a6635248229062a1a70f0c31f882d10c64114ad18d34a08b20bc4008493248e053425a4d3d8b7e120a697d331066f31c49b08c6882d305a41d987cb268e0cdc19a937102d20cdc19a848f26620f0c6978d491256142c25887ff105a418c3228a8c9a5f0f0c19a892b0a1612c43ff882d0c7e0d045d049e3805a5a6a19acc71066a31a219bc339066d277eaf095568aaf31a4b9f851124fe31aa19cd88322c21f2a19bd3471b8e05a419b937102d2371c19b86db091e0f5c69789df078641141d993bb0cde34cc19c91150e72442a1d9c6d70766155c98b49dd8da21ca219bc3d718e231a46368c7718e60f0c376894926ae342c635911518de0ecc352927e82d305a419b85ed0f9645849b24337a68e4dcc0b4933d07860cdc69993151a910cde0b4933d07860cdc698863f105e2004495850b232e348c29c8482866f4cf419b865705850cde2498169267a0cd41e183d713ba107c49590450a160cdc92390d30ff219ac406965f2b6127761e183d71256471488a4335878631b463a8c730c7e20bc40095c7248d05a6697872702d21c1c2f6869f0f961cf48b0988482d34d1c697816918d20d149eb89d882d3371c1eb8d3d22c24eac1e1904513ba278c24983c3270605a49ec8335275934f66e383d727560f0c82293bb1a66278e63a8d4f1a9205a437689e31a1615cc69e53bba77627766368d351a621bb468583451a5a15cc4ee53bb87864114249911526ae05a49dd833527b327849ebc57309050cd62f19063066a209a9ddc3c3275a0cfc66d53ada0c60cfc41693ad19be218ca4c4335866a0ccc3a3910b0dda1bec1b58c22a75b22b42b989caa75731c44efc4830ae60d144ef4d2fa5c234ba9b2c6e30dfe1b8434f9599310246d298ac92b0a16491c3ff882d20c6191498a4d2fa68e34bc8b0988326c94e9e6388c77180a31bc3788d0aa7070f0c63b8c7326ae252431f8c6b105e1c24b5a84fea6cb4d949b9cc6926e30d045cb53659b8e0f5c46a933ca6c30f0c63b861d18e54d5e1e18c7718e61bb4685894918de16746354d2fa5c234bc9ab535b8e0e23ea19ccc751a9e352419c86ed0bc647ca9abc7cb1b8e4d6c9ab8c66a6b71f2c6e383d726b623549ab8c68a6bf0cfc66948d5878623529adcdc718e24d5e3948e0f066638f266cc33f19b14d1e633933f86822e5299ecc7126630d045cf511b868a31a288ad11b222a152c8224d2fa5c20f5c39486cf0cde1ce434f8dc71c9e383c72a8e470a9634bc6868d149a8f15ac21798490ac1344668f8d111a8d4c9e46284a52ff200ca333c5670b2e1b6c36a855d0cce4c72991c6e1258f23149635321918a165c81c920f263b165c39d53198786334a69fc5f3301134a669f8d28a62b0b0c54653138a861c249df934b2399213642686b2a61f15ac21793970ac245342538178a613165c2ef52fd8ace165c28585df1eaa5234635851118d14bee34f949a9b1b36340cf52f7871e633a97ac2372db94bceab1865f1f954bbe0828140a5d75ce40a0526fa4de55e21e2c39f07894b7e2be8854a5bb) (ReplayFast.packedGroup 6 0x1d1e92c988f2d160454a708cdf0e8e30841a08ba7172e2e7c5d18b530dd626c41ae88d51a462bcc89d886f172a2e8433c907f173523562858d432c9121be24986eb1a4621bca228b950b020464053979b17391d1e66f94e1022a31c46348c0516d231e446a86f7069e0b7c91c89b510ba216c3a38c6d254e142c288973f18d6164c42a52a79a464ebc63383b9014e51fa3a3c80f09261d1c17685fb07720f0c11a92a718cd21c60f288bb10e22152953c1191a294a36285973f18f2350e96f89529a2b15e468a49638d421a8c06c44698d4252cc23493548c7b18f49aa47c792c60d3c5174337b06e1f1a117c68f066e08ba2cac5170b29269e3278d428ab32d4c1a08c04866f0cdc2ac4933934e0d3c5a94115822a0d144994115822a4a1e61089b4a3b7476c39d4d67b0de359a868c69f21a121462d38850a1a33c041fc98829fbf06e40a24e9fa1a23a7c82681531fbd3a7e8688e9ea26f0e3c89b527d8682295a922c5a30e7d36366c6819ca44f1cfcb18873ca4471344ba69280822b623c08a463f868218fa8c2c32d2405336e21787ca98ef336c52b48d591aa31da07fc1b301fe46120eec1dd01b203bc9a9520f8b461d4ca438d4aa237446c4ec520b8b561d023a9c2d10ea53a568af937c89fb3a5427e47539396352cb664689a98e1d4c344497992f20d3c1a88adc92f326341a68978a413150c72848c5918a49f23e3c8c50f8d470646291c09e9b23147a651f3918a489a252c8c50949476e462920e8f0f23143c35049918a41226b7c8c51add44de4629136860b231418247d9918a1f62009c8c5002521c646288708fc723143f14425918a10922c8c8c50b2106be46281ae821723140854fe5918a3f928eac8c52d8546b646291ac8457231411544fd918a13f28e6c8c52415471646293eea36f2314bfa4009918a00228d5c8c5250d467646296b6a2f32314a6a5131918a4e1a805c8c5201544564629860a2172314b5d50d3918a61ca822c8c530953d5646298689e7f2314be34f25918a5ed271dc8c52f7538c646292089a9f2314bf64d4b918a4dfa69fc8c52f6d34ee462975e9a6b2314bbb4d33918a5b2a698c8c5259d34be46297029a5b23149c94d19918a38ea689c8c52915343e462941899b323149fb4cd5918a4a3263ac8c526dd077646281dc984723149b54afd918a4d72548c8c522f12796462930493bf231495b49db918a4a9a4e5c8c52355036646280d880672314019490b918a44c2402c9e5069e2e922cac57f152110a62cb939682d363344e5834f16fd04564858115301605a461085950852346c40245958b2a242e61081688c7b45f431e4595a9c210a408a856d0b2a127c38485a7293a523cb808df9027e47322cac115085205a42ca88a50a7a15b41eb87291c860d0422c45958ada165439448cf8d1e47b439d86d70daa1c2c2af93e32fbd21463848f3f1ea9209e9c0931c8b2b231481c85970da21b3415293768853165421488b70229201661181688d2b0d045ce46018bc61be4a7e45d3860660622cac4830b2a10a437f8169022a165c81c8567100a336439f948f3032174c68c8d13183604d4300834513b1180668e81e508ce121c0778a83172e0ed432b82171ff1174e34a850b26624cfc81c856719b248ec37f85970e7e0d4ca4795a10ff21ef466a82e3236d16562148169022a1b8c19f834529b6272a214c1692b0605a42e988270b2a05a408a88cf29c210a42be85a7114a0d045ce860106d6529c33c983f0ca61c542468863039a1d441cc82b12ab51806c1e8653233910a6428948f06824dc421486f116a510a61a08b9d0ca61c546108c23014e15ac42e93851052123c362855d0c0210a410890b10509233e4628115104e165c81c94e108fa11d4c3086d7272d209e413937102d1209e413848290a30d04b2448278b2a045434a850b104e343c6a788cf158a348a34ac5670b2e1a52413c11529c216540b48341068a2e9446285672072165c413850b0a22512c42a89da904f2e543f8c65313bd1a5699087f10dae3c922cad33102d304542ca88b702d21654a708a57022a31a46388c6712162da410b88270c8a24ac639869525aa14fa413c90b18de0f0c52b8607104e20bc41988012d5a31ac2d3948f10a230124a4c6c504512146ad8949d0cf22144639490b8d1e20120b4c59518d231c408a8c7529c205a445b8c668c7f0d3457e416982d218fc637852507864ebc40d88450b825a0c359463f87861bfc48585970ace33649908c6b0a16465c3ff882d0c7e61f463945958b2a25245b4834d15fa346c1a789b492930454638859529c231dc6348c671a5a231463483c318ee242c2cb8567293a523c639894918d64c4ca254d2d98de5cfc6288d278cb6295a628c3c31a161afc360945f0bfd165663b8c71022a31d446a8c511a4e1654602836b291e529c2be85970b4e19e4637973f18d61bbc2468715039a218cbea83988b2b15ac634890b0de22da438b834d10ba2bf4414834f0e5226d4053859518de561c362945514ad165646286cd0da2165c2ca847d30c1349e6288c7711aa31a408a8c671a4e523c2cb84829a4f31dc63893a7180a165c3788d230a16215497e4d23abc25482494c52b13bd213e10b86451251045666f8115109e346c6108115109e346c5824d1f883e61aa68dc8c5229604bca2794770d9e))) (q (ReplayFast.packedGroup 6 0x5b4aef8e952b5641243068331002e071407f4e959a4e1b94009852b227a3a52103cd271e12179410383a50d1a44728fdc48108f24c7a28dc6650c9a146c5585199a5fa199466f51918dca179cb7d416ba87e05aa44ed763113945660e694bea0c31a44a584b4d969a0d345fd504984765c94b024ab9970a0cfc5b74945853e09fa41cc23b2e4a51f23abd773170917ae38897a888ff073c4e841d583aa1722103c60b25f218320b4c4bb0dc1001600282070e2605a4693430bab520a02103c00502da25143898d27004a081c1858757121211fc181937d0bce2ae223fcd270dca412436d86dd0daa17ac23f962d227a20e2824cd27183a51b4bd1860b0c1a0f5469894512c5a44f4baa937d30a52ae6306968d26da5144b4281408617081c6938c1d128a1c4c01286e5274235ec3ab812b12125d5418582ff0bce1b82484d18924d11d5e6938713004a001483042079a4e00140b68713004a51b428585470a8a5e8c388906122b244f43ab91910276081c02a9048840f349ca36860b257644c410f8cdf0cca193455c82068eaf51b43ab860b00aa34c448483228eaf1b743ab513d86a60e2cb04913ca2b31b9430890ff89861ca2830c01320c2337a07fc6dd01fd4186332864d202329944b5c34512d5381ea3686110c1a0f5489844a98dba12a26a6ceef1f7e05548304c1da452477c30849459a4e221637288852621242693c97252f9e088241cc32306125c9416486bc8eaf17ac1919725287a1af207fc6d501fd1a662be890889535a343064013a0aa51b4be78013022503fe18f80ff063911fe2f489d682d300940b44477853e0c220b4c1690cca193460e896a86b711fc23b80d8840f19943268abe82db5db46a640ffa4f25d22002cd2728da1c3c78494f10bca01540028839000a1c4c69380251e1253c4103962d0a8a05b402a85e50e1e0bc4c5783d92742465403a83a50252534488e93eb0cf20bf4188835b21ee43fc7778fbf20221d5c20680fe840f00143898d2702da3c24a7880550bca1c3c01286e528da0f3c1e5853d114a585c6988237245247cc9f584a903da47ea002c7131a4e3c24a7880550bca1b94a36820702da3c24a78805528da0f2c69885e50e1e1b94a3693eb2df6001427b96e482db3c24a7880550bca1c3ca36816d0d3220e6bd19617046e48ea34cc6271e1253c402a870f07b24e841d294d127d60c3417e81132d19189e4a58f0882db3c24a7880550bca1b94a36816d040f081cbd1849722f1081e38786e507b24e842a38839040e0fd431384fe82db3c241e7854728da3c24a788055079634c437285e51a6a1c3c70396fb0f0e001497a89450d3205b423f80d8a05b1c2c1b992449d8f0cfc1a38b748aaf51b43478556983b0d2c53c4a099412253a544ca891839349e69389a695730cf455c4a098e26190432d8a09069e28f26c5d1991b453076564864f1b892d1632d864f168a2fba544c6410cb62b3a3e7c49f0f9d06c60d886411e8d269e6c58c1d1b16269c5444e078d2e0fdc319416d827a0da43878e0722b2601c28384a3229a05b4191817f0c5e072c1c886bc9a4f40b4693870f20661a3476397cf22914c165038b4b0126358297ed2df06820d3450852df94560d0c50652cfabf628da95bc0ef2e414a9e34697cea51b0d141a88a10a50f1b9c24c86e0a4771b9c48591789ad335a46bb4a9b9536145c54f51ff86e203628fdd1772ea916ee2dd81c30ac547e64da81d518dd474e4dd858b137940b68e9902ca3cf1c3cb0b971109360e949e151db89020362542c27f23fe0a02541ca850a222a0a8e9c33f068e474a811c12f23f11fb673590228c4f18bc31387ed027a0c44a4a91fa91ef23dc266433d8dd60cf2811c3db204513de36d84f72e2147566b784d0a3a72da432c8b74a31714ac28f8bba8f63147c3d84d958a3e14c46ca513b868232d2733c1c901b1350ea478473294d250e2c189429a4f1c4c5624d258b3a476a662c5932b6931c62b3932098432fd4590c34119892c161a0957519592a4611b9710913b041444e4a5786d2036243ac5830a2e1d5a42bcd310dc11f1625091d48f1b1bac6a18353258a48d23a3c52b10ad1a5612e968a8b3f399c763459b8376479c0f54459892e15bc22c450186a607349be4459a7c214d43c6425d84ba4a1c1a28b0504bb623c12e433d8b02596a12ec4592f121d1ca7084590ab230148e3885b227214041ae86952f665e542b691c710b644e41ae86952f665e548e9857d05c621743e2859b277e5cb40b2834306820cf456e825d059a51dcb77978c8b371a5479a923a8a031d1ca7084590ab230148e3885b22721bc408a8c7118d231bc2808d2506a64de443a97b30afa31ac636856d277e05d452b923127b6196c6288c6728ee2c82280cc6f18d2471c4328821039a462c9da857d0b0631b4635856d277e127c280972c88b315cc99b94e10e8e62d42ac8c051842079422c850b0f3a21542cd859f090246b454897cf06865baa22cd1d30afa215423d854326e2471c42e87fb0fe60d0422c8b95248e2e6c21e841f269130860f2811518e230841a98d25a6fa2c82610cc691842349c9464c2183ca15cc8e3885d0fe61fec23d8c6707861104b6384b6980b04549264af3886a19ba4d8cd370b02162c69248d58ada4efa280c5472696141c28083f507c121be05385790335) (q (ReplayFast.packedGroup 6 0x4c262b39308929320a43fd85ff0d8b1b1425a42ed92920bb268ad1bb248e046468a5319877a4c62629c34118a5316662c8b8699ab47d466a989301b127c61a789eb13e20f944ec4517a63e2eec28b8bbe995332a43704c0396a20d046015393868e256a9c3c0a7076a4a3a9c2d4d920c94e0e94f807700f25a8a3d4c7a90479273608f89cca70308b45c6537f869e25a29bcd5e930ee085456d5377b0264a3a3bfc70d092e14d43bf5371880e3bca981c11d023e26326a7c14527ce6074c1840ad828a4f9cc0e80c1037202b2692c0d71a9d16be2d793fe98a31c246924a8f8a4631424d3c9a7151d3ce62b38f389a5b17a46964ca98db232a22d7c7090b5d3c9e981910a9a1303e479345e98bd23422404c49b10114dbe0c984c50255164625e85908ab70eb42ad4d4f8196353a3ecc49f0fb14dae07398e483b3039c0ec4db581f236d2822d8b920894d96c1d8144a6c30d2c0eb8996a6bf14ac2998cd28a3f147c28894d28a3f147c646535d914a4412654c6df1952607a9abc05307bd4d4e1e083bd18f54d1e0a590289d23027c748533f978a0d0464b4a13942658fa568cad115c20d0c5b64ad1869a2b4267acbcf068e33d268ac3b91a294cc6998958b171d4cc619f94a4a65733fc1a38be49d8f3b1c62e83411715363e2988d8e8883024422042db84f60b6a892c143303a127489251e7828a60640dc83969867479c9958972985b28e42918a32985730ac6198c2c9857148c28b8c2aa22344441a889910a46265a995c34313114c861a7896493030d3c4c0531f8a4614445e64a8d8cb62a3298bc71327b94c560e885c8a4cb11942339264a61b2d741a789ac9b172fa42918bc49b1336246c552f597ca148c5e0507bab0a2e32818c341068e317a79dc341068e3172619c5111865306679d8c189ea31b4c83d4f45af0216d2731cf511e8a398c8184d69ab5e35a294dc6f12b89483e39c920e8347068c2c09548a51b0d341a18b74a4fb49f4531864114c949f632d864f197d2c261a28b089b0b36142918dbc92b30d3c1a68958a48b570c5e1522ba51a25641a6895a961f48ac5874aef95de0d0c1a08ad695df2bbc1a68b4e9e3b07240e285068aaf155c5ba834315cd359606180c1018a07841bf91ac95f72bec78e978515b5117e22f8d64a3cf0d441a28ad8a3ab0d04639430b861609fa654c597195146ce1969398a3332d841a08c0e995332a439f46bb8bca1aea33bc65f0cca19dcb1a511995d20d0c5bc47ed81de56a23bfd3e10fda0fd43bf4d87a63611f47924aa5a48e2f7a4c2c985154a0d444ce4d278e26361a12ec71304b9189e3898626960f076c9be46278cb209722abc341069a2c1a0b6ca21069a28ea002cd27000a1c2c0b686270aae35243265011820a6362703c0d32c4535262f2946d2f46182cb0b82370bd505a6372860902d134261e5860a95475f8497686a5086d2516a1f89448253026c094462b9a1228fa313c0050c4e0dac315469d9546193c6c146278d3a189c3264d1d9e7e521a313cd271a3a05b40028e070c4e3524315c69d0c5535262f2946d0c161c2c21286e526560bf46a44e079a4e1794b99462b8c56381c19f8a2b0cc22de2703ca2d0cc22e3a315c3470c5535460268051033d347634e8d1d0c9935262f294d1074a585a68ed4f11a4d2c2e24b86e528da2c2a51fd633147d05b668e816d000a51b488596349a130d1c6a486610c9e34220b6c16d1a3b193434ec55700090dc61b8869d295d05b669386e528da05b424b8b0b9b7e3c242f5c3cd0bd51aee1e7860a82db05b432f866124f905b6585946d000a349c88583471a3a1aec6a1836b291e16c435585a703de05b49c58a7ba33a15ea35dc6bb0cca29ea68ecd270dca1794b7d946d07a60f2c01995ab23312c2e7848d26954b0d344c24207823e14ac74a416d869a2c2a002c0050c9a00141038aa51a3a15bc69386e528da17949888d512f4605b425d91789aa31794a3693112f46479c11b85ea9a3b349c372946d092e14d4735864d278617941e69178954b001432680051c0e19943308ba31a4e17940028e070cca198468e8d510a56047c3758aa49d2b1c6442e87fb0f6a557c1774aa58e3221743fd860b077212da551caa30c8e2a92722c34114b5381e00296351536197c93e4a3f947a191c51f4207800a081c3264d499a9229ea6b6c0d301820b5a6a4c64714f133763238e44953719dc51f4945928a08ea1b2c3651536191c8084aad81f60b5a1b2c66106c92a6e51f8a8d869e25b2541c0c301ae1222326c64d0e264464546864f1a911936332865f0c9a2b2a536caad15351aee536866119b917ae2f283d52475081e69385e5000a1c4c103860b23be1794306821f0c1656ac2f5870f0dca51b41aa848309160f3c1e580f91a6200cc2a38d7b0f0e026c9759754840f349c00282068bd7118c233911c8a3750b48d98488840f120c2f2860b002f110cb954005800a613400b416d80360f5470397a30dca51b430586db0daa475207fc5eb024d005e00291990e26349c012847b040e05b4aef8e9527421b94a368481002e1af402f921326224b5cbe2822b25364d046b680ff0a35017e7b68610802f001424091991a4e11ec103816d2bbe3a5435d801700be5f8228dc3311a9903feaef851b15061444bc14017800a11e4a36919919aa1c4c693847b040e) (ReplayFast.packedGroup 6 0x53567118e27048a37a2a69c2af0731533ec5d94a88ac3022c0478560a84704ac4d3909b1f8643cc443897d042a1002831ca090e2a2174584894e967b4bd41a6942316792c2641490630c0e25a41a88b089447288c1a68a3ca99724741eb54c78682147a9dec04f05093df63728f7d09324ef46df85ea8ef704ec3bd54c1867e2e029d5c6b3087a4a9633c97d8a0c362e43089191273d3cf62f3867520c25f82662c7110ace4a9479e8cc49403148c1a78a00a73f0f541e693aa98eb15dc00d81251b191f163e280330dbe0fd42844423837a31d207fc497273e23dc0f480fe8633108cc6c8318a973169ca4752a58ace4a92182c30526f952de1b594a71a8640b468e9346884b0dac3858424a96760ec0bc54a5823e323a3e7c7cf2a7a15b46d087d91e7e099413f4b0386822c0a552caa51789528e56f834316d55276571834316e1526e9a19184a9332efc5d78b9d07765e2a05ac0b515c950e6431875110ba1fcca1c54978682270aa48c34118f5268e1a78341134552364c38345169d522e4ad9487868a28aa079c0f3050951f69629475850a09fc03b9461b06a0942a2fc34112bd512e1a78966a1b714b45ad497ba88225ea84cc5dd20c930ce84c8eef049e436a4bbc977186503c6078929ea88b2f148dd8bde93032604aeb5443a882263c1a6897aa8830d441a78adea87b0dcc9cd4261885e448c2b587ad08e603541305439887a1acca1bc41f0cf24e6a690c5330a563482a1ac527248d50a62958d22a84f16046665169826e2b12769ceb322d2422a119c23304a6091c76954258d1a40ccc35983522c218da569c65b0ca62b4a09cc70b0271508e2918b2ca83b278c104541b8bda1a7cb744373b1724d1a09cc37302720c8aa0cc0c12c55505e1f094b70ce5505699485cca81f119c232874085e70bcc77d4a99a68e1d02049c96f1532024c512540d91423b3c1218ee08c7b17b431e540b9e36372a9a3c6a70d4a0362533ca6714b6298c530934714b15026c1a8ffea80f50141cc53ff9036211496e42db809a0b6a355c36d0d550bde37882e305ed49e606182c7054e0c2c22682808aab1c1c34f85550f9527b6383869f0f964bec39e846b06de16d22aac5550e5127ae93c89eb092a27b29fed819028a06e49be5279892612444fc504f892a5aa27fcd27904792b068278ff9029e3b12536ca6d15822acc2868aa6a7f303ec24253f79f8640540a58ef2a7e70dbc0bc53f19a560e62426c84d0b91394e7299410a58f1a7cc4e92fb2cf60994963535da95211429a8c135203d34466ab8d1088db11b439d4a038cea19bc3539410863b1c2c18e98d90e7d0e9e55183a725d908be406822f14061b54bef52d7827e2122963c5a306e946862a38d7b2ea91d0e13491a101a6035c35385bd0e85452633886730be610da88bc17d0382567a085c0330216041428150c38b5a37e2218c43120bf1a94337505d82923a3a7b2c14f1ec93e668aa8f989d831cd4c04866e9a8f15049ae422b845619c2015c02b07ba5eb2579cec1011a4b1c57980328aab155439d4d0388e61eb2501c88d2eca00c4bad422f8d1e08bc39d44298b2e10a46a395ca93ab340c4ea81d71405275668189d4a0330a9406c4fc98bda19c48a486349d4b053c80c4e5f87c24b5c3374d7f893a05fa120c0d7048109be137814b1cbd212642491169ae33bec83381551f91315e9a5858f203530e6a3484a50abd185e752905f20b9128625095dc8c2b185c30a90c2853b17cc14e8dae980f030c06286ac862f30e418b835d180e315a0d1c1a31ae1357ec5b827e9aaf355c6af8d7ea68f194c54752498cea0aa43374d5f87760f046af4d57877a0f046ab4d0383a2073c681505f880e417a7f5c7090d4a5ae26d4d2491b5136f60ad90649b6362f43c34daf885a19d26d0c43326a136767799065029e40520d1c1a31b5e15fc6ce4d71834636f2189cd71062636c42bf8da09fb311ac39d4e5bac8e1c5a6bbcac51cb535766bb83bb1ab92ca61de83c1165135561de83c11aa93c4698093ee9cb7151c6bd91049b273f649a38f14929b364c72d4723926a091439149418a963c42424cfeb02aa611a2e6c94d0b9a21244a053ef8bda1f123c7c78f125d4fb627686388f8b552c3e28032a7d717b479453e99cde090c7384b31add614a459853db805e0f72787d06d1e1e3c0a867c2ab061114be299852f15813d0e86783989cc715dc2bc83d6826f1a34c358137206534363468d0c9b273d0c1228e6285e73a5c1798ed49a5334a4b168d92a1fb42ec0a98ffc9daf3b5c30b861921f93b5e85b8615218134de69b8ecf0c2a3b5a9ecc4670c6d42be222866ea123002c33842a9855209a2760c6710ce6023c9634eafa47a4fd41cc4dc39b863abc76082492121370e8578dc321054ae602983dca547428c872824f1e253c36786824925713c367d5814b1ffd35068af92a2888b1114bc64d378c2e3c32695c0c301a607aa4d8c9b11a6e34ac6a049418b9a25029ebc4650bbd4f0e2379366a68703ec9a14d938a5e14746c953bf879e120a419d8192f421cfa3fcc8330ff1483606b920ca77759f435c53adae920c7a969d1892ab9058e2e496a502c51d363a692d3299d42261dd83e5211131c63858c70a75744c46989450a74f572438b531f8e164c727f2d3ed1fca45e2675c115174d339e67383c319d5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14ac08f83411d2a085c52c496b92a609b4c2689292a1d254e136891d12870d041a789c091ab2a249538ad312f109b646a826d123a2fd45dc8a430cb6623c4948bc891ab09b4466c9a1068a2df23c6c96b24f909b613680b1123a1c4c3c686410cb64f74409d7cf0d1a28f23c6c78d016209b446a8813311e2ebc466923910ba203c5d48b6b12862eac3e78bad289216041998952902702c43c68a0904da2354c47923910c61d444c79813247221744318751131e58643fd87f304fe0a14048843f083e5efc4099355287d204e4098a8f087e62445e14813977e2f9c06885ed2dd22f323c6ca09016209b446a8813309a1e32409c0b104da235450486eb14622ed47748a1f142d1e363758ee9142e204c3c6850b1a4628cc50fd2c51433480c91a8285060201dca6a4a179dd21b3c91c88630ea21c4c8c282c5142a19c48488679019e0de45b0835d16f128562b981e504ee066c91891b2941302c413688d50efe511cc478a0917522ebc4a1852317561f3c19e8bac941302c413688d5311e1dfc91c88651042218c3f4885d0fe620a43758a09151e105c5cb4a09a8522efa503c32d07351dfe76f82cd0efe48d4153836908f233524f4cb7713070d144cd48d591aa260cc3a951513d22654500c531067927a61a2942716e1263e5f48a8f1789260ec2688d5895e1baca14950c902750a45e244af931e0d145b5426d81622474136871314764f7432797cf0d1a2fba136c0b1102609b43739333095d21a69aa84b78122107c21f426d923a2ec491c88630fd22f0413692f514762e7c1dd886684db12bc48e8bb1178248e4431875110ba1fec3f9826d17e23ba43678b9f07764eaa136c1e5123a2ec45e08a3b059a5d5c9be905500ee0f5c5cf852b06060c041dd806f04da417425b4813902648e443187510162247451d8be5095e21a45f886b9056251d2434cb5d2472216c89c8713059a3b7c4ac83532462254cbd992330afa2f6c46a8bce902702c448e86eb095e1dfc5f8947d14751dfe0f287132ea512be48e950881632c3c0588427b11e25da20bd085082d02c6058800524722174257891d084e0d343bf8005069a48e442e88290682085c3038b0107862bfa213c0052472217441486eb1306109c4098a3110d228ca409c005247221741a1882928d62db41e194a2884f260c002923910ba109c4094983800a1bac56f942915c112be48e8556846317b494e40b1923a02c4257823092f337243308ac8895f1c4c2f6916884e32c8c5108661168d08c625780b10c2624742ab8231144e48e442e886310ca1fcc3f4882104e20d345188a39082e28ba138d23910ca208443187e910ba1fcc3098a1f142e105c50a4231923a155c118918304e20d341a18b7c84e32be459586f10e2e2174be083bd164d08c648e82310dce09c41a6897906a24ccc4c749798aae48e442e88290dce5b3c999897892f761d4a12427192f609c456f497b923a02c4257855724722174432882110c61fa43f9861312f6097420bc52d0b820ef42c08583087a50c420b497ba47221744148e030c0e0ef458f4231895e24741188a27247205b442e877f069a28c451c8a8f146508c6257891d04625abc4bd96bf2daa2a3cb58497b96862cac5478b32884f08542134973856a1ae24a4c11f046921a668583c31c06181a257c4af123a21a4c47922a90d3289c409d23910ba48ac2b9816d0efe0d345198a312bc20f0c4a481e30e511dfe4148a17141a2864176c3c305d912be48e84af0e265abc8c1877e884f20a41a684270c0d12be0588231311e12bc48e8713129e08543bfc32d213512bec479239123a12bc43187e912f61dfc285886912f11dfe48e8713065a25e43bf8b1b077a01bc87791df1ddd12be91c885b0f7a1c4c5738af505be253c0f2877f065a2cd458683968463247491c885d105208c4946834d28d6109e21396971751109eb678426846348e442e91c9105212bc1188b170a4e520a257cae11632085c594860684630f0c4098607042e2b72058c91d095e02c4c478a0881634bf448e8a07016212bc373891d14021ca491c885d105215dc2b489e9130648e442e882912e608c4a138ae494031b9c5008728940f5abc8c191cf169928062bb894e93d30d34a4f95ce9307085c1a791cf130521c629685c08163247443880b115922b3c52195d3239d02c648e88710e260cb44f480b12306426a058cbf51696281c982811b04263e740588f5690e312bc5008713065a48ac0f288712732480c29a981925423672500c713123a0cb44f48a01247221745849443077a25e2500c91d0e260cb44a789e9a732480c95087159a2e3aca257c91d095e2d140b68641144512bea119647123a1c548a28b3d095e380c4f48523185a0d3450c44af8c0e4f449228d85247221741a68235095e2cba4f4ce03042a085c7bb47158e2a4bf24acc32d07291c5648e8715280a532c389832d29b91c5648e94230e261c54459c32d1aed1c5648e94230e2a1c4c4ac8399116635944c0d20d090925660f0929f065a151c619471594121c5459e898112b230b24c0d111130262845004715ac8e1c5442e882920c6253c4c083c3288225a49e889e89abb281c1a78bf49aab35546ae5423a9962474389832d2846480ca0289a724062474a6ed0f308024a8475954238e262474a65832d28450aae11f82ab0729) (ReplayFast.packedGroup 6 0x23561e184b48ccf1b9c24c86671951220e2f69178854f010ca81422b81a60a9c115486993fe0d3c5f248618a565bb2406d34907c23312266c5d50731132e26688f710c2132a3f8d72f0169128637184a08f9f15b461c413985ce04e2218c5f308611e362f98dae8e2b022c8ed459182461642355c0bd1a39117e14d845e88ff0e0423f45618ac24c9a28dc6e31eb909b606b89a4845f1bd459241c78306071a068c5691ace4eca058c4071c85010e058822f1a8609b448e80cf0086034428d82cb294e0a8ca4786ab0912350c45d902d1a5d1aae2b685ad2db246aa28dd4a705462ab223bc477064509b6058891d019e010c117836b2c3e350c0689235091108be058826d045e146c1b7946d001118b61968334845f247405880cf008608bca27826d0a361ce439b953d08ce445228dc0b1045e09b428d836d06de51b479f89db08c25e1a28dc91d0162033c021822f04da1c4ca27953d050a3c94316846b0cde1b3c28d462d8e261cec366851ba52e281a1b8c6d72e250ce68b28eb284db08bc38980b1123a033c021895905960344136946d268e076ca8f426d92b20b2c1b8873d0e821b54337846b091108be48e80b1019e010c11780d10e261a7c353862d0e261a9c4ac82d703c2547a117c22f01a2247405880cf00861c4c136836d065a0ce428d462d865a146e97e8d170e2a4774845442380365d82136c9590e7a4d343a08d6d2c521b3477485b4845f02c448e80cf00860344389949b065a08bc2d5851a845f08bc05892d530321c4c196891d019e010c068949b0ada4bec39d8d170dae426c85f9109202a441c2ae8e03305643ecbf884dd1b362ac4b3a8b36845f1c4c058891d019e4b544ac873d0e821c1ca02832d2f42625457740e983c2281a068c0910161033e38980050122371ca05869f0bda60d43384091901a223434782cd05920b448e6836f0e7a47b436685ad045d010e05880430122033c12d948f0afa28e4666895a819f09b404880b10086529c33c81ef04b6033a048c0b10086529c04880d1042e0d048e7834f0d3e270a068c0b104da010ca5380d10cf203a4a8a8fcb0a621c6a074d48f0afa2fa4666899c81a302440588043294e19e46a1836b04da25dc81681ef019e085c1a091cf069e270c44186ab0c59033e3c686ef1e5d0246058804312ee24744a1948f0afa238c4cc8ccd296e2f92021c3690086268c058897704da03442118043042e1bc438b91cf228e217443185e10f6a263cbe08751068255e41dc834f1e6e04644e192bb0d3e033cb0389ec808702c44bb826d0f9e03a48e893f50086590ca0d929a80871c5c42e88630fe612bc3a88f370d720ac413f82850122010c21f98911fa51f3e3e786e911f64a6a3e7c71710c61d4479b86b30d7219e4158873d04fe0a1438380431fa503461b4842301a21f3c38b885d309a263a3e7c6f113451e3638b886318863cda3bfc345130d034605884230efe25dcc2680e9263603423bfc0b1084649fcc2680d1ac861c5c42e87fb2a1a3cbc06884ae86e351b41b8462d9a3a0362074c36f0d3e1a94a36981b1e4a3cfc12880e90509108e48e8417928654221b8c7410b42168c79f895884db25dc058975704da0daca478d4306e2108c9be426d84da0da612d948a85c30d144ad426d882e25da12dc34f28bd06c616f82e1148902c648e80b104b60da446a826d0ca6196c31681b1153518b612d826d0ca602c479b891d0cb61904be7868d0f1909b648e80b104b623541b4826d12a606c4336866124a506c6002871300260b34be7988f12b21a340d8913c882f0b3476f9757306a010c128436984b6001413680b1123a1c4c1b4841712a6194c54643699dd20da4a9e91850da21b343678dc7058a2854234896b0cea458421b8639006248f220bd7cf0d1a269a12dc25b082e09b4316877f311e5df41a08cbd151e326a316c41704b609b40588713309a1dfc77483690c5a0d046458a6b1936085c3f881e30d850da677486cf03ca0b3476f937d230a5ff4132836919a91dfe12d826d096f0d3c1a089c8882f096c136891d1641096e20b988f0162096c3bf826d123a1f3c25b94910682252453344b7923a48e4431875110ba1fcc37582ed06824cfc53386b30d724ad433c82b10bc20a1425b866e8f9f02c43bf826d123a1f3c1a08c828f9f48e4431875110ba1fcc92986b30d7219e433d82b1068232fc434828484b7613413687cf082e02c412d949112920d0452c4949a472217410b894884b73ba40f2923910c61e9442e82ed136a0ac41a08a5b042e08d412d81551c2126d67748713230a286472247cf882e09b4058891d1dd254f436887cf058a25ac1a086eb160a324a4b5c8bb0ae6605480c47cf9dd21c4c8c28a190cd91dfe20b988f016209b420b877f12d61c4c4da87cf136e5244291833d14030d0463f49b7a472217417683411402323a3e7cedf04ca54f4a2394db0f9e1b3c45285412ffa38d406c832d06d22c1a4dac0b104da105c3bf896b2e1248e442e82ed2e7525ae20b988f01625d5c03b841704da1dfca2382cd123a1c4c7a3913b067a19b44b58341195925ae3e794db0a823794715824f1c41105e4b5826d123a250c91c88651042218c3f4885d0fe620a41a783412a2a26dc20b89b4931f25e4a8782ed90520bb24bcc341069e26da4b5c26d12a625acc2686eb2922)) (q (ReplayFast.packedGroup 6 0x1f6958839900fa29fc7a4939312c101f603e8c8a9a03118498894b10bce62bc670c56927153356b7f8a40998b331466a8f0b04963b3a66ac25504924322662d0e31dc209348564ca9a6fa0cc2645d0e11916095412690aa99173b741258eca98eb47b4347846b26221af4a5885ad2089310e91491df0c1d31068ea8ba096230ab4184979d05fa3d424e8ca1730ee2e2c1098b1088ff274423f81d11a0130e694f80750182006c09f4c3389de050a596cb2d2bb22f0252cca59068228c2603ceed177f3bc42a58e9a957736b4620822d157522864508d891b312ea610082692826634a5a1cb43080a104c7554b9f8caa0ef435994710c0d09b6976826d2821098e28685830922098a5becc1106822d8a57bcaf7069a2d8a5a7c27504452c5e42e885b101e44e44a4408581c2021204dc09b27f5278e4f1917e914336246d444d9962e22845a78243281a13647434b4f9d7e136474248a19142093c1248fac969b06ec0de951a8d5b52d460395370d5924c60ac893102a63d9a16cc0d305b12d1ebaa8e41168e38e40ab8e82968f3904c228e6c968b428c872824321952a7e2898519153d2c5e58b84d91fe23fec74442d981820b6253fca5514fd299e0a1967f003600bc5334b43a0d210347544b3d81ae49ea59ad4192e510b3e03b929f059e0a12592cef71cee05640a68e8c8f031e040698b24966724bc5978b33029a0564744824b1d0d2cce7868ed104963b8a597cd93029a056474b4b2bb06a501413e4b2980364f6a565d4a9086d0afe5658663057e19746e04acb857e0b0c5654b2581ee0b62591d4bd099d03ce03b80f3253d2c86b4281792d0e15923c7d4b52ab901f63c7807c9637242c2674b17a81a423a586cd17303646d2584c0b921a50c66385836b0632523a22dd0b708b642f2583c6c12fdd06960d28396960b56ac019821f1a591dee3888d310ef600ca580c6db2a56242a57cc581237e46ea08bc2e7022d2bd6324900495cb08443084ae38bce4242570d1af23752b7e37993c895bb126437395f12c252b4e2f3912293f716044fd436186c25b8c30549fb8b824f1caa841ffacd64c420b5c1ff02d5073e0e789fa955b08ec4f181fc87970f2c1e98d30943f1c3c50f4a6992de0d1453445b585720acc5744215a59e57ec10a8ae2800300048aa82731f6110b627392f0875f07a41d7431d805a0b9418e43c99a8616d4a4743b78bda0fd421683c9076d2a361e08ba8951314a47f44a67a5d20f6c26749c7a3e22dec1a789c68ed71dac575834316f51dae1a6876a945f17b414e961693af17cc4eb4a27a72e448c0119821126e070c8e049b5a72e10bc4da4a238a625912510c42f2491287eadd81052a612866c35917d1a19285e2fb9378942b099c2b041178946045a504c0a318e927fe0ef97fa93b70f041de8ce28457120411591fa8057006401549c58dbe1e1a12ec0a10af203a42fb825d0cb2542c39441378bda04da138d3dd069a09c24e1c6e7268126de1329476936b340c337428385064a3c132954e934b40c483d45618ada5c042b044b7893e45d2074c4b701d1268e2a38d7b1c69265636b981488db242c99141af835e11b24c7c579289a468c8a680a727be066c0838995131e0e624cad76122461ce49cb447188de11c43a0498f817e1cfc39e81c30546276a4c0c8b31add254e04d969292871c4ca8f40b18162392a074c0a101d21c4c8a5827b865a38da074c0a1311e03a4050988f04f522ce018954481d303a42fb8713116509ee38980a1008617dc47181e50ae60cb41da827b240503a62fb80e911c60b3444640e981421c4c2fb88e3059a256407491851301238e11180428e8f443430d90c48143540c05084b78cb20bde2fb825c819f12dc46640a1932a25dc17b80a10de2250a050c747019e17dc38b885d0ff602841a7834112a60452050c85d105202841dc8607042e096a3a3c8e3096d1a4e2b5842f23721b44367855d26d2448c0e1869306b50bde3a382f70bee5454a86852319220f0408a40a18ad610bc8dc947f289a1b3436780a10cea09943f1474791c6233217bc0cf28b2238c46689a30852250ca8686f10e2e217479784910e8e04d44c4898f05ee0d4c9ad49a39fd6361a4cad339019d263e4c48987132a266c4c982e3209d25b61a089c492d70cb40894949a2524a94a3c48e3819e4ce447185f7129209724a9c9bd0c8226e24a4d23910ba25241a0950d10c2520a4a4c6eb12920d3c815950d23ae2dc24a4c6eb131226f4aba89b89287268ca4648fb933a2f7c5e28be90a46061682881852891238e8dc86d10d9e204a0c2c1852769204e89193970cb719e46be40cf8bee033a320c3c12869033e32080cf12f1190625780cf819e0d1ca8380cf819e0d3c471865b145a238c32d8641054e1c4c9ee88130445238e067834f1286033c1538211068a238c67583bd00ca20b443187170e361bc486d48e3854e084447d871710ba20a430383c311c523ee3788b4e91c76134a8640cf929223ec32c865b11c6033c4b848fb854e08444a989a30de223ea4a9c949131626844a98653012226724a9c9870de20a9c10888fb91f61c5a4a4c2a70422473c4a186530cb6256c1a0896d2a06270c34697cf0445250e1538211247223ee42e88290c0e0ef412e48f78d1e49fa471c11519c11686816870b268e1ceca5785a123fd) (q (ReplayFast.packedGroup 6 0x1abc0258f5b00223b2406e80570102003c8298e250c6e3b5c54583a925ee42cc22f90bd1a120b2457e40db80963d6c0088ec9006e037400790530172119c8549269041e10e492740898a8e15dc911404b801e414c02581950eb9012e0079053010a01dc764808903d6177485d90fd02b2012c7d4408980ee3b2402b8e61216a003c82981a1036e06f40dd81b9207a42f48598ffd0106052c7d4933b06c642a421c844701ca0a3485c83a108ae1db41f3404b8096496a01dd035130100560828c62801f003c7648011810a4a7a007c1cd00ce05540ad87791f5242ec082800f002213bc6198141143e03541ff4011801e019c0e6815b21761d6485e81551f521de408280e3216e04a481e8089002204ac25584c7203642d4a39803b073e049c0f4804b1eb6061c3ea8745217210e4bad4011838a060c06390bd03520414071806718c642d4a39801102861f241788cf1063637e437487050a8640f422d90bd039a13140cd84ab0306071485980d3216e06a4071805700ce2e6426d817103b20e7c01d81c52166035404181a901c6015c033820101b60fac00a875b00e24e3c13b9152802b080483e81f500620e7c8598083039a1f5c00a83c5078e040c21c85fb0bfa10dca108835217242a41c98cfc81b71f7490c87d70fbe0f141468439284242a2008c06728e642d422d90b7020a389426a84e709e200447ad804b264502260948067039a056c85d875908b642dc00781551f521de408280e3010a38946d781410e221354273973101b63d6c044804b2262318c85a947300764bfc3f2876100e2260419c40dba07a116c85b90bd0352038c0c38037020a050426a808300ae021463181ad216a4bfc3ea921901b642e2094c067039a056c85d875908b642f40d481551f521de408280e3037e04c47ad98e72ec6135485b8105006e04a485c8c63035a42d4bf2843b200104a6040976309aa06fc0828057010a318c0d690b525fe486406dc7df050e4732007c067039a056c85d8759217a06a40aa8fa90ef204140718057010a389436c86dd001e3d6c0408037025a0bc418782e518c642d40d680db216e116c1068129207a05449a781bf2ec64734b964129806e42f40d480e3030e1f5409490b8841b034c14392eb0fbe135490c92fe825305948598037217a015c094820d02e3429c1498170841b0204134866b04d6430404a829b0f29036e2779763207a061c3ea80da835b041463190b5006e019ca3984ef22fa453cbb190b903d240f40c187d4825b003c7ad8067039a056c85d8759217a06a40aa8fa90ef20414071925126966074619903d09aa42dc22d81871c7204a62168011a07a42cc01b8081217a015c3ea92ff0fb642e2007c6dd0db2019c0e6815b21761d6485e81a902aa3ea43bc810501c6015c0428e2500960c840e281bf207a04b4c0e8c33001e02ac8c98129273a131cab594730d29003e22d90b709aa020c85980d3009602240c1800f041a00cc1ce801107d248643ef828d215209dc1344011810a3894a39844b1b0d003e85b8083214e0a4c8fe98e30ee6004400792190f56097c1f4826b168251ca096c1bf207a020c0e290b301a6012c04490bd0352041417882e51a6204f4093812d073a060c3e784c703b2429c149833b02e232742a590b9075a42dc22d94730e9505c619d80830b120cec0418171035a1e2c2c641d9a1660734134826b04ee09e48548393271e0e140ec8a730afe29c2190c04b01121b7436c87590ef204147128daf25d60c3c172832109aa13bc8598131024e04b41ce90b708b640f42638591010651cc1f487dba432638c3ef90a7053619ac860475d9c4a1ca23acd0531c023b22216cc632169083e7918ec281b745f485c408581ea3b2402b80ef1eb600dc04080f920a603ec85480c1017a38940ad877902aa36bc85d8fa925de041426a84ef09d642dc22d90bd0352390406d87590eba1f6c9b5808525fe0fa485990a7216a0e74216820f00a600ca720c0f51d9203e4829815b21761de406081551f524bbc27781051c73318ca3940db81b63c8c0384e018ef2055427590111f5136be8298ec90ef205548fb8fa895e7007c01780311e0262743378af30c7a60d48b094a09b5b380439449df93ba26d20bbc0a728fe05dc217912323a219cc36d86dd0d9e1b54132982113be47141424a158d9e448a0bbc177094e60821e9c28504fe028c50a40218042179c011826727460f4c2524da98e0a56e2664c965023628ca2deccd9238216f2190cd310641277e2bc89df0ab92fe65fc8cc89b3307442e246c58c0a20043624d89b1965eca5fcc34117f12186430834726bd27664ec898d023a2e5a4ecd30302362762090c9af024230c226cc4d91b851f561d0843b07ce1f5404b4d8781aa3ba42424d8588ca399a137c2f1026a618c8128fdf303a60b48388fd502aa3c2a000c26f00023e626bec01d30a135de2a485b2800f151c0034d6fa35a359e0f080d89a5b088c7118ac7958e61625a4cd5104412b1e56398552c022baa563cac730aa2d2235bd7e127364584c4640a981521ada68ec5e50e02585ca7480d7055a0fe4aaa4425864a1092685c70f0bca17a435d860b07a6585cc07926698d71b1ca2a463db13a60d431e4b9997320d046354d03a2ba5e3a3d9c21f043a00ca23bc6d50dba11dcbcf420384061eca4b0d4130d79) (ReplayFast.packedGroup 6 0x2984c4b88148a9b32dc65c864918dd15065b980e903b913c65b9825d19765aaca8b44db842e2982214d4f11e12281410883a509b6604421444db9a3a53c2253ccb714c2327c6378c1d30c6420222dc7030e42116c19282a488b731bc530806f245208446048429196e4f549414429981256dc285973d1e120ee45b9832b823e49bc7f442afaa4e2dca155c57527150a965b981dd868e316a07acc6f0ca230241168b732e2a085c427848f00de53d412c8119023e046c3d0973d137e1aa4be040dba80a0aaa035c06b0b2e4bea035c4db055e4c24035870b01b6150cc47866681b740b481c870b01b610a4152856703ba2142035c2af054a4c242cb856701ea0304989901b1d464aec0e091ed00d503d622d832b055e10a415293092072165c2b384a701b24c4c07a8c571ed5129e35385970e824c7c25344298b2e159c2308467104d0a962cb856730de0a9422d88cf085204aca59901a854b159c05f80790ace165c81c80db263a119c278855d303e0a9438a8d3307c210d477492e1309a1b946e397bd022a14466f485079c9a101c72344f18da23ba21bac33127590abe15785dd18e10abe15780f90b2e1d0439f86d7303e06dc81c9346855f06ec22d84a7055e0dd2253c45b263a1b5c36a981f27c619c222fc9cd1315116e22d845f03ca25da22fc59725f6165c2b39309291e6134970931288b7159c2cb845f08b6129c2ae90390e521b3406d931d0fc619ac16580ef050112de838906d080e3ac222dc5972072117c0ba845b06da523c25b8f3f24060cb426dc56725c112de2b3899524c9129e36b84a727e61cfa22fc56713ba607a22dd235281e3cfa223d60b234d10b6237940087d745bc1c6951a863b1abc241431986320c74b92427fb06a479413f43e99fbe60641cc43e789324e821e3d48f2a050f1617f832c87470bfc0a1425f8ade14d42ef422bae661832090c12116c501f6372914104f22474bac807d0746179c10f93bd0c1d05fe8f0925727a501f61d198b90902179c305891d31aa516c9c585730ace15bc2eb85db240e5d7412f9433242605fc03e97c5168e08ac48e8ca92e8901f638f87052f8a2d1c240888d31aa5ff4115807c82ff179c305919502fd097e240938b0bae179c392860b0ae6176c2b7825f22ca5f143ce8d4c87470e8c2f3860b309a62ba1d1c91d0bce19d413a972a84bf179c30585e704be183213cc6e5257d097e2f382790b263ce424f825e84f30e8434885e731aa0e7c72f88f712020094c5c86e51e7a2ea41339413107209e49a0984d0902477c8ae91952f8a4e8406c850702fe51ec78e807c87432584bf0439faece516a1ceced722ad0e4e37287888433615c5148a0f0432293a1b1d5f715922d2c1098bf486432b1c70d425f8ace1574bba860a841f44947a04201823a046c5aa417782ee1b941008ee91e6d08060bb820f04be362c1908bc5176a080442e87fb154a0eec2f7433bacd217ba190c3210ada3cda19cc3b926210c869c5817684ef15f42b0417797e205dc5e9825f178a144474c885d0ff654b45d1417797e205dc5f493170bde097c5e2852707821c6c42e87fb2bc22a949d88bb484e30d5c5bc417784e2097c5e2852317e22fdcb7395a3151e21744328bb50ff620840bb8119096e51120bbc27717e2097c5e296e7151e2ed412e8bf72b462194410885d101e1fec2918b7906862ba40bb8bff29722f7ca2281d903a505de12f8bc50a460c841dc9541154a127c0bb81d284ef2fc45fb95a310ca208442e880f0ff6097c5e296e7151e2ed42918b8f04ee2ffc1a48ae906420ee4552849f136a1b3c8dc432184be2f1429185bf064212dc47d4277971e097c5e296e7151e2ed45fb95a310ba203c3fd85230ebe2a941dc834906722ba2138cbf104ee564412f8bc50a462fc4547871b176a21743fd85ed06760ee4552849f19b609c219dc25f178a148c5f8871b10ba203c3fd8713151e2ed4081833993a60c860ec80a728fe2f7a13bc25f178a2fc413b83c10bdd0a4e2498b1684ef097c5e2852317e203a40028c9084e3204c5ff4269b09a120a12fd88f1e6d083eb9b8f36841b162c24a961b286e1532100c71b226600145b041f1845a003a0f5c5e50c164d9c5024097ac52025a0bbc579266a05dc34c939683b3124c68a41c58dda4e9c31041bf9dea092486f41b9afa23bd20d6d897210d068691480f282e33c24a788a0500aa4b92025c04b1d01054678494f1140a01541d2895682633bec7529066825b0adc15a8a2c820704b408182230662426a096cb1313a204b415c8a12825b040c16a833121b904a62b88573054d040e1388b1481b7165c98e82af0e7d026e2a08d44812f0b5c7929324810b63e4c5d969480b30d04606404b8dc6182404d40378baa5ca2008c5bb0b65003e042800f20a600447648037217643f40ac81b91f5253fc9648711009607c48e58d7b092e349499c92688097003c8298e2522bd00de0079053010a177401b81eb1c4a004476481b91ffa052c7d4936f0e5100de00790530bba012c7ad80111d9200dc06e80850306036c245848308c611842338439216e42e4860809707461d9c90c8059217d036e00790530bba004476490bf01b6104c20690b5216e3be43cb84ef0af23ff40a58fa9098e4b842a340db8306003c82985dd1c4a036c081914b0f2d040e86090bf28da)))) (q (q (ReplayFast.packedGroup 6 0xebe1d783f88e8b1d2c4988745029a4aca3a5cfa727d2093c1248f968e8b24c444b4731969a4872391d00320ae053c76a4715826a3a3a37dcfe31d52052c7c546d98a3224b2361c5e911651ade2c094c48d575214a404021ae6e0082354c0050e2d1a8615c86b88d3301f47f682ce8d2f0d74b2b46959992047408f895a8d2705c4b30452f8a5e31da348c583224112de5a184b68b132c2c2c446678006434231ec11d1b3117f69ea8b2a8bf717b44eb45f1a88e1a4a2ddc6530d65156e06a855a8747043c1d1403781f200da2cbc5f11521164e0bb8bfc80071a8400145918e1a1f122c6c0670e45162e36a8ec08b131c3c6a4455b81ae49922aac0c10d55153605e8d648453149411483c32d7913c6950961f253d05c668e85e92f4605c226dc0052471129e19291d887430e8448e43c584de07aa1b0cdbb18910b3e44282afaf9e119c985968524d24df4347837e84df0d0402541eb8fe22e2403d8be9016a07141968012838b02d45f58b8903d609bc0e28be484df02d451c8beb000a2e74299806f183a3c542a3938b09864c420f5c0b517d600145c4807b17d21fc446f870f152a2fb491c885d0ff607ac3728f0929e217941dc821f043a5f3c00986790bd6217c253857d2df61e1c1e287c483d702d45c4807b055e2fa20ded229059d05469ea912f1dbd02d65ce8a3900de48945ce8b8900f62fa451c80b517ce19447f6928516b502d65ce8b891472519c96583250a1601bc05a96992e7a29340a88be4816b2e743f88b8900f62fa451c946700de4894be78697064a2d6c5e693fd03d604d45f2865d1d2d01ee5c488df037a2f9c2f6807b0dc61c0405a84250d3e1f2c2aa987d15e6136cc0440b597da09bc5ad86f7037a2f9c03d87010dc617b405a887700960d7439886790ce219bc579863d306a52841fb95152d5623e2137cb89037a2f9c03d86e3016a1ffc8e5850b2a2a5aac27841bd837a15345f541bd816a218c37694ee816b2e243d2854d17d602d45ad80e917ca01ec5f38647009624741088a39045a411c12b885b05621ef417a835312b101ee5f580b516b628e4330977910b644e45c480e917ca1b9403d8bed0e0e1a7c2aa86b72e6e545203dc04b171203a45f287f116b641e479986790afa4744a8a973700f6247435b821f0ac102d65f586af1712012c0de8be730fe2fb41378be506c20d1405a8996837b00145c486130dda07140de8be48a9b136c18e45418ea21fd4416985f077a17849d544f1b11e536ca4c44a7ae7a2f3428b919688b7112497044298ff6203c0ec43b785fa156a137c04b04de544a0dec71710c61d445f48be7037a58645f641bda94e19e4a47836b0dca012c37680052ea20fbc5f4886b056254541cc961f252e06f48e08280838b2f9c1db94a70cf2178c376800507de28e45f4886b038a090c8e743b797ce0014ac688630ea2012ca8991cf04221c4c1b08005076e029c9bb975717d10ede2fb8e02816b02d4002923910b644e442e880f0ff61c4c2fb88df055e17b42148bd908b628241db8bcd2c3619e478091d124750ede3738497076e220a22dd73d2a3207621b0cbeb175e0014a8a892906c110a65f580052472218c3a8885d17d261d4b9e82f9175e5464af042f9af7e41fa157cbeb000a61fc5f6923910ba2f945f5804b11be2e741578bd90d2661d45d7973d2c925782157c7fb068a19041b08996854b179c00f83d52a562a8c30894111406081e06b843683bb21241818d70811302240f640f58bd22c12032cb3d3081012e0ee973d00ca31bc0258cbb2e7e03d465c865f0e3621743fd8b73069e26fcb9b8c81035b0eec54440f5809632ec0ee80f5196e1bb417c973d040e2dca07ac04b00ca24648858025055d012e152806500960be40ee8c6f1fda30242148a61196e194411681ad08b6129a025ccb914c213c40ee973d00ca31bc07a870129e23c245b98c1d00de047c02540f59f8a316c5b98cb7197229840328fed01e913c6637866314c10be6108891d00c90776c47951481e34a84078406596e607742788cbb18de32d42a0865905f22dcc03283ef197a48e442e87fb0b1101962788cbb18de14cc65a865905f22dcc65c871b10ba20a43fd854d0aea298410b80650d86545c1dc8119244513c617c84f10549162699c854dae7a0f0454444f1996a3fb427844dbad56545217cca6116e60be426d8cbd18de32d464083bd1232197410b86072f820d1c3f89517105e211462d87f70a9a32e46b282cd2e410be617c8cbb18de32d464083bd16e6298432e82170c0e20bc3f58589196e07748e583250a16524c037973d083247641f28c9e8b134b2c28588668a9b401465b85ed2755136e17c8cbb16e6246426d842503b9136ea8a8c6f196a32041de8b731812298432e82170c0e20c43dd9579023e0d86c47973c85f331bc6408b73196a19641de85330e36217441484db0c0d09beb9b848281eb3024116861301ea0cb47fc800e81eb09bc604822d0df6184cb8a8c9f026a0be43df98172e7a03d4637426f9812192c11686fb2e2a31bc03798112e7a047c29494f504220d847f4826f0ffe545c2f087f50ea25cdc9d58c8086c30ee41dd860f1902468ca8a426f9fd22004a8b86cb2e86124c65540f581ea153465b8c09193e0f9413740f5996e0d8465a80f514c10d8665b8c09302231bc1b08c9f07ca) (ReplayFast.packedGroup 6 0x1354c4d879b02be1c949508391029a13548e5871f12561c04a028b472f4222dc076415f829a135439291cb26da48a40a1815f07222d1a0afc14d09aa4b2c8e593d524524db40a18b33006902160388035029a13548e592e1010a48a438f870127aa057c1f48b3282bf1c7c36a8725029a135491491cb07221124305940302862d1a042c1a123ea22dcb5580713136053426a91cb0dc60214bd085b322f650648ad815f02ce0b348b54167806a05341cc84d9085a3c920afd41d1d5d02169db808481db00d40a684d5259a068c4d883e500de618c7834085806a053426a872523961b8c07686ff1066546c4f695b107162c34352808509b103b601a814d09aa03b426a8887042e1e6cb6b89d882bb135424a81c713d503b6076821711421e6c7eb40ed829a3e8c071c5130a325cf2056c213042e1a2a038d89b2d5604aa036d14b0255012601a814d09aa1c948e583911a56462411c83f909b101060619262807304d42c68e92806b053401c80410dc601b401a84bf0e5100d60368071023201240a691cb006a057c1a78135146e07ac0e891a71016057201ac041267200d42b784ca80db01240208035029a13548e5806d2cfe4ba4056406d80824ecc071826b009200d4392814d09aa472c1c084d3026a03b47b9838d0722046c99c90172012223c4498a37051a31dc7e08e9300da05ec0c481671e8247ac6bc8453245a49a20bdc1351fba492c0db80b502f621e20afc34f145103b67b9811b1fce2d1c0e8818b00ee083c05a40e3806a48aa038c0410dc63972024c03528be256a020c0350e4a053426a91cb02561a540208a9f009225744ad896712ca04d4a6496511ee615f44b885d32a350126020814d153e00d434a812b23960d3c26a8a2903d604d40e88f731fbe3e3a020c0350d2a04ac0a684d52396012402080e31452256c09a942f1ee615f40a181451fbe01c2071c03504b502b60a684d52396050c7ef80ed113901c644e85df003603042b880aa809300d40a6851300831d2c4b24035829a00d401cc51d18ed00d6c4792cb2d5605348e58041006a28a451e8a33026a135463b83bb30c60f948879021232a050a01ace45029a01048e58035259601240d8803880931be437e8a508073047ca2988030f760bbc4008341092217dc0c186cb03f600e409a8a4480730d3408f945310061eec17787850ffe1fd40ae815f01c600e410d87930f221d9c3ad80952e9601c2020d2cb2d56053426a91cb146229240208a96806b5aac01a8a5880832a4c08f877318ed00d6b558035311e0f5a01ac0350f7e472c0a684d52d56010480e8401297a52ea020c14327fa02b201ad6ab029a13548e58035028a353c1f480d50ae650b201ac7bf03061c948e5838100920e2c0c880351fee072403b87bc806b0e048e587252d561efc1c5803524261ef201ac26b2012060c061809d1e8207247fb94e91ffe0a2c902803500820894971901c83933d04804821124e2502413e41918f7e1c94024838b2012060c8e5838104463fdc0c880ef1e8249b493882891ffe60d480341918f7e088c7fb804906a6064481d96ab029a072454184891c063614233822f2b620d8a0e4c7bf0e4a088c7fb81911fce0e2c80480e7070215cc42a93d7039233643d39006809306441cc80492d564d0a024c19107321efc165843b14761ef4024927725023dcc08f8aa0887706441cc82cb09a61efc0a687bd00ee012493b8f4125024074a5f979b078610ec54e84472e791ef60c88b470f7e5aacc47957126ae1ef2056c01b01591efe0a6813509a51d8609a8133043224d4826927702921ee2269d1cb0ec1064639296ab029a13548e586e307020e341c88fdf03c2064426981350ec357fc51444d384d6060c80b9009051a134c7fb92ad1d264a5c8178f4089a70a340c1926d252e3d020c8c4d51fbe060c11187611fee405c804828d24da3d040ca81912876134c3dec40120391d8609a876114511ee61118f731f4604d410c414d829a56dc51a834114b91ede99c84828f4326346758b970c7a2e6a3c5c355027d0536965814c8ebf4ef41ee4759869a25f2278cb47072213c2076c14307d2006c07647459cde3e8c0ad8f8086bb5bd45bb414dab6e0532100c2011352047c4c3415795ae2b641ae8aec829b2e643ac86510e8a472c037875f0f1608b491281192396053411e802d02862cba0a6ced102ae05347508fdf1d0d1e2e5ab811b13551d7e5cc806f0eb219443a291cb244a1e2c6be823d1daa08b43af8b568f1701bc3288e808eb32f443ac87458f161e8496595b717a25aac5cc806f069a2cdc0de988f0e891b1610b83c305de1edc3dc882d0d891d165cc8d5b17a235ac08f8529077639f4be18efe89e31d146e1442389e201d40cb94bf08451eae1a08ca28f171e2c3d0c6e322963ba424147979a2e501a3cad3ff023e404a3c5d5b70f161e5430998628f2b5aac5cc86e30e52007c03a85770b9a0f5c1d5869923c218323c5d2250c265aac5cc92e10aee1e2c9db92f928291e2e3098b9907fa4b8473185cc8f130a1402386848ee704d43b9477986ba2da23b9c3e50a3a618c810981d1fa11db6a0193fa8ec30d34507475f869e26aa120c3fd07fe00c4120445b88b6120a265d38b09951d761a794968eb30d3c4fe474b869e28ca0a8d1cb25960b34bab815100ee370a117c519045d)) (q (ReplayFast.packedGroup 6 0xd3c1a08001041e244c29b890e841f000426a853f311e2202102c0010a16021c46885372c42235a0fdc0010a16470c0fd811d10fa0814b5588ca840b00042858087010646c41dd88c683f7021c041937510221ff4b3141f391b60d0448b41c992a202d613780b4838f068cc05959c83630d0447741a5868a21f20d1c8e90682248a046d44701190646050988f0315063e24e8499093603fc504803283170bdc32c818b04ba03a438988ad031e06446718c1519a64c6437886590c3a1c64676885d10c61fcc2a0843d1a3e33ba0c8c25d01d20644668865913b632420c8c5f70c4e2a3a0c7c0e90e2622b412e8ce72e7a335c32c8c9083170cfc1a3825d03d62dac0748a8f2a7106268e8817b8ada0f4c6a8856082f300d46b741578dce268a065c36714ad03265e78bc121122ec2046c08d011e0324065905a82a303fc112414d874a063a014c019005104ee930828481ff00c407f4029805262e402440ff8bea03fa093c08d01e50496112820501ff099c07940edabde089203ac0ed024d012611291f4808f012402382e700ea623c09340498dce4b6403a812500a203fc29b80492a0503fe03a8051024a03fa03ac04700ea623c24b8227003e4f84c3a975b0dba19bc388848308ce5a14347986b2ef60544a8140f38ce240dc33a4075b11e011c17282e701e601d436e8d3b0cde4f8405c8f6c81ff0a9c4e34075808e0b9417380f323ea00cc404906127c21b7438884970dce4aec58d986d0a6e0a9c6af880501fe01d409d814d02a214242c883ad07e61eb4bab82cd256d054609e830f05fe06920a6c1ed066227540a683f50c2d04eea4792fb029903fe6af82e705ca47d401986dd09d25e44335871100ea03fca53873d310a053207fd79108d6340a079c0470dba62f402386dd01e6182c172822481e7011c17282e7273e0892044ca011759011e04481570a6e04ec0a893e128a2179c9f593370aee07b498380470662269c7e18ef302aa4192044c1570a6e04ec9f58711092e1b9c8fa808901fe4c8a044c1570a6e04ec0a893e128a24fac24b822702f261b404480f3054e20144ea85f302f6505c25b417b8bce05320bcc6e721fd055e09d8151092e5b24a81413b894e0544a2885f30bce17d49f58711092e1b9c0ab8027003604eca018945134e01d43bd8323071a21220abc15127c251442f385f5092e05e4112822702ae179c2fa8a850cd21af42414179894e05449f08711092e1b9c8fa9323044e010c0ab82850146271a0abc2cd090505463738f9102a105360f6814c82a3055c388945102a2179c24b86e7007647d499181252a0505760e2936103a2262a0abc4a702a21c44a2885f30bce4fac24b86e7007601e48fa932300a604943cc9415008620120a8d451027653b42fd414d866250fc4d38eb3270903fe09d82e7005a1c441ba98d081db128c017801b004e464495c983709e61b9c2ba888301fd034637283cb0c121e1a055c26f171101c6bb097f302f100e6b9b9502806b076c1cc4001a596489401a800100e2120a01ac0d100e200d438f93b70daa08ac30596590d32088201ac0d1000201c40a684d52396055c985823f006a500c9fd80ec806b472c392814d09aa01c4000815730c64c2c11f80d10f3600d40a884d907220b4401c80aa82af5a140a24039b0ae380c28c803881a3623c024922901a2012438f819123961c049ea814d09aa055c9b6814301d9055e000807123960abc22d40ed806a1c945a3839116650346024871f16461b54305884a809305ec3928001006a053426a91cb0092133cb3f922509e22d1c69592cb047d012603c817b0c2201240a684d52396607401a815701a224ac0768e9f02ba085c00088a1259a1464434415d9afa472c75740499afa07a40a684d523966074000804881db00040a684d5239607ac8818519204e04d44c381d120e603b40ae417ba39605ec0c491df029a13540c8818b276e299a0c8c6e309921ca20c5c03509e21c920c4d2cb280905ee0bd80010e4a472c371871f2c3a1c0486793f1047d05ee0bd91df006a053426a8ef909b105ee0a684d523960fa20b3ce0303a225a20abc00100e2053426a92e10ad22cd2055c7611fed000600080858ade4b82000c10900e200d40a684d50e4a472c09580010ba64f9c0a181451fbe60b4016801b005e465406980c101aa08e405583f9090e0e6403e93fd247e25342e6896913b21d12000d2cb029a1354c318725244a04ac01a91cb168e0e4400093d516650006392812b244a2d1c1c68b2503ce0e440b38071006a05348e584f1306a2c3411f85fd0002035c0ab897d090e3e8403e808482cf1c94912812b00e200d48e587ed01de02ac00e823d09e1057e1238d04815b39c41238e6e810b615c0568085026a1ee426b8f7082bb053439281eb0a3200d426a839107d6440c95140ed829a1c940f58519006a13548e583911a560fac95681f32206530c5a24071a5c215e42ba812b2ade22dc038814d09aa472c07697a122e60572076c12b029a13548e580ed0dfe20cc1f5815da44a2d1a076c12b03d6146426a91031fae08040ae86d880e355bc0384085842e25a4c2b942f165901c604296ab00e2626c01a814d09aa472c3cd815f01da4b2c0b38fa304020fc44ec83e5045a427c120908282cf084c4be8fb5049e090c73e87a91f5503b60388085029a) (q (ReplayFast.packedGroup 6 0x2f2c1eb9350857f5e5cac782172ba90af629d8000855f0ae451b428983e61bfcc2d87b684fb4894762420f841e5272121cbdf068232ba120c68f0741089eac0957e8437030c0628d2e8427047c74a420f869a2c0a102c36b294e0c9418c41fb868231b20f9ccb317c50536273967e82430eb404784430242014c0a68deb118a2472090c4432f7903ae38694d081bb04ec90b404580261c84a3386d5008a03741cd82cb01d6484c30682bf18ee17bc32b933c81d703747f687210e0600048f381f30a76042400640dd80021b8c39485d903e5036e1618a9a808b000402280db01d6037409081bb1bf5048606d8fed02420114390870323ce0e5499d93f681bb036c02286e3252d036e7f687210e06479ca33812101b601141c0826b002600047b080dd071e62540f9853b03ca04ac1008fc283e7004cb39989b0905037677980dd001e0ea486e828b057a1ebc3b2883f08724cb2090cfc1008b3fb4390870323ce40541cd9065059604848b2804502923f0a090cfed0e421c0c8f38d9c81ef3b54785861b1e3102ee1b782cb00523c949a386710ce61b547ec40af865a024a054c6ff138d024ea3686cd0dae0e5c1ca80f70176024c05482c90e5215ac63a82050e82159434d8f4c8153024c05d87070e16036c0078397072a1b34394806b01ee0ac40e686ff0e161c1c374856b0ad215b40578121008630ac034871910c61d440548f3682430d8461b812118624f3c2868f8c815f0ac42b686ff0e0e02bc0f98a9b19ba271a0f9c22d06ca2fe2057c56d0e0e02bc116875d0e0e15b4385898306b902be2b6856900d61bfc54d8a6d2532271a049c0bb00d61c1c38580db001e0e5c1ca80f70dfe1b340f981fb0e5261d42b580930226371c1074093815e088c0218bf9158e08b40498f56841f1bfc6a342058b56343a0fdc0f70e0e1c2ca3686ff0dae430c7ef98951b8e352c90589ca83e71c2c37f8b7d01d22d741a08c0a81771c1c38580db072a0e5ca3686ff017607940ef8fdf0ea607cc6e3989503f603a498641fb935e0d1460841f381760e54a36839703be03dc9c585cf153102ee383870b01b6003c1ca82b10dfe1ba405d857d0e8219e40f981fb022608141078c4510d6311a107c20f157e36e4330886a841f07c454d864710d508160fd870b0e0e036c05d839702261c2c38386ff001e07cc07481cd1fbe081432681130dfe351c1558482840b371cc4a8c3d0b2a30d20fdc0bb072a15f43a082a3072e03dc34782d683e72fe455d83610afe07ea05dc7070e16036c1cb86ff03e602ec31d87070e161bfc06d800f01760e5c0e681f3040a083c1168af681770e5c0e687070e16036c0f98205252a0e5c0e687070e16036c0f98205041e084c007822d0175084e3858707072e073406d81f3040a4a540f583970e0e1c2c06d81f3039a081494a952e841f1bfc3838bf9041e1fc42ca8bdc841f1c1c37f8bf9167e165459d420581b6081459b834d17a10816007820514360d3451a4205845a2bc41a68b5683f730dc0f88ab283e71c2c3838113040a03a410781fb03e6365a0fdc113039a1c1c37481fb156236446cd86610a621232107c70b040a0734383820f252a30ec55a81f11b49083e0e682050b2a0f12102c1130dfe1c1c5fc81f303f7003c38386d50c160814238839d0e6a07ea102d17125b607ee883861921f107ce37f87071b8e07cc883847122e107ce37f87071b8e441c39a839c8393563c5de41c78ae6517462841b18c8a56920d1c4292729020e0419310810f34ac57e40838256132499b407f8b0a1a0c42f402180fe07cc010407f868e00860e380830042068c03f80e909b60fbc0d8407f8392020c03e802103461c4c03f820511ce442c012808703f624e489a895483f7068c26d81fa810f068c45784db010d081638986ed208e14bc38c40838106068c01082050346071c37886eb0dda239c10788b930fe23ba107c1a30de20d0447a8341038e068c37688e70dd661fc49242059d761c5c32f8c7683f7068c823813711cd021e0d187c71132229c37893a88107068c38989210682164a040c07d059d008642e880f0fe6071c0d18083010e008407481c92b3a07ecc479743068202020d2c21112390206468937511b50086010834d068622f2010c1c7034a567442e802103460014107988f0682068c40787f30106021c040890f26ea245c2b68213009610fc29182051219084e1a080870106203c9ba891703463ba403586d10d9e249440982ed1219083e42e8021034600144078083010e623c468937511b6083c774806b0da21b3c47788131252232a107c0870106203c468937511b615b43f981a3010207ac21f8523119608169d780a7085e0ee422841a5916a0d0445840218392081445e8021068622c2010c85d03460014407807f0106021c01088ef291e52dc2be81eb0aa2333446d974310f9008642e885b2272203c3f981a300fe020c0438081034a07ac21f93911196008446d41a5917a1b9477481a4840b21740e483410fe607ec1a7888083f75cdc9bd890c8347068ca7988c303e70cfc45e41c992360d0447041b1836224920e3c9050682230a0d1c1c7034604240e381a30002142c0e481f310fa4b8408e85672386236a0f9c0010a161b8c95f811f23860d3c44541c9838e068c000853b111223420e3c1c9038e068c0f981fb040a) (ReplayFast.packedGroup 6 0x61fc1b340618182169c035871306e20014030856b2672026c394406186e20dac0c08061018216b42d5842d00d60a9c81a8f3f010f021c1cc4371885a03a4030841686cf03a420b418192ee01862b680c10b5a16ac0c08061017f513405f93471e4a1cf2030c0c100c210b4471418181820784216806106ce0e6439c856d0b4e01aca6d86cf0cde060456688e286cf0b2c47140618ada16b42d585a700d60d9c39486a700c23b6406c80fb2c3d0306244848d01824c3c216848906e21234471817b83c20304a348f3f013a04ec0bd448d86e251a479291150e821b5c861934686e310cc1b887e08913523c074842d082d121ebed939a88e70d041a68afe885b1b94a6d8ce100d61c4c2a38ce1025601ac3898473085a3efc19681c7291e21942be88210b820f12216cce1090e074c2168976890f1abc9c6806b090511ce0358f5e81ef34dc07b43e78dca0f9a00bc01726210f9e2f293ec85d722141758d012e550bae2f3807d0dca121c24491b905d61c1438f84730a7d0bae24486e52372121c175860b045601f437283e7277246541ec82e92302128437f8b208913121c175860b00fa4b84224857a890f4b8430584c30e3e004cb8e42ebb11e01f400982eb2e6e11cc03e8da888e7182c009822b2b5601f437292e52ce60c9c6d885b905fe23f2182c6bd0e7a279439d41d583aa2e6463c91f927490756296887103aa26ec2c189c8859f071c72d40cd819a28b2040cb63045a290202fd50300270204a2380132f9e119cad58fed085a0b3c166807d0dca009402f821f0bce1ca4988894b0af63994bd18b01060910ee03b9756885b004cba1843b30ea01f41c6842d064a0c0c0d0812b234110ee37291b92e864df403e8908885b1a6419642cf80fa0fbc16743c7869e27221dbc91d043a28fc38d886310ca1d444108bf70d7217242e082b1039a15f40bd89e886771eac5e8430d8c2a1d1a175c3272ce50b7639597f7078d08362f6986b20661a3437192cb28ce3d3caa683b7306903369c08b5081071cfc9138f44807300e404194c7041a5cdc0418039038e21743fd834105ba31ec0668c7c85bb00e40e3885d0f6a24741088341041a020c3fd871305ba0bbc1a382eb061a009488583ef120d0bae0e3885d0ff60d0417586e510ca208408f8c69191a54e49798ee90cf2012ca5385c10b06326a175c6c10dde323490a8b9885bb00e40e3885d123a0d0410680830bca1b9438787fb000a1b2416e82eb09662b444888c8d088e08748f98c8f25a25bc4b9e430d992e0cec652420d810600e40e3885d0ff60d0428f95111e5a033624895e4810759544bb803906825954c5c8005010615bc2b4804b069e3cb496889bc8107247410e82110072071c42e87b516021794372870f0bd61b8436f82dd117e134201cc039309a020c01c891d0e1e071c432882103d658ec06681eb2c76071c43288210b8200e40f580830e2659041d08f7c819b2b74b2085c08107071c4318751000a020ca538a950cf21acc0bb408381063c9c0bb4083807224740e388630ea200143898ccb061a03340419502819b2b6c3508a0c81070874b1785eb1602033201cc083041a07ac38988a5038e219441080392cce523a01cc0390859020e0e38865085a08340f5843b0e2614f445285e50dca001468591052e6e03d4041922f0342364a21dc8d911a623c479588c8885b10b4793843a88e328ac3508b6688b753045b5443b82ee0834216870f03d6145c0e388651042218c3a8800525b910b600281c7041a145c0f5885d0ff610b421d81771e121794115845b10ea19e4972911c88b71c4c0128f2c8877219441095bd17762eaca1c83bb173109e6b788976841b145418681c710b644e442e880f0ff609e4216843b175608345d6443b838e21743fd830d0a2a09e4216885b2272203c21d8bbb1796462c9108b98887708345de9669173510b65eb8bc9177259a45d3430d89f601ac372870f26b6450434f86e527363c6c1868aca838f10b435486ef038e0f1c3768bd130fe2ae2216c3c7038e1aa4377842d30fe0d1cbb9442d838e1aa437686ef0f550f1e002871b2472071c3d880052472071c38d984d1b29071e0e383c70c4a011c0029239161d0f1e0e380470fe2001438d852d038e011c66f41c7800a1c6c2168d2708761674002871b0a16071c1e34447843e247221dc0050e3614ac00292391792001491c8cf3085b10b40028f5f0e3510b6002923903de348438d442b9c765f3a174d1952cb20ba21f9c779174d0086010877487d7008492a43e98042208a1e9c02110d90b0601082c087a300848f5406188e61ce403043c398ce0bb463443a18a8a011c2a3439da1e64dc487d437587a2242a1b3ca1523710d961e182170d8a1b1c36486052ad223521b0c6230ff254b21a1c42b06330ef4546430fadbe287217bc1c10386546a15fc0770f11072639581f30b8e0722157ccf917b50a2678580791fa907260e48bdf068e0afa0e4c28903920afc1a382bf055e0afcbcb86550d5607ac1c081092a050afe1449797057e2f7c6ba8cfb0002142c54d821729250afe15f8a7305122a740f982f71146109217bca4b03e65e5c37f874d0782195414485f7156a07cc37f8901106655bc1eb901f026a2aaa15fd7970caa0a242fb81f30dfe0afc46e8bbd170e10941e0874d16b207ac48088332ade))))) (q (q (q (ReplayFast.packedGroup 6 0x1ac0558523006e071c432882110c61d44002800925ba4cc204ec3c51d8e0014a9c8a8f010f116c1a38c5280d701ac030808700d202742b9872900121c4ca72409d8ae60024963938b1b9501ae030806900d615cca2e406ba05a01ac10d85a0810f00dc6f6806b11ee1a3c23d873b2292168c24085bc80c30024a8140378d9a00dc03080091dd2540a034c00915f5018601b86cd1dd202a2024c0092a7100de030804900d231541a3803700c2012437f80690dd21c643858c5503161c1c5e08bc30482164c323808190c61d443508a3280d31c2c030818b009200dc38387090dd201a404386af0e32218c43287511042020404e98b303d62fbc5e78b8b0d661ae42e085c9019219e415882b70afa15fc0e68f7f2f2e0624573409d80c20124385818b01024cac030870b031602041a0870919421a2403040818dd21c1c01b80610092021c38c80690e1202040f5809f013a116a04fc6af147d027643288210b8217240d488630ea221743fd87f30d661ae433c9825051e039c1c3939b11822e1420f83eb279e10fc096966c810301a403086e90e0e00dc02480870e3221743fd870901022474108849106763a5432384ad068e50e467240878e1601840c58087009205dc1208f62810f0184385818b068e012479d80490482562a040c339096101a63858061009201a40c580370e121ba4040871910ca2084043809d252633d204ec70b00c2062c02482ae810f1ba401b80610e3221743fd80690e124c441dc9247232e2f2c1a7973713f102060308049015501a636a86d722461cd49cb40618dfe01845e380690b2602041208bf281031bfc520870b0e0e2fe43848bd516c60d845d240698dfe1c2c3838bf900c202045208bc70e122f540f580370daa192c0348aeb056a021c5db809d1022211c35a8679224619bc8968be0813b290415a8bf90c9620ac3d1949f04ae06945f94087856a192c60b897317e6211442387fb0f46465c12b83b915c901a637f806114821c1c5fc864b03d62f1c3848bd50e162d8c01b86e916f601a45f980a92e862f842bf95890b820ccc40e87c105e901a65bd82e30922178c60b86010ed22edc10889c7108a4dda030c26f0152018404e8069010e00dcba186ff2dfe1bfc64486ff0e0e2fe43258709194e027c8449796813f1c2c37f86d50afe58849dd9543083e0ac4337873712b1027603097370151021e37f8c9880d301a437f863080d30904030c0610dfe330a030c06900c21bfc3838bf9109e021c2488c98810f1bfc3848ca680d31bfc3858b7c80c31bfcb7f40378e121bfc4524019806e546c1c694d6801300249c580490a2a15bc00c81df03ce0dcc2f393b927350066004938b009215bc28a806100320dac9d086e50bce4c449dc83a705d2121a00cc009003201249c581290a2a004c0308399059601a41d393108093002400c8013013a0124165808700d202ea043c91d001101263898087140e002400c944f013a0dbc1b68049071a027c0f08335035e50f204fc09d00120dbc3728d40813b021c3898959003201240498009002642c2024c0090daa0184024866f22a2182a043c087294e0dac6a1800900324e2c03098b90d4e027402385b114f5027600c80090bce021c48e836b0e160184913839904ea0e9c3054087a91e0dac385800900321b9403082ab010e00e41e492271c0e031c1cc8aad123a09d409c878d0f65021e385806100125cdc88b8019055604ac08b98b901e900660048017010e00243728061123a00642f38a030766533c8b0917f0dc22a8cc04820311fa1d0a04bc5e501d64b943054019812e07bc030808700121b9448e809d13c61d0c00c409d8012350c48e8061054a05fa04bc061001224747298018810f25dc00496f10012018448e8e532fc2012639b870b0e121c4c0574019a3c22a8a004c0090032076c1b780968033012407480190aad00a60cd9463033d00660048061010e0db400c86cd0daa1cdc8a5866f00525d6c8e684611e7e007c04e86852a79006604380490012156c00c8579131e078405f401980920024043855b00c21c4c07f80190c59026e6d184292e79025e02489428127589439f40878012018404394570732263c79f86a508621cf42c58740810f0124389832d001207841ca82c50126010c8fa857901b2031439493470d9a1b3c39d846b20bd020ea01804280930024030870b1a860daca4794a7009222ec0f29235205a483c0438f3f012e238a024c09b28ae026c004948f0092076ca5381e123820fbc6a18d3f2e15012604d80490012529ca47836b1a861c2c030903b0732021c8ce85b1038621bc021940327f60b6c041409b8092071c4328821291e15f400494a706d6350c385806111c615e41e2945d01360e64043868f012f15e46b680971846027c920816e81371c4c0e6971f0b850126c4780098012529c1b340098182012400484670f99024e1c78391206a44dc38480928013012404d87130182371c00483911c6e450405c400980120124060944f22da119c07c955d1e424452151d5e30ebd012602480878546534a024c4670012012400480c12162513c043836681830fbc1b34009801203a44a74009801251b4060808683034a2c9ae4087a91e0dac04340c1a94e02e4004d46d205a529c004948f06d61332024c36706d640b42aa945701b1006600c80488137) (ReplayFast.packedGroup 6 0x1b3c055826b058a00a406a85b122c642443d68e57287e3c7c0398e271bea388c02d861b007e037c72683ad004219f43418dcc80430a6c06a84d5231a008421c8817086e15242d488591ca900a604f801d01560b141358e37072238641c58e3d034e0054af987270d9e1b3479f8453012642446d0943f1e3e01cc7138df50052388c02d8297007e037c0be83eb1c1e1d940c3809481571b943718d2c813f005437286e31b8e02061988e36803b005400e8081013e1b3c37380370e4e1b8c167885d0ff602ac2c98d8305da358c00c89df0c8236aa055c0810dce00dc16788630ea2604a054cbb30682321204fc01d0dca2fbc1a08cbe81031b9400a86e31b8d007600a86e50dc6371c36786e7006e0054bb49091003a19ac72b943f1c4e186c1f08e4c80e71b945a7401d8dce00dc00a86cf2ed21ddc3374015a44a005409780fb0d9e5da416940158d9e0b4400a98bd09f9005637186e5025e088c164801d0e4e1b3436986e700e602045638dd71c3650ac1c58e11064605540ad813d1bee3884095801528ba38741ad8d10810304bc00e80730dca088c0028e23025e007403986e50dce0d8c040809f13ea570204fc005025e1b9429588e30dc61b9c7b48e50810300146f4812f0dca1b9c596852b0dd60014111801d0d9a1b4c040838b064604f4a6a86e5025e238c4548a3b139655d44f78ab68103001437286cd0da60c6c18f800f1c6a0d4c277824506f238cc30d8ac280e71b8c3728223065a376c70d800f158e0914074816c8063014c954401d80e60a7c11d801d00621b9437186e70032269c1ee8e471bd24ca42038e4c80e701cc4a3407b84ca5da4140406b8a4a02aa00cd259003204240354019815201ac05a807b0032301203dd373013e020403d81fa815716040d1407b810201ec03592cb0a16025e08f8af8810352ac040806b1fda2dfa00cc019188201aca33806b259601aca7880811e1201547f682eb0e0a1b8c29f80ab09520bf404b8f79079502ae02a83e7046e3c4204fc06b0dc6536c92c408180d65384000850b00f6027c040933d0ab23c24a7885e5045628141dc817130224b940558ba703d62e5c1f98d89116e2e6a055c06b29c201ec040933d29e23c2410883b90ab20004285832b00d601ec040933d29e205c4c0885e504563c2450292e52e6e446a040d25900d65384040809f25c215e4241854d2e420b3431f4081a9c201ac000809f174e07ac5a980810a6e2e644558b68810301ec035809f29c207ac5a98081174e1bdc000850b0dc60fcc05594db15022e6a055cb53013e0fcc0f5898d13b204ac0e88f870b363ee2040cba700d631dc38083f316d20b8c04080ab25c102065cb86f700d6000428586e329b62e6c2c08d89246e02049e4874f068617e40b285e1039a04cc2bc922512a62122055c06b00022e5c2fb850b131a276409587a103a215ac1eb83432b663e2c7e7825507223eca040c5810101027e03d806b2512045203dcc41003301ec00c924c80f7027c2f7806b0dc601eca7080010a1602ac92c94db13f62e6a055d25900d65384000850b00f6027c37194db068217bc4fd8c6c80f7027c05585ef04de01ea055c06b0212496204fccdf00d61b8c175933d013e084463b864529c20004166850b280622cc02493d124b220bca6d914b1042049402680511e8607342e483c4813f31dc66f861329c201ac17582cd1dbe0afc7e9408189261cca00cd4e100d6045417585ef0c261b8c0008c770c960064480853b1dd208144ec812b161a027c4994019815201ac08a9259010201ac37194db2f2e0454b9b861300d60454586801905d617bc63b864b015e08b40558c1d20ae055476a40af80d60004285811505d617bc37f8b53183e1e5460d40ab8c262c3411681f1013e01e41f68722813f08b47d74081b1721092035d4e124b201ac2b98cdf2d160794774984d27164cf4074800518ee38dc70c81a11bd2053c0aa8e0d1b5a0c1c08293fb29a901aea708cdf01525a2c04f86eb0e564964046806b0bde020499e85e72e6e111c63b80431d76084410e8865104202ac0f58a23172e0a4c2e08277173502aeb45809f0dd60d04b9f821318d1020666f80a9013e1cac046806b0bde5a2c07482dd038e3d7c431875110ba203c3fd968b0ca602a466f925901020d041e18c6918e6076417c8c6c8103218c3a8968b0ca602a404f86eb03d62e5c5d08d230bda2e5414982f9173501ae135809f0e564964b458013267a03a400281c701022174035834103d62e5c5478b948153623c92c409fa9c25a2c004924c810315e4b4581c7000a468c8a68729013e029c04082cd2eae5ff41da8157071a05e204fcb2716322c7c40982931639020616389b680d70f0c5b44069888e1b9401b870b123a087448597a310ad016684992a11d89012600086e3268100de030806b0092062c0048ec72e8602a402480692e6e03fc04f82391e3600243898329001e01ac01b8d270e26016462a8c2f068e1c6451f80810b25016648e82110e260164378871910c61d440558a3f0b2611c419f80cc81571bc438c885d0f6a55ea02cc0590e32218c8cc862b2df21d443508c0280b31bb402c929a815301ac024818b00123b1a04fc0d3006e01ac0048a830af201a40538da7005100de01b868f1ea60c12024c06b009201a468d824100120272024c0490012)) (q (ReplayFast.packedGroup 6 0xd3410887ff16725d5c3fa8440803b017400080af0a6e022421c82eb07ae00641de801d0446085484e865d061d0076044805d039210e404f801d01320b342a69720815f004402e801d0002027c999853e81570bac241409f80ba042400e408980ba0074b558088813301747f68226812b0f341ea8d308103197400c40738c92006202ec07300ba3162039c33f068e2dc202ec01100e60074040914b1962017407481c710ba00142fb801d008605441088a09046a0d04a524081802232c402e80e9000a0074c478bbd1252452c5d64073802232c402e85f7003a452c47140678bce03cc0129411040e09b202ec05d041e019c658801d2e6e09ac00481f30dd6060cb78808124722174431885b10ca1fcc3a89139104201cc04c8341122a31fc02586b30d7250e433f86790d020aec9cd841f003210fc43883bf012a161c3b283ea81330074b9b8bad287200641dd988f177902060338a87196101ce51b834114bd019e009824280bb32b41a08bda80b7039c1e84057ad5a4f1479a40318cc60062015c3c1003100a661e82eb187d0086008870f0ae2001414e847526023f2451783f90cf21a8c42f83790afa0d4c23e896305ae077c4ff98390bbe072c5888d7f0a85007600e83412ad900764de834f16e100469128010802b5cf408f81ea802300440188015003a11ec01540118022006400a8415004100560088015015e374a00ac0110a16006409980151bbe00a46f4403180ba004200ac0110a16007437286cd0dc61b9c36883d708f622940f1850500623742008c01100ce3792008c0150dca1b9c02b801100b6390c1d293452572382c0a58dfe80b700542e8805a8023015c00c8413002a0074008847b1ca2016e37186e709d214f2008c6e70dca1b8c00c8d57006e104c00a80571ca211bc39386d1311613a42e8801080af015c015c0190dca1b9c1eb805b0055019e373805b802a1b8c02d4057802a1b8c37380571c96016e2e8854680af007423d86e7003210342108e50802b007437286cd0dc61b9c368805b0032015c00a84ff00560f5c23d88a51c96103428d402b816210442058e3e802b015c02d801d002a11ec00c86e50dce0f5c015401580ae006402d8015005702ac0404015813e015c02d801d0d5e005439386e50dce0f5c22583a51df210e401592b92bc60a8c03380b500e637cc6ff809902aa0a1c6da8e16816b38840f18df6813f015c00c805b002a38ac20a8e2c80af1b9c37280570dc649cc00e406784aa093c711405780b6007402b88e50dce1b9400c847b0826101c00a80670d7a39342008249049e389cc538e2280cf00547164057927e38540338057029e3822033c0670031016e36686d100b602d46f28503013d02d637186e70a86142c02d801d0dca1b8c373893d07c60064472847b07ae377c6ed8d11065a00140e394e30835016e37186e7015e37942a184ef0a8e007437286e708f600641eb805b1bd102be00a8dd90dc61b9c0f18dd1020a5a449fd8dcf050a375c1398b310031027e37186e70f39017637186e71af500fe20680188053103c2098de4803b00a400e803f1bd2388c7288021015d00fe01f8727127e37a470c8155029e36b471b925f1c1900fe01f8e37002a1b8c49f925c80af1b8c37384ef0a8500fe02b801d0032027c7288019003a005437286e7015e37646ee8de1051a01742018ddf07ae110c22584391bc6373c22a803f01c209cc8c681a7036a37548b68de6815f006400a86e50dc61b9c208840b1c7e38a41eb844b050a37c41398b30813f375c70f840b1c4101ce00c85330a41015e6f48e5100431c9c00c80ab3152014c0f18dac803b027c00c80730042006400a86e508c600a46f48e2d00ae02ac0728081044622cc13583fb07f2184c27484ef1caa38340d9801d0c5e389c12480af08ae393cc56866b050102be14583d307a20bc41c08326803b1c9c36786cd0c6a00740a58dac813f015400a86e50dce088c459935907be112c09d4021805238da00ac021002a1b9437189a70d1a2b12010c0211eb1005601086e50dc600544d392251bd1005600a86cf1c92576a010c021002a3be404f40218032005437186e700423934205920880431b9c00c80150dc61054206802080cf019c02d8506815710542088e46813f006400a86e30dce1e742a180819c86104c72840738a22016e02d8ecd1bc1016e202840d1bbd00862a18e4a803b01446f74015803a0084369805b0d9a020418d839100e604f400a87270d9e1b8c373863907ee13bc27c85df1af651b472889cb0051020600e838b01024a846ed4081803a0e3c1c5807300b6005436786cd010213bc31c40819c26056c71a407380b6008400e80150d9a1b4c18f838b313d016e010801d00b60e4418380731c323834393814f029237a48b38dac80e7008402d8307003a0e4437286e3000a00a40978223158e3844702814f0292375c8b38df680b7008437286e31c6e001402d812f1589016e37286e304460c82010c0210dca1b8c562827a80531b943718ac480430054366859e803b0084014812f003900a601486e306521b9437382231c362b1c4e88219006e58e41b183591c5d00a681182d880431b3436986e300420a8414f97168043007409795ac803b1b8c3728ac50101005600a86e50dc6371c04f8e37072238641c58e3d034e1b8c00e8bf9002a) (q (ReplayFast.packedGroup 6 0xe410340a5802200e40e3809d013e021c6b4919b0789027e2f6870f022a021c04f841680234c0404e85ed0e1e045424781c710ba203c01c800300221274943857502fe00742cb81c306ea026c05296c108a1026e01c80870cce2282008c5ed0e1e045424781c710ca208442e880f010e00dc6b482090af2029c00880bf003a228404d917701e502fe0088003085e51fcc3590b10545027604e80bf0bda055c00e8f29006e056c3878115091e071c42e87fb0072021c07a81010af2029c6c68119078a414458b8d80820300dc42d913910ba203c0438d5d12920f1207ac09d0bda1c3c8a18114817f17b401c8f29010e055c3878115091e02fc0698099129d034e04396b2817f17b400e8037038e00e40438b172d5d027605f85ed02ae3ca438781150bda00e401b8713010e007424781c710ba02740218211031e2c5c6a988f301ce2fd204ec039013902fe04c8209007317b400380390e1e040405f8f292742045205fc00700720b9448e85ed317203d409e8221008e34c41fa86df0032464402d8713271614cc03780d3017e0bfc2e581a2827b111c13c41018a2a03d6c5c8007007200640e3885d101e464426a870f000a0bc41cf85ed0c262474988822b0a66120c2f480f501a20f2c0d3813d2e56495c0fa82370392123c27b801d083e40a486a90cd0aa60a4408041fb83f63302104c087082d081e0438c2083ff021c2ab41fd801206160438ec6824f148c8e388651042217440787fb0309016e04381fd0cda07f412d9655006e1c4c00c80250a662a6c33b8037024e07f438d886310ca1d444108341113629ac1a686b30d7217242e085850b0e1a041a3805a83fb07f4c47948a83fb021c51d9487006e049c2df8c2d1486256c8e38865104224742e092fd067a15f410e821f0ac200720e2c7490039063e13781c4824f049c0f58a2b01320b82093c34104b603a604c804a813f126424d86db024e063a043c5f70142021c0fe82a7311e027a043c087000a071c42e88290422181c054c3bd0031021e04381ff040e03a404f800903fa02340c782090276010c10891cf0151082604f820703fe07f40438009011a063c2bb85f701da010a103c1fd12f207f42574205a576007204fc09f000a081c4948205010f07f40434207aa72081600c81c710ba00140fe804304225f0418c834126a5080e101947f014a08920fec0b103ce4ce40fe820506820422102c1fd04ba071c42e8005046a085ca2581fd04ba071c42e8005046a085c990825d038e21743fd9051011200720fec0b103fa540a101c267052907f6058825d03ce071400481c710c61d441018177119a0b744f4820503fa41fa102c6eb003a16043e18018840709740ff81e7038a17c499c801d0406546419e4203838a00240e3885d0ff62f244fb905083ff2bec2fb88e3016225da011c023129200720fec6790b7507ee1a0817683f3157400e41b38db606ca04ac09502d107de1dd801883e7026424141f18a1e00620f7c02d066d079e2b880ae83c70a3c14c825683bf112405741d9a1e243b42a5903e839704bc4954181acde0062072c35f01ca0b0204bc525012d00460088180839300449f641c3802211b2036c01100d906d60088b108367004423b41af8022637a0b9c01102e506b600881fc8077004401d41a78022220a0d1c0110b21066e00892be83230044a6d418b802235020c4c01127dd061e0088fe48307004497b417f802211720bec0110c5103f600880fc816700440594179802213b20b8c011309d05be008830882db0044bf5416580224a5a0adc0112df5055e0089494827b004469a413b802236fa09cc0112b3504be0089340825b00441044129802252b2092c011265d045e008917e822b00443704109a05626e408f898881e7153cb0785c281d74bbc0a0849d09a1038600886db138902fe00887111f8e1b82003c7130032001c33280bf24520cb40fb4007803214cc02f80190cee032405f805f01421c4c00c80e101d65cdc28a832d02561a5400340eb953600dc108871b10ba1ed407580f30dd6084c54940f3985255ec6ac40eb84221c6c42e87b50682218c3a887fb0fe600dc0758a532af62aa2075c6eb15ea296c1dd88532cd203aca188e7e81c30064050805f01921c4c2c98037148628cc38d88630ea221743f986b30cf24e6c20f80eb01c228c2075c3bb087903865698515003a0cf40f540df819202fc108805f003219dc07080df2a0a1c6c42e953b01cf047c0fc8e9481c3032443040df803202fc38980c9065e01bc069c01124523bbc9a08546819b00641ce8463075d032699c805f04d103062938efd286902fe48e80a0817715ac00e405f814222140508713017600dc48e80bf00aa0f648f0802500bd02fe98880a08177109c0508013311e540a05ac5e704c207fc00e40af80221ca2050c05d013f00440c88ee901410176763805d06cd022600891b880bb027c02e80e9011202c400c8009159236dc89a885d0ff602ba044c09f01d21c4c058832d1a72623c389801907ae151c87780891aa902c6008914a815f358400c81ad311e360204fc0111dd20d9a04cc0111dd10226008833d29b6007202ec0e9147600643328713065a48940fb402994fe1fba00ec227013e022421c84830112006402e8001015e14dc28580990d5e0bac00e8d7300522f6c1dd832b1fd2) (ReplayFast.packedGroup 6 0xc2a38d7b037a02bc0438083025639f40378021001257541e082111f9a5d5c22783d6810f011c6bd8547037a02bc00c80130162398c0468eff00de028a023d875311e0244023984d07de16cc0438013059a0afc00c83a11a5202940378f12812361344b5988f015e4ce493c968501220dfa060c34500b500d60578035032a3d54140400380063f6a05fc00324d502d6001957c814b000c53440a380063352050c00317f1027e0018926813b000c3b5409b8006271a046c0031a21021e00183128107000c807407f800606aa03dc00311d501a60018d9e80cf000c5ea406380062eda030c00312dd017e0018a0a80bb000c5c8405b80062dea028c00316c5010e0018bc6807b000c56a403b8006300201cc00315d500de0018a248047000c4cf402180062902008c00314f900260018aa6800f190c00c400589320072001c007004200dc0048011000a008c5e48b6d0076071c42d9139000602640098b8900c22e0c3438bba80070014010801100462f2401d81c710c61d440018bc32c322f12002c0050047623c0034005804600840018005059e218c3a880110682325401c9005192d00e600480370022004ca9c40058022002401b800300b6001432786610d3a004c01c40238022001c010988f11e5004602e8023006e002400881c710ba001cb9b891d042201740c785230086219441088630ea21e943fd87f3000a0874223826b0042000c02d805f00a2018c4768bb90d661ae42e085c90cf260940f182bb0afa06a49cd856107d2107c00e8763087e00f48284063806e002400881c7000e247402e818f008608742f384470526559413b801c80bf1a843598b8d0cf62e4a02ec099000d010e00480072de2002400380210e26008c0128592804700440e3885d001224741088023031d00460048007006e000c06f83812de2004c021817700c600dc004817700060084b23891d042209ac02d82cf1f12218c3d28341198e333c48f804b181e01fc11696530022096414680e48087002400185e7123a05ac389805f00060084b23805b1d76218c3a886610012037c00396f1123a084402180510682012c291821280a300dc0048013000e5bc425585e70042000c5fd924503d60a4c1db801c808708b40218341200a2d92021d005182500e601b80090bce000c003891d02d61c4c194800f0042240c13a837700b6306486b824b21d500260038037004206140468009059a02c40c88043010603fc0a88a85014601441328f4303b610aa004c009010e07ea005c579014e0a0c0059403044a015402882031b190026010800300b6198416788630ea21abc0438c2100720d040048cbe807340145f7400b8bea4744133807b001500de01080070e2600dc01281fe806f021c2ab800701620084001891d006e001c92b8ae32de22a0a01bc91d0042001c389801f0322019a010c007311e00da003c2090bce62e44bb8007019201a401c8021000e03240e3834110ca2084431875112ee011c00c820900ba272457a896d00fa004c02581d5136500e601080030eb9001e0108003000e1d7402d80190cca082401089770006027401c809b262220341dc801d0182544204ec1c70682219441088630fd200dc00c807d0026012c98883c70772018489581d50ead026e001803700420d04067875d069e3cdc0cd91d32ac900e601c82a70422008401b95110682012c1e385230dd6084a031c341231d00e6104851504124c4448e89772b56111cc5c800701a2016c00c866504124ce401b8003059e21743fd85330bce4c4472f83b900421c4c01c853d13e2447a02ec34f0041013603b92ab01b900860438417009a25dc00187132a06004c2c9805d038e218c3a8802113d1018648e93112b5601f422398b9000a1c4c8c8804701c203448db92e52ed6196c031404d809a017603080ce809b000c02682a727aa016c389805d06ba017e196800e80bb000c02d89830eaa1dfa026c00300b6021c0648037009a01745f78b5d17ea1d545ba405d819200dc00185e700be0982026c0a10a2a007405085e7019200dc001805b03d601344cd89a113220a4c823404d83d6000c4bb80a11ff2032401b805b0e2601345b28bfb179208b48238523001e217419487fb002602d2026c01d024e00ee001805b16aa2db43aa8bc2807350d4258801d091e289a010caf500310046327822d2486411a004d0051981000e043803900ba021c01c809f000600e405882088007000c17382e50dbe071c42e870f007217b404383c50012105c0088043042200ec1128055009a61b401083411926008e29180e680432194410808717822fd429182930b92456400e401180720612004c03903f9000e01c80110006002438988e302050026008809d0e1e2862001c5ed002202743878115038e217440780050072021c38980211b1e000c943809b0046040c00485b30a8a449a011c01d091e5b04c354003813a0084389853d007217b4001801101a600dc0438d8f04461c3c0bf8115091e071c42d913910ba203c0028fc90b2e4294154802306c50086001809d0e1e05fc00885ed014a00842cb8a20814b1c3c6864021802202740e388630ea21c3c002803900b6021c3898103001202647e480210cf22d2cb3c8dc88023021c01c8011013f026420b40118072004404f80a5078a027401c8087017e160c79840bf806e)))) (q (q (ReplayFast.packedGroup 6 0xe4469594e9125d019e00480310102074c175888680730024000803909864b82030c58106c5011658480088073489400480011fda623c15e807d00721b5c36a86ff0e021c74022806100ce131430591e71aee088c047893b06c61604701406180fa13440668d7d107a014c11e860f1d66036a02cc061158100e600482bd311e02bc2ba8909001202bc2ba807d057a3fb4241803912f6618a01cc0091fda00040578575057a12e405e84830122032c05f8009057a15d424180391fda623c06284672e4218dcbe782b1014a014c0b3808500b1034e004823f02521b6caa6406180c2037406f8ebe817f002415e930b2d0a49a49fc974e817b04b4757407380121b6c4b1954c80a70024175807300a501a603481d8813f31aca44409ba8ce0022045c00901560f5a042d0a101da4272034cc0701da021201cc0ab0013002404f4021811601a2002d17d0009002601c80210136120a002c0050011026e0578579013502de05d803c816b170458392748153144c5708e58814315f42c081c4812737f40498d76811f3ae47f9814b1f39021e06280c3017a017c7484085a1f241042a590f481073e4c7ca86b11f0901ee031807b003901fe87380ed21d101f6c08988f013501a6047808680c3412c75e814f1fe9017e0ed8d66807f01ac057403d80ba00740388075201500e604c809a806f00ac1a180a90236279a019d84d0132020c00085d7013261349708082804b01740fc4023a44a3daa00fcf1712823a72009c6330c720ab4094400380060044380985b0f6e000c10680108007000c0118013065a007a011c5890021000e0018ac48027000c9df8ac48013019c0fc40038026000c04080090169007e00f803e8013004c0018081001202fa009c0110b1204da008c0690142004402f809101c200f2008c069014200cc01189a701c24efc0128013002100964d380250142038401b835100c1008e034872b068e008c1a4803880d3017c034803300e76044039807d000e0cec0488acf157e22ac532407db0220bac0488abd155e2b244558a6280e76044070808106760bac6d980911b8a22ac65f405f80be00cc9df804f153602046e0406980e6013c034407380d20bac0398fed000e038475a406980be01a4626807385d6014a034cfed00d229e419f8a6480d300cc02f8fed010201a41758d07067e32fa034c483079e370202fc6af006600c424183cf0585014e029800701c2293a029ca510102312a027c07301c22a6a019c0850142269c03980e100fa2a6a00fc7710a6a131c2ee91df1ed6013c05080530036007c0a1870f0065014e3b8946d0a6a177426391df1ed6013c0508ef900a601a400180b3097615bc02f847b07b607bc1d58143030e0c44b88405fa3be3dacbb1805f03de60ec0a0406980fa0f3c2f59364809f14d42ee84c723be1dc47b597631df215bc0398007000601f40348199019e01fc7de40338a6a177426391df0ee23dacbb18ef90976014c01983d5009e5ec40018c4f01020182019c5dd28da00cc08781150bca000c1ed80b308f6017e2258c4f032e017a029c02d0b2e050a01fd1df00a651b40698eef007e43dc23183a51df216dc8c380e7016e13e412f40d3a3be014ca36856f01a603947758463074a3be42db918727c239ac24b80e7016e13e4082810b024204ec0fc8eed26962efa073c4971cd64f842ea84590276042a029c56f23be3bcc07a910501ce36f40ac815321f617547e1901508c60e9477c918708b2441c260810500a604840c6910103f2152c82140f5a3be3bcc84c84c702aa3f0a00cc419003103ce20e801881db101c00c40e788160062072c409003101be037801881c3194400c40df880a006206ec41300310366294801881a7105400c40cf87ca0062059c655003102262a4913e803b157c00e40878ac6007203dc599003901d62d2801c80e316a400e406b8ada0072033c5690039018e2b3801c80bb127c00e405ba88e10aa02bc0490011014e029807480a3070403840438122153201dd2e10011008e01180870b25008e01d80b30006014400e802300c6026c04c81eb0b02467c07f80a10032195402e966f0a8219e4021881f26aa28242e0850b1a31008e028801d0076026c0f381eb004601ac021405180a2022403140518166000c01d807b0872033c02d809b013e15b404c81eb01a619e4c4e91d104ca4d5421a843301ba1f6406c806703b605d41be8199094a00cc0d380510246015c02140dd886602642b68acd1e0a05ea067c0630166000c01d80a10cf6033a069c0b30006033e02e801881834c548de980c816702cc04381f3013502ce28a803b03d602cc9c6801c8047623c01140258122009205fc0bf006d02ce011973700c60604c47804280470304011405d8caa00ec3598843227221143f983bd022202845cf8211019e1abc069805d00b61a5c028870f08d202ca069c35700b502ce06982cb0165034e2208284819f1954c0286bf0f3d032e25b801881930bac04340ada55e2124056815502923a141238e86815b02b41298f64814b0bac11140a39cde09347cb409d822e03b2048c5c7010d02362d3801c810f027c010c09d0013002423d800900424df42ed80ae80430024a2384790902032c1668009013212041858479065a0082026c44d015d011e009804d087500860898d1320a9002602380190026) (q (ReplayFast.packedGroup 6 0x2d2475797271d6e2bc41c582f2808f0024009834f069a007c1928039025625d44bf8e81026a60b47ba4033807200cc9158043825600f6018806f244a3a02019c00900260d341a086af0002007c192850b15de284416f948909065cdc2ab4027b0c6009a016d5590025009e84b909501da3ae200fc013069e00e400f812b004e04244af806f01e239d2013c3410025007e05881f300125aac0048039003e00cc00482eb00720f5c82a839b04464a8484a80271d71007e00482eb00720244108801f06c600f41cb839b20764a8415082d1007e361401685810132380a01ec009007200ce0f29672805b0f5c8788ef1004f01bc200401fa0aa0594bab40138012007c0098039000214fc019802d025600f4192802723be0f5c8ca82eb0286010c0378e811cd200c45e9813516c1010e0048039003e009c1eb8001007a0c94009853f0066072c51a8a33148628a405480632715009e004803d064a00e4016812b0026000429f80330396009c51a8a331486010c51480a9026a3dbcbb181452cfe01ea013c009000200e4016812b002614fc019806f004e489473c4027801201bc000803d064a1c7401c802d0256004c29f8033244a3a0406f8e7b30c606bc1d18693004d00f60048039005a04ac00980010a7e00cc01e8fbb008601bc9128e748087007c01c977e807b002401c802d0256004c000853f0066477c73a946700de28f4b718a35019e3ef2016c009002600e44f08000804f007c0098039010201bc5d88bcf17822d740fb871480475334beb401f8012004c01c800103ce14fa009c0091fda0024013801314760bac000801f09ce14e438185e7022a043c3c54013804e004c51e85e3001200e40138a330056008c000853903d6142c060895b2d5600fc1148a308027002400f800109de139c38185ed0025009e0048001003e14e40218fed06aa04fc01680270036043c0c48009003e3fb4000853909d6010c037802318720d5409f848323ee3a0438184e7021e04540239403004e3c5c01c816d1d6e02c4022803d110d011e0048fed18721c0c01c85e502da468c76a83f1045a0802021c00905d6024403780230002007c27584e70a7207ac01c8fed18724d2c78b804317822fd42c0801d01760f5c5d881f71e05010e00482eb012201bc01c803d2d560f5c1a18f02807b002403780010a7207ac01c812b009a3a0478180af13ee0d0c2c080ba80470024000801f09de139c7f6802301020384018803d05d604dc5f7403d809e2fc47a88392804700247f68001003e13bc2738023009e2a6c7a883930165008e0048fed05d628ec00381371479007e0048703003e00f4a368fed0e42008c0f081db0722017c02380d708ca119c28480d300e6013c175805b04463adc51e80071475008e01e801f00123fb40008539004603ec1cc80430906021c8d4817323d2041c028404380123fb4021402380123fb40008539008e008c75787970416553423396ab0909008e0048047000214e4011839900b2013c9ec848a80b300247f680010a720244b55968526160dfa023c009000214e402340238012000429c8023008f5aac97340238012000429c80b928da011402381eb007218dc02782eb059a5aac057822301165ca4035805906c616041198022807b002400f8703007a01bc03881e11f823fb4390805f2522035c231846701a618dc07b82f316bd01c60048001003e011c81d803d00de14e40f587030a1600e47f68721109204640308eaf010a09441c58045017204c41798f1916ca2d543968af91e2e01c403a91ad0219021600480010a7200e403680ab0ed9018601c9670808f01dc03c8422807b489400f8047007a00e4ab880611e1e4ae4b9b97bc80c300e4519802b03ee28ecb9b8a30807b011c08c801f031a064c00481e1039a00e451980010a7207ac3818fed0e42017c94880d72d3e00f42e28a42808f00243818721003e212402380d700bf002400085392d5649a2023c009000221241c6801f03b6078419288950a7207ac381805f2d3e290c57e8e3b08c61424069805d00e61604011d0c71479007e00480010a7207ac0238023064a018469591891f8221fc042801f011e256a00fc06f01f249a457e80af1e9a05cc00f80ba810b0024000853903d6011c01180611f820e440e6803902560214047806f00ce0294c61408f8012000429c8061007228cc8c48d2b03d64b4c07c926901223d34521863d016d018600480010a7207ac01c812b244a2124026808503a201840338694810b00244ad808100622664175899c80c339b406e86fa809b002400085390072077c0454023807204ac0118009007204ac00085391a5646247e092d301f249a404882eb257a3d3405b8223127601840474047801200e409580010a72011c05e92d310f5011e00480390256000429c81eb0a160c9405f82eb059a011c026937d04fe33dc519895b147600ac060404d80120004be784670076011c166944f012214e40f5850b007234ac02d80f915fa49a40db8445009a02ecbab80850d2a28cc57c8a42810b00e4095806f010a019c00f40bf8012000429c92d3007204ac00480010a72120c91292e1109211240278f0901662a6c0408bf0816702cc0188a3a809f013c5fb8031147902f608990550376062a051c15f014502960048325010a39b47f7824d23c63e0a042c009064a) (ReplayFast.packedGroup 6 0x15d40758011040a00bc1808cf68023024400480410216120c091853f009202dc25e80591d6e416436181710162453c35d8011198a033c09a4059801a02dc0d6813d00a500be004802e80a7003418081b5017d00de00f800c805f024c06b4027804e16d4506402980de489473940278566052a00dc1310111004605280e5039d0036083802f0052032400681432806006c04d9833303202ec61c802701223b4c01980f101360324875807f00222ca2013c4ef004d00a6014802f81660162014c00d028600bc0a280d5017605342c793e700520fe41aa983b02e6270c03d8515165201a2014cc390019009e1fe83ff005e03540a3400f869602bc0358992801b00a4006988f01e50036912809b01760034014808500fa014c06180c5047e0ffc00780c1098e032c08583a901d1003e006809b00a6030c11f800f0052021403e8091019224dc8f48f6b00fa02ec06283ff010a131c42580cb004e01fc07d80e9048a00da029c09b01760034014807d01ba030426384c500a6033206ec09b005200340428f6b0176021403e81e9098e03741fe80cb0216122c233814101d103766be80410471030601480851ed500360148085244a0032014c0bb138600a409592250bba3daa014c573270600a203fc07f1dcd00de7458ef11db63bac1c284dd014900a601480bb1386030400485d10bba053c01b810100de3dac47f8e8b2ae213748a78eea806f002401b8ee721ce0374875414f817617747b580bb138601b43be4029829e02ec00485dd0051053e004803682970adc54d4141826a003c0df81b90c36436201cc039201a018a041ca9b01d21a54041413f81ae0bec09c413d85fa05f209dc013011f00ac0fb808e8003000422f400b8002002a004c1cb001100a60008028826f08340044135800211fa098c2f7001104b600096f28253000496041278002369a091c0010e620022090c00102b9046e00089a480cb0004032411780020dea089c0010f1d04460008780821f0004356410d80020b62085c0012421041e9e08008820b000450b410380020a0a080c001062d03fe000933081f3000457d40f580024802079d673001103c60008a5481db16e400440e980025362073c001305d039600089ce81b7240400440d7aa360022069c92b00110306a328008817f46d400440bda596002205dc725001102e638f8008816f1c1400440b38e060022055c001148d02a60008a76814b00043ab40a3800229ba04fc0011701023e0008ce8811700044c54087800233fa042c00103d901d60008b8c80e700045c74071800228b2033c0011715018e0008b9280c3000416a405f800229d202cc7210011015e0008ada80a3000462e404d80023182025c00118bd012600096f8808f00040048031171e02041758b8a8077036401580f280730004bc996f6806f00041bb400580fa4f0c002403580022242019c00118c900b60009502803f00041934013aa720006004801f007200d4095804700020c942858049002600b404882eb00ae5f3c01d9225059a012cb9e867900a224bc100888713ee1bdc019803701760c542808a808067002401c8035008e0124009802d059a0004912812b00965f3c028892f00ce015c29f804d00de3c0a009c049007200d40958047002600ccbe79225059a012c028811f125d00ce009834f006600d44b680128093002401a803300920bac4c2402d807200d4019802c809300d402380130092085c4a740498092088c01c80350256011c02c806701ba48947374059844600e401a812b00c2004a024c223007200d409580130092017c8ef989900b201863ac8fa480b3002402c801f007200d40958047064a019c0518255247a3e6a02fc039006a04ac0238f9f00ce427202cc039006a04ac0238e6f00ce3b12024c03526fe004a01ac09900125aac00480590026047c024804706ca120c01a82eb0aad016601c848315a200d600482eb008e007c01c97cf244a0b34025876d2806014401a838d23de33da01ac2cd2f9e00d49be40518012007c19289f280970024166801f244a011c19294611dbd012602480130066321a024c04908e6004a024c00905d6024402380132f9e00ec33c806b00960d0402482171905012e0048039003e0c94000850b2e7a30946ac86f70d6d0126004801f064a004c000850b023e46ec40187bb2af2309c57c8c28808f00cc54d80470132015c91540478026096c02480090026047c000850b00662a6c01f83410122012c57c8a6a806700cc023973700bd00ce01980392a1e004a023c05f00a200cc01c8061008e2cb4058812b110e0162030c0510026085c023c051006201bc13e800900a200c401c804700be1abc00f83250eda500c91480b106aa4b4c96b405f808e0c72028c033009300e47228012808f012400440338026047c0098341069e00cc023805100be02c404c804b0d5e34f202fc039025601660d0805a80a30144074895e80a3014402c803f12bd0166009966310061eec0d2957880a3002400f83251489011e02380090026000428580592bca1ffc416834f003e0c9402882df12ba027c4d6405b806201bc74040598d92011c028c00900260d3c1a080010a16096ca4489c0808f1abc04c80b1090500ce01992fd0012000400f890100260d341928039006201bc02381e50ae64e0c6a78e810ba255c40308f17229e))) (q (ReplayFast.packedGroup 6 0xd5c00d8b77002f005c01892251091007600e8bfe8043008401940158002036c0f585250166004400a805d022a17b408d801b8c96000c426401581b607ac0598581276a206c40c87fb2272491caa883b90236006c2f681150172138c272804c8023001401a400980aa0034004800a800301540098005001a00040f5800b002200e400a80b7004a018c2c182630dea19e400180750bda18cc1f18022804b00140068015006a00040f58491000a002c0068039016e00442c182630dea0d5c44f8679000620745bb88070462137a00acbd7014a0d5c5b74001806e00540068001003a00c4010d64d00e100069128000801300240094001802a0034000801d84e201ca000c055001600740098071023a01bc000801f01625bc41eb803c803f018402d401d816e02e42ee8055002a00341ab800b02322124bb1921f0211005602a800b000a02644fb401180aa00540718bba801b01540058005003e07ac01b80b700222ffc5e280731536149400e81d717a601bc05c8025004e00340408bf10bca310c753802100a60722006c01f001600dc0088a9b00de009408c92250019009e0028bff03d62fdc56f80a1090500960028bff002e043c7e08bf7009e000c78c401180aa002c00f81eb0022004c34a811d0a4a00a40004011803e004496f970d004d007627081492795004602a8005003e07ac0088bc900c600cc29280288023002c00f81eb02320094008802d150249d4035805d0afa00740fc8ead033e049c718402d83d608bc0164011804a007c0f586f5002200b60528a3500530ae401740118de600940088028804b00dc05b805680231bcc002801f03d615f42c0806b00ba009401680170222049c08b801100d2322c51e402d8016007c08c8ead033d00a602a800b003e07ac08c8029039a075c9ef8013013e07dc05a402983d6170c41287d3005201d400b93df090500a61c4833f057228aa013c06100de00c49c1805b004e3b9200fc0550026002c08e809901e9006e00b958500e9002e02a801f0016001407f801b00ae00a4009806300e2011c03780650086015403781a1005a017c01e406580aa00dc0f5816315f2120c0858113024201ac9c340578a1602e2014c33f001603fc00d8a2b00fe068403680648037006c005806100fa015c038805b056a01e4014407d8036018403f92fc80b7015c03882b500f9006e88c800b8016006a01ec0550026068478180b1011d00b602a805b2de204aa005c00b01320154095803d06d1002e02a80f9000a120c01688850016029c2bc8103002e0ed203fc2b900fe01e403e407f857200c402d92a11f6d01f603780311dc901de02a801280db0154036805a80ab623c016404da0de41d406f906a805f075c3e8938880370d1c0264003806e006c30986790d7a000c029943f00aa06cc3384003803603b433c861300ee1af407d8037244a01f405b80b9218e1cb4186802f030604bc00180af0a121b6c85740038a7e623c07490770006032a03ec01b006e19e4912861300ee0384076806f01ee3c5c029872d1df5017e27a91df1d01006e00d867b2e1e0d1c00d4041819e447a00dc01b0cf6010403f8a9b0156032405b80a900e202e42f1850b01da001c02f80db309a11ec05280131082028a02fc0070bc6017c041807d014a033c348408380be142c009853f023e025c84681c5014501fe309867900ed010602086131ef6007c01b808300260364037804101c2184c78a93e51e2e1cb477d8021024a4ca2020c0830026038433d861300fe01cc08f806f0512186c06780a501b6489476a8e812ce2010411d407f8106004c07080c9003e02e403f80a50a7e033c23d83d7011e444a03fc08301b603240098679010a019c04380ed00fe04ec04b81c4810b00ac03fc06f01920384309922500fe3c0cc4c9048810701f405280cf01c2184c0379863244a3c2a03fc61300de01dc07b407b8056004a03bc46307c20fec1d8866e809b0d0402640158a4a0052002c005006d00360ee800c80d305bc0064055860e0032029c3010019011617f800c805f0c0c006402185f6003200fc0b7006d006e00682f1003d005e05e8129016202f42ee812c802301dc90d80e7036e0672004c00513ee042408e8357000100160698021001a00bc00291a500fa002404892251fd6048c241810b091603bc065805502b603f400b801b0022138c06b830100da01a2008c00d000a00240488055002e056c00d91a501fa00bc9128123019600447f5848b01de042c09c805305ca01149b18069832e33dc0744055805e001405b86db0dba014c02a80d709d60c8a02ac00d005e014c0488009000a042c2418123244a01f405b83030a121ce403680b119ee020a022c02f244a048c06580090122042c2418251016203a2017c00d000a13a42d7817905f6035a010c0090122077c2414017801a023402e813e8023001403e9311002256ac00b965880230014988891d00aa51bc004809101a2120a002c0090a7e01a400891df0092002425d84c3005e00840028053008a0942017c00d0022131c25d806923be012404880b700f6503c05f802f26ce06d4086825080f70034004809106020c0c1288111015901a60068011016e01a425d84c3013a02540b480c700420bec0174069801214fa02cc11f0025004600680490012024405b853f244a048c241810b06aa) (q (ReplayFast.packedGroup 4 0x2c1a08050800f0d1c001400580aa004c001811f0006012410b81b1105e20c440087bb05de1b2401584b48007012400580032a7e0012001c00100aa024409b808100062f245fd802b0bc6036441d805501222f24923980d0011000e09b811b001a000c379803700de02dc0028081070601dc01580d92586001c9d7882f0f061f9c439880102c200643979247096204cc1f1857d1e96003a006c0550006178c040941f10e620a403d85fe801300fc4d04005800a002403380c900e60184912805a801301540388047002600ac00281050c0e20bc3f5806f0075001e2f180070006033c2ff93cd0c3d0016002800b00c6019c000813700ea1bcc001801500aa01c4033813700ea19142f18013001200443ff882d106e1dbc3018621013e0914058800d011604ac950811d1d01002602a8013017202cc05298630011005602a807a80230154009850b248e00fcc06808a801b015403380710026489402a86450c2600ac0378f0331620f5c2258fe080170324000400983e20102000c055000201640054001806e000406d81eb00160464004800d039a075c0398483244a4f7c00f400d80aa004c002800d00420074008800101b607ac292800b023200540228023002e006c03a4023800a0034010801d002a0114008800101b607ac292800b0232) (ReplayFast.packedGroup 0 0x3068e001409b8000800b00140018341009500160018005000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35925 : (runProg 6 (evenMask 217) (s35925,get4 s35925 0) p35925).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4133 := (m.poolC true [19, 28] [2] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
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
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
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
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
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
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h64 h76 h84 h90 h93 h100 h104 h116 h117 h118 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u40 := (R u104 Z2030 104)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s35925 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3713,Z7224,(R u1 Z4 1)⟩,⟨(R u65 Z843 65),Z5037,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1817,(R Z5417 u90 90),Z1817,Z1817⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z6162 u116 116),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4067 u93 93),Z7494,(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1126 u94 94) u118 118),(R (R Z5127 u84 84) u100 100),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u104 Z2076 104),(R Z5535 u93 93),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z2834,(R Z6746 u116 116),Z2834,Z2834⟩⟩,⟨⟨(R u1 Z398 1),Z4362,(R (R Z7757 u28 28) u116 116),(R u1 Z398 1)⟩,⟨Z1372,(R Z5225 u93 93),Z1372,Z1372⟩,⟨Z2237,Z5633,Z2237,Z2237⟩,⟨(R u121 Z3046 121),Z6860,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z651 u93 93),Z4931,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1606,(R Z5341 u90 90),Z1606,Z1606⟩,⟨Z2404,Z5778,Z2404,Z2404⟩,⟨Z3430,Z7068,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3762,Z7274,(R u65 Z25 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5067 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1893,(R Z5449 u100 100),Z1893,Z1893⟩,⟨Z2635,Z6386,Z2635,Z2635⟩⟩,⟨⟨Z289,(R Z4154 u84 84),(R Z7550 u116 116),Z289⟩,⟨(R u71 Z1163 71),(R Z5151 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2123 121),(R Z5553 u93 93),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u117 Z2863 117),Z6780,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨Z459,(R Z4411 u93 93),(R Z7830 u116 116),Z459⟩,⟨Z1392,(R Z5252 u100 100),Z1392,Z1392⟩,⟨Z2253,(R Z5671 u100 100),Z2253,Z2253⟩,⟨(R (R Z3119 u116 116) u128 128),Z6887,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨Z705,(R Z4951 u90 90),Z705,Z705⟩,⟨(R u1 Z1666 1),(R (R Z5358 u90 90) u100 100),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2435,Z5816,Z2435,Z2435⟩,⟨Z3509,Z7088,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3825,(R Z7355 u28 28),(R u1 Z42 1)⟩,⟨Z969,(R (R Z5086 u84 84) u90 90),Z969,Z969⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),Z5486,(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨Z2668,Z6606,Z2668,Z2668⟩⟩,⟨⟨(R u71 Z320 71),(R Z4261 u90 90),(R Z7596 u28 28),(R u71 Z320 71)⟩,⟨Z1206,(R Z5176 u84 84),Z1206,Z1206⟩,⟨Z2171,(R Z5574 u93 93),Z2171,Z2171⟩,⟨(R u57 Z2940 57),Z6802,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z541 u76 76),Z4582,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u62 (R u30 Z1507 30) 62),Z5296,(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R Z2291 u76 76),(R Z5692 u100 100),(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨(R (R Z3261 u125 125) u128 128),Z6913,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z745 71),(R Z4973 u93 93),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1726,(R Z5376 u90 90),Z1726,Z1726⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),Z5854,(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,⟨Z3575,(R Z7134 u28 28),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3861,(R Z7449 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1046 u53 53),(R (R Z5108 u84 84) u93 93),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u104 (R u71 Z2007 71) 104),(R Z5518 u93 93),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨Z2684,Z6718,Z2684,Z2684⟩⟩,⟨⟨(R u7 Z337 7),(R Z4291 u90 90),(R Z7703 u116 116),(R u7 Z337 7)⟩,⟨(R u57 Z1242 57),(R Z5198 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2212,(R Z5597 u100 100),Z2212,Z2212⟩,⟨(R (R u121 Z2964 121) u125 125),Z6832,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R (R u12 Z571 12) u28 28),(R Z4908 u84 84),(R (R u12 Z571 12) u28 28),(R (R u12 Z571 12) u28 28)⟩,⟨Z1574,(R Z5324 u90 90),Z1574,Z1574⟩,⟨(R Z2345 u125 125),Z5742,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3359,(R (R Z6999 u28 28) u116 116),Z3359,Z3359⟩⟩,⟨⟨Z798,(R Z4997 u100 100),Z798,Z798⟩,⟨(R Z1764 u100 100),(R Z5395 u90 90),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2507,Z6002,Z2507,Z2507⟩,⟨Z3647,(R Z7192 u28 28),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3722,Z7244,(R u1 Z12 1)⟩,⟨(R u65 Z851 65),Z5049,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1826,(R Z5424 u93 93),Z1826,Z1826⟩,⟨Z2596,Z6202,Z2596,Z2596⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4083,Z7503,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1132 7),(R (R Z5132 u84 84) u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u104 Z2080 104),(R Z5540 u93 93),(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨Z2850,Z6753,Z2850,Z2850⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4374 u93 93) u100 100),(R (R Z7768 u28 28) u116 116),(R u65 Z421 65)⟩,⟨Z1376,(R Z5230 u93 93),Z1376,Z1376⟩,⟨Z2241,Z5644,Z2241,Z2241⟩,⟨(R u121 Z3056 121),Z6866,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨Z657,(R (R Z4938 u90 90) u93 93),Z657,Z657⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5345 u90 90),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2412,Z5790,Z2412,Z2412⟩,⟨Z3445,Z7073,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3776,(R Z7288 u116 116),(R u65 Z29 65)⟩,⟨Z917,(R (R Z5073 u84 84) u90 90),Z917,Z917⟩,⟨Z1899,Z5463,Z1899,Z1899⟩,⟨Z2655,Z6506,Z2655,Z2655⟩⟩,⟨⟨Z294,(R Z4168 u84 84),(R Z7578 u28 28),Z294⟩,⟨(R u71 Z1171 71),(R Z5156 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2131,(R Z5558 u93 93),Z2131,Z2131⟩,⟨Z2868,Z6785,Z2868,Z2868⟩⟩,⟨⟨(R Z488 u76 76),Z4434,(R Z7852 u116 116),(R Z488 u76 76)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5258,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u12 Z2257 12),(R Z5678 u100 100),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126) u128 128),(R Z6891 u28 28),(R (R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u7 Z714 7),Z4956,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1694 65),(R Z5363 u90 90),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2440,Z5827,Z2440,Z2440⟩,⟨Z3519,(R Z7097 u28 28),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3829,Z7400,(R u65 Z65 65)⟩,⟨Z976,(R Z5091 u84 84),Z976,Z976⟩,⟨(R u104 Z1961 104),Z5492,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨Z2672,Z6626,Z2672,Z2672⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4268 u90 90) u100 100),(R Z7616 u116 116),(R u71 Z325 71)⟩,⟨Z1217,(R Z5182 u84 84),Z1217,Z1217⟩,⟨Z2180,(R Z5579 u93 93),Z2180,Z2180⟩,⟨(R u57 Z2947 57),(R Z6808 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u12 Z547 12),Z4619,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R u62 (R u30 Z1515 30) 62),Z5301,(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨Z2295,(R Z5699 u100 100),Z2295,Z2295⟩,⟨Z3322,Z6923,Z3322,Z3322⟩⟩,⟨⟨(R u71 Z751 71),(R Z4978 u93 93),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1743,(R Z5381 u90 90),Z1743,Z1743⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),Z5861,(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,⟨Z3609,(R Z7143 u116 116),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u12 Z155 12),Z3866,Z7461,(R u12 Z155 12)⟩,⟨(R Z1070 u93 93),(R (R Z5113 u84 84) u93 93),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u71 Z2016 71),(R (R Z5522 u93 93) u100 100),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u117 Z2758 117),Z6731,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4307 u90 90),(R Z7734 u28 28),(R u71 Z361 71)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5205 u90 90),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2220,Z5602,Z2220,Z2220⟩,⟨Z3018,(R Z6840 u28 28),Z3018,Z3018⟩⟩,⟨⟨Z609,(R Z4915 u84 84),Z609,Z609⟩,⟨Z1585,(R (R (R Z5328 u90 90) u93 93) u100 100),Z1585,Z1585⟩,⟨(R u126 Z2380 126),Z5755,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3380,Z7042,Z3380,Z3380⟩⟩,⟨⟨(R Z805 u76 76),Z5007,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1787,(R Z5400 u90 90),Z1787,Z1787⟩,⟨(R u121 Z2541 121),(R Z6022 u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3656,Z7199,Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3737,(R Z7253 u28 28),(R u1 Z16 1)⟩,⟨Z864,(R (R Z5059 u84 84) u93 93),Z864,Z864⟩,⟨Z1833,(R Z5429 u93 93),Z1833,Z1833⟩,⟨(R (R Z2612 u116 116) u118 118),Z6294,(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩⟩,⟨⟨Z247,(R (R Z4126 u84 84) u90 90),Z7518,Z247⟩,⟨(R u7 Z1141 7),(R (R Z5137 u84 84) u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2086 57),(R Z5544 u93 93),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u117 Z2854 117),Z6757,(R u117 Z2854 117),(R u117 Z2854 117)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4384 u93 93),Z7800,(R u65 Z428 65)⟩,⟨Z1381,Z5241,Z1381,Z1381⟩,⟨Z2245,(R Z5661 u100 100),Z2245,Z2245⟩,⟨(R u121 Z3060 121),(R Z6872 u116 116),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z689,(R Z4942 u90 90),Z689,Z689⟩,⟨Z1649,(R Z5350 u90 90),Z1649,Z1649⟩,⟨Z2427,Z5797,Z2427,Z2427⟩,⟨Z3489,Z7079,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3783,Z7294,(R u65 Z33 65)⟩,⟨Z940,(R (R Z5077 u84 84) u90 90),Z940,Z940⟩,⟨(R u117 Z1909 117),Z5471,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2659,(R Z6538 u28 28),Z2659,Z2659⟩⟩,⟨⟨Z298,(R Z4191 u90 90),(R Z7586 u116 116),Z298⟩,⟨Z1182,(R Z5160 u84 84),Z1182,Z1182⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5564 u93 93),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z2885,(R Z6791 u116 116),Z2885,Z2885⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4478 u100 100),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z5275,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u12 Z2261 12),(R Z5682 u100 100),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6895,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z722 7),Z4965,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1701 65),(R Z5367 u90 90),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2446,Z5837,Z2446,Z2446⟩,⟨Z3548,Z7107,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3835,Z7412,(R u65 Z69 65)⟩,⟨Z983,(R Z5097 u84 84),Z983,Z983⟩,⟨(R Z1975 u118 118),(R (R Z5509 u93 93) u100 100),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z2676,(R Z6694 u116 116),Z2676,Z2676⟩⟩,⟨⟨(R u71 Z329 71),(R Z4275 u90 90),Z7631,(R u71 Z329 71)⟩,⟨Z1228,(R Z5190 u84 84),Z1228,Z1228⟩,⟨Z2187,(R Z5587 u100 100),Z2187,Z2187⟩,⟨(R u121 Z2952 121),Z6814,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u12 Z553 12),Z4667,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z5314 u90 90),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5706 u100 100),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3335,(R Z6936 u28 28),Z3335,Z3335⟩⟩,⟨⟨(R u12 Z771 12),Z4986,(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1756,(R Z5385 u90 90),Z1756,Z1756⟩,⟨(R u104 Z2485 104),Z5958,(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3618,Z7154,Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z164,Z3881,(R Z7472 u116 116),Z164⟩,⟨Z1082,(R Z5118 u84 84),Z1082,Z1082⟩,⟨(R u71 Z2022 71),(R (R Z5526 u93 93) u100 100),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),Z6735,(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4312 u90 90),(R Z7745 u28 28),(R u71 Z365 71)⟩,⟨Z1341,Z5213,Z1341,Z1341⟩,⟨Z2225,Z5615,Z2225,Z2225⟩,⟨(R u57 Z3022 57),(R Z6845 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z623,(R Z4920 u84 84),Z623,Z623⟩,⟨Z1597,(R (R Z5332 u90 90) u93 93),Z1597,Z1597⟩,⟨(R u126 Z2388 126),Z5761,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3386,Z7046,Z3386,Z3386⟩⟩,⟨⟨(R Z809 u76 76),Z5016,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1791,(R Z5405 u90 90),Z1791,Z1791⟩,⟨(R u121 Z2548 121),Z6074,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3670,Z7204,Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3758,(R Z7263 u116 116),(R u65 Z20 65)⟩,⟨Z882,(R Z5063 u84 84),Z882,Z882⟩,⟨Z1842,Z5438,Z1842,Z1842⟩,⟨Z2623,(R Z6342 u116 116),Z2623,Z2623⟩⟩,⟨⟨Z270,(R Z4131 u84 84),(R Z7527 u28 28),Z270⟩,⟨(R u7 Z1148 7),(R Z5146 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2115 121),(R Z5549 u93 93),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2858,Z6764,Z2858,Z2858⟩⟩,⟨⟨Z440,(R Z4396 u93 93),(R Z7813 u116 116),Z440⟩,⟨Z1388,(R Z5248 u100 100),Z1388,Z1388⟩,⟨(R u12 Z2249 12),(R Z5666 u100 100),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6883 u116 116),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z701 u94 94),(R Z4946 u90 90),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R (R Z1656 u94 94) u128 128),(R (R Z5354 u90 90) u100 100),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2431,Z5806,Z2431,Z2431⟩,⟨Z3501,Z7083,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3818,Z7308,(R u1 Z38 1)⟩,⟨(R Z964 u84 84),(R (R Z5081 u84 84) u90 90),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1924,Z5480,Z1924,Z1924⟩,⟨(R Z2663 u116 116),Z6570,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4255 u90 90),(R Z7591 u28 28),(R u7 Z316 7)⟩,⟨Z1200,(R Z5167 u84 84),Z1200,Z1200⟩,⟨Z2163,(R Z5569 u93 93),Z2163,Z2163⟩,⟨(R (R (R Z2904 u40 40) u54 54) u64 64),(R Z6796 u28 28),(R (R (R Z2904 u40 40) u54 54) u64 64),(R (R (R Z2904 u40 40) u54 54) u64 64)⟩⟩,⟨⟨Z531,(R Z4511 u100 100),Z531,Z531⟩,⟨Z1459,Z5286,Z1459,Z1459⟩,⟨Z2274,(R Z5687 u100 100),Z2274,Z2274⟩,⟨Z3257,Z6900,Z3257,Z3257⟩⟩,⟨⟨(R u71 Z736 71),(R Z4969 u93 93),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1712,(R Z5372 u90 90),Z1712,Z1712⟩,⟨Z2451,Z5844,Z2451,Z2451⟩,⟨Z3569,(R Z7128 u28 28),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3854,(R Z7442 u116 116),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z994 u28 28),(R (R Z5104 u84 84) u93 93),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨(R u7 Z1993 7),(R Z5513 u93 93),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2680,Z6713,Z2680,Z2680⟩⟩,⟨⟨(R u71 Z333 71),(R Z4280 u90 90),(R Z7690 u28 28),(R u71 Z333 71)⟩,⟨(R Z1233 u84 84),(R (R Z5194 u90 90) u93 93),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2198,(R Z5592 u100 100),Z2198,Z2198⟩,⟨(R u121 Z2957 121),Z6818,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u12 Z561 12),(R Z4904 u84 84),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨Z1560,(R Z5319 u90 90),Z1560,Z1560⟩,⟨Z2334,Z5716,Z2334,Z2334⟩,⟨Z3351,Z6960,Z3351,Z3351⟩⟩,⟨⟨Z782,(R Z4992 u100 100),Z782,Z782⟩,⟨(R Z1760 u100 100),(R Z5390 u90 90),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2493,Z5986,Z2493,Z2493⟩,⟨Z3641,(R Z7168 u116 116),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),Z3885,Z7489,(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨Z1108,(R Z5122 u84 84),Z1108,Z1108⟩,⟨(R u104 Z2064 104),(R (R Z5531 u93 93) u100 100),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨Z2825,Z6740,Z2825,Z2825⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z4318,(R Z7751 u28 28),(R u104 (R u71 Z369 71) 104)⟩,⟨(R Z1365 u28 28),Z5221,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2233,Z5626,Z2233,Z2233⟩,⟨(R u57 Z3032 57),Z6853,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z646 u93 93),(R Z4925 u100 100),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R Z1602 u93 93),(R (R Z5337 u90 90) u93 93),(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨(R u126 Z2394 126),Z5769,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3424,Z7055,Z3424,Z3424⟩⟩,⟨⟨(R u1 Z817 1),Z5021,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1813 u100 100),(R Z5410 u90 90),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2563,(R Z6130 u28 28),Z2563,Z2563⟩,⟨Z3707,(R Z7213 u116 116),Z3707,Z3707⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3715,(R Z7225 u116 116),(R u1 Z5 1)⟩,⟨(R u65 Z845 65),Z5040,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1820,(R Z5418 u93 93),Z1820,Z1820⟩,⟨(R Z2584 u58 58),Z6174,(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4068 u93 93),Z7497,(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1127 u94 94) u118 118),(R (R Z5128 u84 84) u100 100),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u104 (R Z2077 u100 100) 104),(R Z5536 u93 93),(R u104 (R Z2077 u100 100) 104),(R u104 (R Z2077 u100 100) 104)⟩,⟨Z2842,Z6749,Z2842,Z2842⟩⟩,⟨⟨(R u1 Z404 1),Z4366,(R Z7763 u28 28),(R u1 Z404 1)⟩,⟨Z1373,(R Z5227 u93 93),Z1373,Z1373⟩,⟨Z2238,Z5636,Z2238,Z2238⟩,⟨(R u121 Z3047 121),(R Z6861 u116 116),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z652,Z4932,Z652,Z652⟩,⟨(R u30 Z1609 30),(R Z5342 u90 90),(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨Z2407,Z5780,Z2407,Z2407⟩,⟨Z3433,Z7069,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3763,Z7275,(R u65 Z26 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5068 u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1894 u53 53),(R Z5452 u100 100),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨Z2637,(R Z6394 u116 116),Z2637,Z2637⟩⟩,⟨⟨Z290,(R Z4160 u84 84),Z7561,Z290⟩,⟨(R u71 Z1165 71),(R Z5152 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2125 121),(R Z5554 u93 93),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u117 Z2864 117),Z6782,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨Z473,(R Z4415 u93 93),Z7831,Z473⟩,⟨Z1393,(R Z5255 u100 100),Z1393,Z1393⟩,⟨Z2254,(R Z5672 u100 100),Z2254,Z2254⟩,⟨(R Z3120 u128 128),Z6888,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4952 u93 93),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u1 Z1672 1),(R (R Z5360 u90 90) u100 100),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2437,Z5817,Z2437,Z2437⟩,⟨Z3510,Z7091,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3826,(R (R Z7360 u28 28) u116 116),(R u65 Z62 65)⟩,⟨Z971,(R (R Z5087 u84 84) u90 90),Z971,Z971⟩,⟨(R u104 Z1951 104),Z5488,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z2669,Z6614,Z2669,Z2669⟩⟩,⟨⟨(R u71 Z321 71),(R Z4263 u90 90),Z7598,(R u71 Z321 71)⟩,⟨Z1207,(R Z5178 u84 84),Z1207,Z1207⟩,⟨Z2173,(R Z5575 u93 93),Z2173,Z2173⟩,⟨(R u57 Z2941 57),Z6803,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z543 u76 76),Z4594,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u62 (R u30 Z1509 30) 62),Z5297,(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R (R Z2292 u76 76) u100 100),(R Z5693 u100 100),(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨(R Z3263 u125 125),Z6918,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u71 Z746 71),(R Z4974 u93 93),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1729,(R Z5377 u90 90),Z1729,Z1729⟩,⟨(R (R Z2477 u46 46) u64 64),Z5855,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3579,(R (R Z7135 u28 28) u116 116),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3862,(R Z7450 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1049 u53 53),(R (R Z5109 u84 84) u93 93),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u104 (R u71 Z2010 71) 104),(R Z5519 u93 93),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨Z2685,Z6719,Z2685,Z2685⟩⟩,⟨⟨(R u7 Z339 7),(R Z4292 u90 90),(R Z7716 u116 116),(R u7 Z339 7)⟩,⟨(R u57 Z1248 57),(R Z5200 u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2216,Z5598,Z2216,Z2216⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6835,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R (R u12 Z572 12) u28 28),(R (R Z4909 u84 84) u100 100),(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,⟨Z1578,(R Z5325 u90 90),Z1578,Z1578⟩,⟨(R Z2346 u125 125),Z5744,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3372,Z7038,Z3372,Z3372⟩⟩,⟨⟨Z799,(R Z4999 u100 100),Z799,Z799⟩,⟨Z1765,(R Z5396 u90 90),Z1765,Z1765⟩,⟨(R u57 Z2509 57),Z6006,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3649,Z7194,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3724,(R Z7246 u116 116),(R u1 Z13 1)⟩,⟨(R u65 Z853 65),Z5054,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1827,(R Z5425 u93 93),Z1827,Z1827⟩,⟨(R (R Z2607 u116 116) u118 118),Z6218,(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4091,(R Z7512 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1135 7),(R (R Z5133 u84 84) u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u104 (R Z2081 u100 100) 104),(R Z5541 u93 93),(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨(R Z2851 u53 53),(R Z6754 u28 28),(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4376 u93 93) u100 100),(R Z7774 u116 116),(R u65 Z422 65)⟩,⟨Z1377,(R Z5232 u93 93),Z1377,Z1377⟩,⟨Z2242,Z5646,Z2242,Z2242⟩,⟨(R u121 Z3057 121),(R Z6867 u116 116),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z663,(R Z4939 u90 90),Z663,Z663⟩,⟨Z1637,(R Z5346 u90 90),Z1637,Z1637⟩,⟨Z2413,Z5791,Z2413,Z2413⟩,⟨Z3446,Z7074,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3778,Z7289,(R u65 Z30 65)⟩,⟨Z921,(R (R (R Z5074 u84 84) u90 90) u93 93),Z921,Z921⟩,⟨(R u117 Z1900 117),Z5464,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2656,Z6518,Z2656,Z2656⟩⟩,⟨⟨Z295,(R Z4170 u84 84),Z7579,Z295⟩,⟨(R u71 Z1172 71),(R Z5157 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2136,(R Z5559 u93 93),Z2136,Z2136⟩,⟨Z2869,Z6786,Z2869,Z2869⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z4442,(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R (R Z1443 u76 76) u90 90),Z5267,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u12 Z2258 12),(R Z5679 u100 100),(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3211,Z6892,Z3211,Z3211⟩⟩,⟨⟨(R u7 Z716 7),Z4957,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1695 65),(R Z5364 u90 90),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2441,Z5829,Z2441,Z2441⟩,⟨Z3524,Z7103,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3830,Z7403,(R u65 Z66 65)⟩,⟨Z977,(R Z5094 u84 84),Z977,Z977⟩,⟨(R u104 Z1963 104),Z5494,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z2673,Z6638,Z2673,Z2673⟩⟩,⟨⟨(R u71 Z326 71),(R Z4271 u90 90),Z7627,(R u71 Z326 71)⟩,⟨Z1222,(R Z5184 u84 84),Z1222,Z1222⟩,⟨Z2183,(R Z5580 u93 93),Z2183,Z2183⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6809,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u12 Z548 12),Z4650,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R u62 (R u30 Z1516 30) 62),Z5302,(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨Z2310,(R Z5700 u100 100),Z2310,Z2310⟩,⟨Z3326,Z6928,Z3326,Z3326⟩⟩,⟨⟨Z754,(R Z4979 u100 100),Z754,Z754⟩,⟨Z1744,(R Z5382 u90 90),Z1744,Z1744⟩,⟨Z2481,Z5866,Z2481,Z2481⟩,⟨Z3610,Z7145,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3868,Z7465,(R u12 Z158 12)⟩,⟨Z1076,(R (R Z5114 u84 84) u93 93),Z1076,Z1076⟩,⟨(R u71 Z2018 71),(R (R Z5523 u93 93) u100 100),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u117 Z2761 117),Z6732,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4308 u90 90),(R (R Z7739 u28 28) u116 116),(R u71 Z362 71)⟩,⟨(R u30 Z1294 30),(R Z5206 u90 90),(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨Z2222,Z5610,Z2222,Z2222⟩,⟨(R u57 Z3019 57),(R Z6841 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z615,(R Z4916 u84 84),Z615,Z615⟩,⟨Z1586,(R (R Z5329 u90 90) u93 93),Z1586,Z1586⟩,⟨(R u126 Z2382 126),Z5756,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3382,(R Z7043 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R Z806 u76 76),Z5012,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1788,(R Z5401 u90 90),Z1788,Z1788⟩,⟨(R u121 Z2542 121),Z6030,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3658,(R Z7200 u116 116),Z3658,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3754,(R Z7254 u28 28),(R u1 Z17 1)⟩,⟨Z875,(R Z5060 u84 84),Z875,Z875⟩,⟨Z1834,(R Z5430 u93 93),Z1834,Z1834⟩,⟨Z2613,(R Z6310 u28 28),Z2613,Z2613⟩⟩,⟨⟨Z267,(R (R Z4127 u84 84) u90 90),(R Z7520 u116 116),Z267⟩,⟨(R u7 Z1143 7),(R Z5138 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2089 57),(R Z5545 u93 93),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u117 Z2855 117),Z6760,(R u117 Z2855 117),(R u117 Z2855 117)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4387 u93 93),(R Z7801 u116 116),(R u65 Z430 65)⟩,⟨Z1384,Z5244,Z1384,Z1384⟩,⟨(R u12 Z2246 12),(R Z5663 u100 100),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3071,Z6878,Z3071,Z3071⟩⟩,⟨⟨Z691,(R Z4943 u90 90),Z691,Z691⟩,⟨(R Z1653 u94 94),(R Z5351 u90 90),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2428,Z5800,Z2428,Z2428⟩,⟨Z3491,(R Z7080 u116 116),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3784,(R Z7297 u28 28),(R u65 Z34 65)⟩,⟨Z942,(R (R Z5078 u84 84) u90 90),Z942,Z942⟩,⟨(R u117 Z1911 117),Z5474,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R Z2660 u116 116),(R Z6542 u28 28),(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4192 u90 90),(R Z7588 u28 28),(R u7 Z304 7)⟩,⟨Z1193,(R Z5163 u84 84),Z1193,Z1193⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5565 u93 93),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R (R (R Z2899 u40 40) u54 54) u64 64),Z6793,(R (R (R Z2899 u40 40) u54 54) u64 64),(R (R (R Z2899 u40 40) u54 54) u64 64)⟩⟩,⟨⟨Z493,(R Z4484 u100 100),Z493,Z493⟩,⟨(R u30 Z1450 30),Z5276,(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R u12 Z2262 12),(R Z5684 u100 100),(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6897,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z723 7),(R Z4966 u93 93),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1703 65),(R Z5368 u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2448,Z5838,Z2448,Z2448⟩,⟨Z3550,Z7120,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3837,(R Z7413 u28 28),(R u65 Z70 65)⟩,⟨Z986,(R Z5101 u84 84),Z986,Z986⟩,⟨Z1977,(R Z5510 u93 93),Z1977,Z1977⟩,⟨Z2677,Z6698,Z2677,Z2677⟩⟩,⟨⟨(R u71 Z330 71),(R Z4276 u90 90),(R Z7665 u116 116),(R u71 Z330 71)⟩,⟨(R Z1229 u84 84),(R Z5191 u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2188,(R Z5588 u100 100),Z2188,Z2188⟩,⟨(R u121 Z2953 121),Z6815,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u12 Z555 12),Z4670,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1553,(R (R Z5315 u90 90) u100 100),Z1553,Z1553⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5707 u100 100),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3337,Z6937,Z3337,Z3337⟩⟩,⟨⟨Z773,Z4988,Z773,Z773⟩,⟨Z1757,(R Z5387 u90 90),Z1757,Z1757⟩,⟨Z2487,Z5962,Z2487,Z2487⟩,⟨Z3619,Z7155,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3882,Z7483,(R (R Z188 u76 76) u84 84)⟩,⟨Z1088,(R Z5119 u84 84),Z1088,Z1088⟩,⟨(R u71 Z2023 71),(R (R Z5527 u93 93) u100 100),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),Z6737,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4314 u93 93),(R (R Z7746 u28 28) u116 116),(R u71 Z366 71)⟩,⟨Z1358,Z5215,Z1358,Z1358⟩,⟨Z2226,Z5616,Z2226,Z2226⟩,⟨(R u57 Z3029 57),(R (R Z6846 u28 28) u116 116),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z625,(R Z4921 u90 90),Z625,Z625⟩,⟨Z1598,(R (R Z5333 u90 90) u93 93),Z1598,Z1598⟩,⟨(R u126 Z2390 126),Z5762,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3388,Z7049,Z3388,Z3388⟩⟩,⟨⟨(R Z810 u76 76),Z5018,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1802,(R Z5406 u90 90),Z1802,Z1802⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6086,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3672,(R Z7205 u28 28),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3759,Z7265,(R u65 Z21 65)⟩,⟨Z887,(R Z5064 u84 84),Z887,Z887⟩,⟨(R Z1843 u40 40),(R Z5444 u100 100),(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨Z2632,(R Z6362 u28 28),Z2632,Z2632⟩⟩,⟨⟨Z271,(R (R Z4133 u84 84) u93 93),(R (R Z7529 u28 28) u116 116),Z271⟩,⟨(R u7 Z1149 7),(R Z5148 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2117 121),(R Z5550 u93 93),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2859,(R Z6769 u28 28),Z2859,Z2859⟩⟩,⟨⟨(R u12 Z452 12),(R Z4399 u93 93),(R Z7815 u116 116),(R u12 Z452 12)⟩,⟨Z1389,(R Z5249 u100 100),Z1389,Z1389⟩,⟨Z2250,(R Z5667 u100 100),Z2250,Z2250⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z6884,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z702 u94 94),(R Z4947 u90 90),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R (R Z1658 u94 94) u128 128),(R (R Z5355 u90 90) u100 100),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2432,Z5808,Z2432,Z2432⟩,⟨Z3503,Z7084,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3822,Z7309,(R u1 Z39 1)⟩,⟨(R Z966 u84 84),(R (R Z5082 u84 84) u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1931,Z5481,Z1931,Z1931⟩,⟨(R Z2664 u116 116),Z6586,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4256 u90 90),(R Z7593 u28 28),(R u7 Z317 7)⟩,⟨Z1201,(R Z5170 u84 84),Z1201,Z1201⟩,⟨Z2164,(R Z5570 u93 93),Z2164,Z2164⟩,⟨(R u104 Z2914 104),Z6797,(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨Z535,Z4554,Z535,Z535⟩,⟨Z1461,Z5287,Z1461,Z1461⟩,⟨Z2280,(R Z5688 u100 100),Z2280,Z2280⟩,⟨(R (R Z3258 u125 125) u128 128),Z6903,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z739 71),(R Z4970 u93 93),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1723,(R Z5373 u90 90),Z1723,Z1723⟩,⟨Z2452,Z5845,Z2452,Z2452⟩,⟨Z3570,(R Z7129 u28 28),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3858,(R Z7444 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z996 u28 28),(R (R Z5105 u84 84) u93 93),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R u7 Z1995 7),(R Z5514 u93 93),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2681,Z6715,Z2681,Z2681⟩⟩,⟨⟨Z334,(R Z4283 u90 90),(R Z7693 u28 28),Z334⟩,⟨(R Z1234 u84 84),(R Z5195 u90 90),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2200,(R Z5593 u100 100),Z2200,Z2200⟩,⟨(R u121 Z2961 121),(R Z6829 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u12 Z564 12),(R (R Z4905 u84 84) u90 90),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨Z1563,(R Z5320 u90 90),Z1563,Z1563⟩,⟨Z2336,Z5720,Z2336,Z2336⟩,⟨Z3352,(R Z6961 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z787,(R Z4993 u100 100),Z787,Z787⟩,⟨(R Z1761 u100 100),(R Z5391 u90 90),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u104 Z2495 104),(R Z5990 u28 28),(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3642,(R Z7170 u116 116),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),(R Z4058 u90 90),Z7490,(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨Z1114,(R Z5124 u84 84),Z1114,Z1114⟩,⟨(R u104 Z2070 104),(R Z5532 u93 93),(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨Z2830,Z6741,Z2830,Z2830⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z4334,(R (R Z7752 u28 28) u116 116),(R u104 (R u71 Z370 71) 104)⟩,⟨Z1368,(R Z5222 u93 93),Z1368,Z1368⟩,⟨Z2234,Z5629,Z2234,Z2234⟩,⟨(R u57 Z3033 57),(R Z6854 u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z647,Z4926,Z647,Z647⟩,⟨(R Z1603 u93 93),(R (R Z5338 u90 90) u93 93),(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨Z2396,Z5772,Z2396,Z2396⟩,⟨Z3425,(R Z7058 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u1 Z821 1),Z5022,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R Z1814 u100 100),(R Z5411 u90 90),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2570,Z6138,Z2570,Z2570⟩,⟨Z3708,Z7216,Z3708,Z3708⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3716,Z7227,(R u1 Z6 1)⟩,⟨(R u65 Z847 65),Z5041,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1821,(R (R Z5419 u93 93) u100 100),Z1821,Z1821⟩,⟨(R (R Z2585 u54 54) u58 58),Z6178,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4070,Z7498,(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1128 u94 94) u118 118),(R (R Z5129 u84 84) u100 100),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u104 (R Z2078 u100 100) 104),(R Z5537 u93 93),(R u104 (R Z2078 u100 100) 104),(R u104 (R Z2078 u100 100) 104)⟩,⟨(R Z2848 u53 53),Z6750,(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4371 u93 93),(R (R Z7764 u28 28) u116 116),(R u65 Z415 65)⟩,⟨Z1374,(R Z5228 u93 93),Z1374,Z1374⟩,⟨Z2239,Z5637,Z2239,Z2239⟩,⟨(R u121 Z3048 121),Z6862,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z653,Z4934,Z653,Z653⟩,⟨Z1614,(R Z5343 u90 90),Z1614,Z1614⟩,⟨Z2409,Z5782,Z2409,Z2409⟩,⟨Z3439,Z7071,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3764,(R Z7276 u116 116),(R u65 Z27 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5071 u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1895 u53 53),Z5454,(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨Z2651,(R Z6410 u28 28),Z2651,Z2651⟩⟩,⟨⟨Z292,(R Z4162 u84 84),(R Z7562 u116 116),Z292⟩,⟨(R u71 Z1167 71),(R Z5154 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2126 121),(R Z5556 u93 93),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u117 Z2865 117),(R Z6783 u28 28),(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨Z484,(R Z4419 u93 93),(R Z7838 u116 116),Z484⟩,⟨Z1427,(R Z5256 u100 100),Z1427,Z1427⟩,⟨(R u12 Z2255 12),(R Z5673 u100 100),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R (R Z3123 u116 116) u128 128),Z6889,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z710 7),Z4953,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1689 65),(R (R Z5361 u90 90) u100 100),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2438,Z5818,Z2438,Z2438⟩,⟨Z3512,(R Z7093 u116 116),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3827,(R Z7375 u116 116),(R u65 Z63 65)⟩,⟨Z973,(R (R Z5088 u84 84) u93 93),Z973,Z973⟩,⟨(R u104 Z1952 104),Z5489,(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨Z2670,Z6618,Z2670,Z2670⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4266 u90 90) u100 100),(R Z7603 u116 116),(R u71 Z322 71)⟩,⟨Z1210,(R Z5180 u84 84),Z1210,Z1210⟩,⟨Z2175,(R Z5576 u93 93),Z2175,Z2175⟩,⟨(R u57 Z2945 57),(R Z6804 u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z544 u76 76),Z4602,(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R u62 (R u30 Z1510 30) 62),Z5298,(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R (R Z2293 u76 76) u100 100),(R Z5695 u100 100),(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨Z3318,Z6919,Z3318,Z3318⟩⟩,⟨⟨(R u71 Z748 71),(R Z4976 u93 93),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1734,(R Z5379 u90 90),Z1734,Z1734⟩,⟨(R (R (R Z2478 u40 40) u46 46) u64 64),Z5856,(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R Z2478 u40 40) u46 46) u64 64)⟩,⟨Z3591,Z7141,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3863,(R (R Z7451 u28 28) u116 116),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u117 Z1053 117),(R (R Z5110 u84 84) u93 93),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u104 (R u71 Z2012 71) 104),(R Z5520 u93 93),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨Z2686,Z6720,Z2686,Z2686⟩⟩,⟨⟨(R u7 Z340 7),(R Z4294 u90 90),Z7727,(R u7 Z340 7)⟩,⟨(R u121 Z1276 121),(R Z5201 u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2217,Z5599,Z2217,Z2217⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6837 u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z599,(R Z4911 u84 84),Z599,Z599⟩,⟨Z1579,(R Z5326 u90 90),Z1579,Z1579⟩,⟨(R Z2347 u125 125),Z5753,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3373,Z7039,Z3373,Z3373⟩⟩,⟨⟨Z800,(R Z5000 u100 100),Z800,Z800⟩,⟨Z1773,(R Z5397 u90 90),Z1773,Z1773⟩,⟨(R u121 Z2535 121),Z6014,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3651,Z7195,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3733,(R Z7248 u28 28),(R u1 Z14 1)⟩,⟨(R u65 Z854 65),(R (R Z5057 u84 84) u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1828,(R Z5426 u93 93),Z1828,Z1828⟩,⟨(R (R Z2608 u116 116) u118 118),(R Z6226 u116 116),(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4094,Z7513,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1137 7),(R (R Z5135 u84 84) u100 100),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u104 (R Z2082 u100 100) 104),(R Z5542 u93 93),(R u104 (R Z2082 u100 100) 104),(R u104 (R Z2082 u100 100) 104)⟩,⟨(R u117 Z2852 117),Z6755,(R u117 Z2852 117),(R u117 Z2852 117)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4379 u93 93),(R Z7780 u116 116),(R u65 Z424 65)⟩,⟨Z1378,(R Z5233 u93 93),Z1378,Z1378⟩,⟨Z2243,(R Z5655 u100 100),Z2243,Z2243⟩,⟨(R u121 Z3058 121),Z6868,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z679,(R (R Z4940 u90 90) u100 100),Z679,Z679⟩,⟨Z1638,(R Z5347 u90 90),Z1638,Z1638⟩,⟨Z2418,Z5794,Z2418,Z2418⟩,⟨Z3447,Z7075,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3780,(R Z7290 u116 116),(R u65 Z31 65)⟩,⟨Z926,(R (R Z5075 u84 84) u90 90),Z926,Z926⟩,⟨(R u117 Z1903 117),Z5466,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2657,(R Z6526 u116 116),Z2657,Z2657⟩⟩,⟨⟨Z296,(R Z4182 u84 84),Z7581,Z296⟩,⟨(R u71 Z1174 71),(R Z5158 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2145,(R Z5560 u93 93),Z2145,Z2145⟩,⟨Z2876,Z6789,Z2876,Z2876⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z4446,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z5271,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2259,(R Z5680 u100 100),Z2259,Z2259⟩,⟨Z3231,Z6893,Z3231,Z3231⟩⟩,⟨⟨(R u7 Z719 7),Z4960,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1698 65),(R Z5365 u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2443,Z5830,Z2443,Z2443⟩,⟨Z3545,Z7104,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3831,Z7407,(R u65 Z67 65)⟩,⟨Z980,(R Z5095 u84 84),Z980,Z980⟩,⟨(R u104 Z1965 104),Z5500,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨Z2674,(R Z6646 u116 116),Z2674,Z2674⟩⟩,⟨⟨(R u71 Z327 71),(R Z4272 u90 90),(R Z7628 u116 116),(R u71 Z327 71)⟩,⟨Z1223,(R Z5185 u84 84),Z1223,Z1223⟩,⟨Z2185,(R Z5584 u93 93),Z2185,Z2185⟩,⟨(R u121 Z2949 121),Z6810,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u12 Z550 12),Z4654,(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R u62 (R u30 Z1518 30) 62),Z5306,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5701 u100 100),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3328,Z6932,Z3328,Z3328⟩⟩,⟨⟨Z758,Z4981,Z758,Z758⟩,⟨Z1746,(R Z5383 u90 90),Z1746,Z1746⟩,⟨(R u104 Z2482 104),Z5872,(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3611,Z7148,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3875,(R Z7466 u116 116),(R u12 Z159 12)⟩,⟨Z1077,(R (R Z5115 u84 84) u100 100),Z1077,Z1077⟩,⟨(R u71 Z2019 71),(R (R Z5524 u93 93) u100 100),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u117 Z2764 117),Z6733,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4309 u90 90),(R Z7742 u28 28),(R u71 Z363 71)⟩,⟨(R u30 Z1305 30),(R Z5207 u90 90),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2223,Z5612,Z2223,Z2223⟩,⟨(R u57 Z3020 57),(R Z6842 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z620,(R Z4918 u84 84),Z620,Z620⟩,⟨Z1588,(R (R Z5330 u90 90) u93 93),Z1588,Z1588⟩,⟨(R u126 Z2384 126),Z5759,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3384,Z7044,Z3384,Z3384⟩⟩,⟨⟨(R Z807 u76 76),Z5013,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1789,(R Z5402 u90 90),Z1789,Z1789⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6062 u28 28),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3661,Z7202,Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3756,(R (R Z7255 u28 28) u116 116),(R u1 Z18 1)⟩,⟨Z877,(R (R Z5061 u84 84) u100 100),Z877,Z877⟩,⟨Z1838,Z5433,Z1838,Z1838⟩,⟨Z2619,Z6318,Z2619,Z2619⟩⟩,⟨⟨Z268,(R (R Z4128 u84 84) u90 90),(R Z7523 u28 28),Z268⟩,⟨(R u7 Z1145 7),(R Z5142 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2095 57),(R Z5546 u93 93),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2856,Z6761,Z2856,Z2856⟩⟩,⟨⟨(R u65 Z431 65),(R Z4389 u93 93),(R Z7806 u116 116),(R u65 Z431 65)⟩,⟨Z1385,Z5245,Z1385,Z1385⟩,⟨Z2247,(R Z5664 u100 100),Z2247,Z2247⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z6879 u116 116),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨Z693,(R Z4944 u90 90),Z693,Z693⟩,⟨(R (R Z1654 u94 94) u128 128),(R (R Z5352 u90 90) u100 100),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2429,Z5801,Z2429,Z2429⟩,⟨Z3498,Z7081,Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z35,Z3786,Z7298,Z35⟩,⟨Z943,(R (R Z5079 u84 84) u90 90),Z943,Z943⟩,⟨(R u117 Z1914 117),Z5475,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R Z2661 u116 116),(R Z6554 u28 28),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4199 u93 93),(R Z7589 u28 28),(R u7 Z306 7)⟩,⟨Z1195,(R Z5165 u84 84),Z1195,Z1195⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5566 u93 93),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R (R Z2900 u54 54) u64 64),Z6794,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R u12 Z503 12),(R Z4486 u100 100),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R u30 Z1453 30),Z5279,(R u30 Z1453 30),(R u30 Z1453 30)⟩,⟨Z2269,(R Z5685 u100 100),Z2269,Z2269⟩,⟨Z3254,Z6898,Z3254,Z3254⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4967 u93 93) u100 100),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1704 65),(R Z5370 u90 90),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2449,Z5841,Z2449,Z2449⟩,⟨Z3564,Z7124,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3839,Z7419,(R u65 Z71 65)⟩,⟨Z989,(R (R Z5102 u84 84) u93 93),Z989,Z989⟩,⟨(R u7 Z1990 7),(R Z5511 u93 93),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2678,(R Z6702 u116 116),Z2678,Z2678⟩⟩,⟨⟨(R u71 Z331 71),(R Z4278 u90 90),(R Z7683 u116 116),(R u71 Z331 71)⟩,⟨(R Z1230 u84 84),(R Z5192 u84 84),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2189,(R Z5589 u100 100),Z2189,Z2189⟩,⟨(R u121 Z2955 121),(R Z6816 u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u12 Z557 12),Z4671,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨Z1554,(R Z5317 u90 90),Z1554,Z1554⟩,⟨Z2323,Z5710,Z2323,Z2323⟩,⟨Z3339,Z6942,Z3339,Z3339⟩⟩,⟨⟨Z774,Z4989,Z774,Z774⟩,⟨Z1758,(R Z5388 u90 90),Z1758,Z1758⟩,⟨(R u104 Z2489 104),Z5970,(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3620,(R Z7156 u116 116),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3883,(R Z7486 u116 116),(R (R Z189 u76 76) u100 100)⟩,⟨Z1103,(R Z5120 u84 84),Z1103,Z1103⟩,⟨(R u104 Z2058 104),(R (R Z5529 u93 93) u100 100),(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),(R Z6738 u28 28),(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R Z4315 u93 93),(R Z7748 u28 28),(R u104 (R u71 Z367 71) 104)⟩,⟨(R Z1363 u28 28),Z5216,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2228,Z5619,Z2228,Z2228⟩,⟨(R u57 Z3030 57),(R Z6847 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z629,Z4922,Z629,Z629⟩,⟨(R Z1600 u93 93),(R (R Z5334 u90 90) u93 93),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u126 Z2391 126),Z5765,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3390,(R Z7051 u116 116),Z3390,Z3390⟩⟩,⟨⟨Z811,Z5019,Z811,Z811⟩,⟨Z1805,(R Z5407 u90 90),Z1805,Z1805⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6094 u116 116),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3675,Z7207,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3760,Z7268,(R u65 Z22 65)⟩,⟨Z897,(R Z5065 u84 84),Z897,Z897⟩,⟨(R Z1844 u40 40),(R Z5445 u100 100),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨Z2633,Z6370,Z2633,Z2633⟩⟩,⟨⟨Z287,(R Z4138 u84 84),(R Z7544 u116 116),Z287⟩,⟨(R u71 Z1158 71),(R Z5149 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2119 121),(R Z5551 u93 93),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2860,(R Z6777 u116 116),Z2860,Z2860⟩⟩,⟨⟨(R u12 Z453 12),(R Z4403 u93 93),Z7827,(R u12 Z453 12)⟩,⟨Z1390,(R Z5250 u100 100),Z1390,Z1390⟩,⟨(R u12 Z2251 12),(R Z5669 u100 100),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3107,Z6885,Z3107,Z3107⟩⟩,⟨⟨(R Z703 u94 94),(R Z4949 u90 90),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1659,(R (R Z5356 u90 90) u100 100),Z1659,Z1659⟩,⟨Z2433,Z5810,Z2433,Z2433⟩,⟨Z3505,(R Z7085 u28 28),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3823,(R Z7322 u28 28),(R u1 Z40 1)⟩,⟨(R Z967 u84 84),(R (R Z5083 u84 84) u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),Z5482,(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨Z2665,(R Z6594 u116 116),Z2665,Z2665⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4259 u90 90) u93 93),(R Z7594 u28 28),(R u71 Z318 71)⟩,⟨Z1203,(R Z5172 u84 84),Z1203,Z1203⟩,⟨Z2166,(R Z5571 u93 93),Z2166,Z2166⟩,⟨(R (R (R Z2926 u116 116) u118 118) u128 128),Z6798,(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R (R Z2926 u116 116) u118 118) u128 128)⟩⟩,⟨⟨Z538,Z4562,Z538,Z538⟩,⟨(R Z1473 u61 61),Z5292,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R Z2289 u100 100),(R Z5690 u100 100),(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨(R (R Z3259 u125 125) u128 128),Z6905,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z740 71),(R Z4971 u93 93),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1724,(R Z5374 u90 90),Z1724,Z1724⟩,⟨Z2453,Z5846,Z2453,Z2453⟩,⟨Z3572,(R Z7130 u28 28),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3859,(R Z7445 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1023,(R (R Z5106 u84 84) u93 93),Z1023,Z1023⟩,⟨(R u7 Z1996 7),(R Z5515 u93 93),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2682,Z6716,Z2682,Z2682⟩⟩,⟨⟨(R u7 Z335 7),(R Z4284 u90 90),(R (R Z7695 u28 28) u116 116),(R u7 Z335 7)⟩,⟨Z1235,(R (R Z5196 u90 90) u100 100),Z1235,Z1235⟩,⟨Z2207,(R Z5595 u100 100),Z2207,Z2207⟩,⟨(R u121 Z2962 121),Z6830,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R (R u12 Z569 12) u28 28),(R Z4906 u84 84),(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨Z1566,(R Z5321 u90 90),Z1566,Z1566⟩,⟨(R Z2342 u125 125),Z5732,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3353,(R Z6969 u116 116),Z3353,Z3353⟩⟩,⟨⟨Z788,(R Z4994 u100 100),Z788,Z788⟩,⟨(R Z1762 u100 100),(R Z5392 u90 90),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u104 Z2498 104),Z5994,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3644,Z7184,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),(R Z4059 u90 90),(R Z7491 u28 28),(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨(R Z1123 u94 94),(R Z5125 u84 84),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u104 Z2071 104),(R Z5533 u93 93),(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨Z2831,Z6744,Z2831,Z2831⟩⟩,⟨⟨Z387,Z4342,(R Z7753 u28 28),Z387⟩,⟨Z1369,(R (R Z5223 u93 93) u100 100),Z1369,Z1369⟩,⟨Z2235,Z5631,Z2235,Z2235⟩,⟨(R u57 Z3034 57),Z6856,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z649 u93 93),Z4927,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1604,(R (R Z5339 u90 90) u93 93),Z1604,Z1604⟩,⟨Z2401,Z5773,Z2401,Z2401⟩,⟨Z3427,Z7059,Z3427,Z3427⟩⟩,⟨⟨(R u1 Z823 1),Z5024,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1815 u100 100),(R Z5415 u90 90),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2576,Z6142,Z2576,Z2576⟩,⟨Z3710,(R Z7217 u28 28),Z3710,Z3710⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3719,Z7234,(R u1 Z7 1)⟩,⟨(R u65 Z849 65),Z5046,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1822,(R Z5422 u93 93),Z1822,Z1822⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z6194 u28 28),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4082,(R Z7499 u116 116),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1129,(R (R Z5130 u84 84) u100 100),Z1129,Z1129⟩,⟨(R u104 (R Z2079 u100 100) 104),(R Z5539 u93 93),(R u104 (R Z2079 u100 100) 104),(R u104 (R Z2079 u100 100) 104)⟩,⟨(R Z2849 u53 53),Z6751,(R Z2849 u53 53),(R Z2849 u53 53)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4372 u93 93),(R (R Z7766 u28 28) u116 116),(R u65 Z418 65)⟩,⟨Z1375,(R Z5229 u93 93),Z1375,Z1375⟩,⟨Z2240,Z5638,Z2240,Z2240⟩,⟨(R u121 Z3055 121),Z6865,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z654,(R Z4937 u90 90),Z654,Z654⟩,⟨(R u30 Z1620 30),(R Z5344 u90 90),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨Z2411,Z5788,Z2411,Z2411⟩,⟨Z3443,(R Z7072 u28 28),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3775,Z7287,(R u65 Z28 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5072 u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z1897 u53 53),Z5457,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z2652,(R Z6442 u116 116),Z2652,Z2652⟩⟩,⟨⟨Z293,(R Z4163 u84 84),(R Z7568 u28 28),Z293⟩,⟨(R u71 Z1169 71),(R Z5155 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2128 121),(R Z5557 u93 93),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u117 Z2866 117),Z6784,(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4422 u100 100),(R Z7849 u116 116),(R (R Z487 u76 76) u90 90)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5257 u100 100),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2256,(R Z5675 u100 100),Z2256,Z2256⟩,⟨(R u126 Z3205 126),Z6890,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u7 Z713 7),(R Z4954 u100 100),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1692 65),(R (R Z5362 u90 90) u100 100),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2439,Z5821,Z2439,Z2439⟩,⟨Z3517,Z7096,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3828,Z7398,(R u65 Z64 65)⟩,⟨Z974,(R Z5089 u84 84),Z974,Z974⟩,⟨(R u104 Z1954 104),Z5491,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z2671,(R Z6622 u116 116),Z2671,Z2671⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4267 u90 90) u100 100),Z7615,(R u71 Z324 71)⟩,⟨Z1212,(R Z5181 u84 84),Z1212,Z1212⟩,⟨Z2177,(R Z5578 u93 93),Z2177,Z2177⟩,⟨(R u57 Z2946 57),Z6807,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z545,Z4614,Z545,Z545⟩,⟨(R u62 (R u30 Z1513 30) 62),Z5300,(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R (R Z2294 u76 76) u100 100),(R Z5696 u100 100),(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3319,(R Z6922 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u71 Z749 71),(R Z4977 u93 93),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1736,(R Z5380 u90 90),Z1736,Z1736⟩,⟨(R (R Z2479 u40 40) u64 64),Z5860,(R (R Z2479 u40 40) u64 64),(R (R Z2479 u40 40) u64 64)⟩,⟨Z3608,Z7142,Z3608,Z3608⟩⟩⟩,⟨⟨⟨Z141,Z3864,(R Z7459 u116 116),Z141⟩,⟨(R u117 Z1056 117),(R (R Z5112 u84 84) u93 93),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u104 (R u71 Z2013 71) 104),(R (R Z5521 u93 93) u100 100),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u117 Z2757 117),(R Z6729 u116 116),(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4295 u90 90),(R Z7733 u28 28),(R u7 Z342 7)⟩,⟨(R u121 Z1277 121),(R Z5202 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2219,Z5601,Z2219,Z2219⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6839 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z603,(R Z4914 u84 84),Z603,Z603⟩,⟨Z1584,(R (R Z5327 u90 90) u93 93),Z1584,Z1584⟩,⟨(R u126 Z2377 126),Z5754,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3375,Z7040,Z3375,Z3375⟩⟩,⟨⟨Z804,Z5002,Z804,Z804⟩,⟨Z1779,(R Z5398 u90 90),Z1779,Z1779⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6018,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3653,Z7198,Z3653,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3735,(R Z7249 u28 28),(R u1 Z15 1)⟩,⟨(R u65 Z856 65),(R Z5058 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1832,(R Z5428 u93 93),Z1832,Z1832⟩,⟨(R Z2611 u118 118),(R Z6286 u116 116),(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4125 u84 84) u90 90),Z7515,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1139 7),(R (R Z5136 u84 84) u100 100),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2083,(R Z5543 u93 93),Z2083,Z2083⟩,⟨(R u117 Z2853 117),Z6756,(R u117 Z2853 117),(R u117 Z2853 117)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4383 u93 93),Z7799,(R u65 Z427 65)⟩,⟨Z1379,(R Z5234 u93 93),Z1379,Z1379⟩,⟨Z2244,(R Z5660 u100 100),Z2244,Z2244⟩,⟨(R u121 Z3059 121),Z6870,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z683,(R Z4941 u90 90),Z683,Z683⟩,⟨Z1640,(R Z5349 u90 90),Z1640,Z1640⟩,⟨Z2425,Z5796,Z2425,Z2425⟩,⟨Z3472,Z7078,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3782,Z7293,(R u65 Z32 65)⟩,⟨Z938,(R (R (R Z5076 u84 84) u90 90) u100 100),Z938,Z938⟩,⟨(R u117 Z1905 117),Z5468,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2658,(R Z6534 u28 28),Z2658,Z2658⟩⟩,⟨⟨Z297,(R Z4187 u84 84),Z7584,Z297⟩,⟨(R u71 Z1175 71),(R Z5159 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2151,(R Z5563 u93 93),Z2151,Z2151⟩,⟨Z2878,Z6790,Z2878,Z2878⟩⟩,⟨⟨(R Z491 u90 90),Z4450,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5272,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u12 Z2260 12),(R Z5681 u100 100),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6894,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z720 7),Z4964,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1700 65),(R Z5366 u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2444,Z5831,Z2444,Z2444⟩,⟨Z3546,(R Z7105 u116 116),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3833,(R Z7409 u116 116),(R u65 Z68 65)⟩,⟨Z982,(R Z5096 u84 84),Z982,Z982⟩,⟨Z1968,Z5502,Z1968,Z1968⟩,⟨Z2675,(R Z6666 u116 116),Z2675,Z2675⟩⟩,⟨⟨(R u71 Z328 71),(R Z4274 u90 90),(R Z7630 u116 116),(R u71 Z328 71)⟩,⟨Z1224,(R Z5186 u84 84),Z1224,Z1224⟩,⟨Z2186,(R Z5585 u93 93),Z2186,Z2186⟩,⟨(R u121 Z2951 121),Z6811,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u12 Z551 12),Z4666,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R u62 (R u30 Z1519 30) 62),(R (R Z5313 u90 90) u93 93),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5705 u100 100),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3333,Z6933,Z3333,Z3333⟩⟩,⟨⟨(R u12 Z770 12),Z4982,(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1755,(R Z5384 u90 90),Z1755,Z1755⟩,⟨Z2484,Z5954,Z2484,Z2484⟩,⟨Z3613,(R Z7150 u116 116),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3880,Z7471,(R u12 Z161 12)⟩,⟨Z1079,(R Z5116 u84 84),Z1079,Z1079⟩,⟨(R u71 Z2021 71),(R (R Z5525 u93 93) u100 100),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),Z6734,(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z4311 u90 90),(R Z7744 u28 28),(R u104 (R u71 Z364 71) 104)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5208 u93 93),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2224,Z5614,Z2224,Z2224⟩,⟨(R u57 Z3021 57),(R Z6844 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z621,(R Z4919 u84 84),Z621,Z621⟩,⟨Z1589,(R (R Z5331 u90 90) u93 93),Z1589,Z1589⟩,⟨(R u126 Z2386 126),Z5760,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3385,Z7045,Z3385,Z3385⟩⟩,⟨⟨Z808,Z5015,Z808,Z808⟩,⟨Z1790,(R Z5403 u90 90),Z1790,Z1790⟩,⟨(R u121 Z2547 121),Z6070,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3663,Z7203,Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3757,Z7261,(R u65 Z19 65)⟩,⟨Z879,(R Z5062 u84 84),Z879,Z879⟩,⟨(R Z1839 u40 40),Z5434,(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨Z2620,Z6334,Z2620,Z2620⟩⟩,⟨⟨Z269,(R Z4130 u84 84),(R Z7524 u28 28),Z269⟩,⟨(R u7 Z1146 7),(R Z5143 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2112 121),(R Z5548 u93 93),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2857,(R Z6762 u116 116),Z2857,Z2857⟩⟩,⟨⟨Z436,(R Z4391 u93 93),Z7812,Z436⟩,⟨Z1386,(R Z5247 u100 100),Z1386,Z1386⟩,⟨Z2248,(R Z5665 u100 100),Z2248,Z2248⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z6881 u116 116),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z699 u94 94),(R Z4945 u90 90),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R (R Z1655 u94 94) u128 128),(R (R Z5353 u90 90) u100 100),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2430,Z5802,Z2430,Z2430⟩,⟨Z3500,Z7082,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3789,Z7303,(R u1 Z36 1)⟩,⟨Z958,(R (R Z5080 u84 84) u90 90),Z958,Z958⟩,⟨Z1919,Z5479,Z1919,Z1919⟩,⟨(R Z2662 u116 116),(R (R Z6562 u28 28) u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4200 u93 93),(R Z7590 u28 28),(R u7 Z315 7)⟩,⟨Z1197,(R Z5166 u84 84),Z1197,Z1197⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5567 u93 93),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R (R (R Z2902 u40 40) u54 54) u64 64),Z6795,(R (R (R Z2902 u40 40) u54 54) u64 64),(R (R (R Z2902 u40 40) u54 54) u64 64)⟩⟩,⟨⟨Z519,(R Z4494 u100 100),Z519,Z519⟩,⟨(R u30 Z1455 30),Z5280,(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨Z2271,(R Z5686 u100 100),Z2271,Z2271⟩,⟨Z3255,(R Z6899 u116 116),Z3255,Z3255⟩⟩,⟨⟨(R u71 Z733 71),(R Z4968 u93 93),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1706,(R Z5371 u90 90),Z1706,Z1706⟩,⟨Z2450,Z5842,Z2450,Z2450⟩,⟨Z3568,(R Z7126 u116 116),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3840,(R Z7421 u116 116),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z992 u28 28),(R (R (R Z5103 u84 84) u93 93) u100 100),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u7 Z1992 7),(R Z5512 u93 93),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2679,(R Z6710 u116 116),Z2679,Z2679⟩⟩,⟨⟨(R u71 Z332 71),(R Z4279 u90 90),(R Z7688 u28 28),(R u71 Z332 71)⟩,⟨(R Z1231 u84 84),(R Z5193 u90 90),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2194,(R Z5591 u100 100),Z2194,Z2194⟩,⟨(R u121 Z2956 121),Z6817,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u12 Z559 12),Z4702,(R u12 Z559 12),(R u12 Z559 12)⟩,⟨Z1557,(R Z5318 u90 90),Z1557,Z1557⟩,⟨Z2332,Z5715,Z2332,Z2332⟩,⟨Z3341,(R Z6949 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u12 Z777 12),Z4990,(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R Z1759 u100 100),(R Z5389 u90 90),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u104 Z2491 104),Z5974,(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3633,Z7167,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z3884,(R Z7488 u116 116),(R (R Z190 u84 84) u100 100)⟩,⟨Z1105,(R Z5121 u84 84),Z1105,Z1105⟩,⟨(R u104 Z2059 104),(R (R Z5530 u93 93) u100 100),(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨(R (R u117 Z2771 117) u125 125),Z6739,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4316 u93 93),(R Z7750 u28 28),(R u71 Z368 71)⟩,⟨(R Z1364 u28 28),Z5220,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2230,Z5624,Z2230,Z2230⟩,⟨(R u57 Z3031 57),Z6852,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z632,(R Z4923 u93 93),Z632,Z632⟩,⟨(R Z1601 u93 93),(R (R Z5335 u90 90) u93 93),(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨(R u126 Z2393 126),Z5768,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3422,Z7054,Z3422,Z3422⟩⟩,⟨⟨(R u1 Z814 1),Z5020,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1808,(R Z5409 u90 90),Z1808,Z1808⟩,⟨Z2560,Z6114,Z2560,Z2560⟩,⟨Z3677,Z7211,Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3761,(R Z7270 u116 116),(R u65 Z23 65)⟩,⟨Z909,(R Z5066 u84 84),Z909,Z909⟩,⟨Z1871,(R Z5447 u100 100),Z1871,Z1871⟩,⟨Z2634,Z6374,Z2634,Z2634⟩⟩,⟨⟨Z288,(R (R Z4142 u84 84) u100 100),Z7548,Z288⟩,⟨(R u71 Z1161 71),(R Z5150 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2121 121),(R Z5552 u93 93),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u117 Z2862 117),Z6779,(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R u12 Z456 12),(R Z4409 u93 93),(R Z7828 u116 116),(R u12 Z456 12)⟩,⟨Z1391,(R Z5251 u100 100),Z1391,Z1391⟩,⟨(R u12 Z2252 12),(R Z5670 u100 100),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨(R (R Z3118 u116 116) u128 128),Z6886,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R Z704 u94 94),(R Z4950 u90 90),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u1 Z1663 1),(R (R Z5357 u90 90) u100 100),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2434,Z5814,Z2434,Z2434⟩,⟨Z3506,Z7087,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3824,(R Z7354 u28 28),(R u1 Z41 1)⟩,⟨(R Z968 u84 84),(R (R Z5085 u84 84) u90 90),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),Z5485,(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨Z2667,Z6602,Z2667,Z2667⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4260 u90 90) u93 93),(R (R Z7595 u28 28) u116 116),(R u71 Z319 71)⟩,⟨Z1205,(R Z5173 u84 84),Z1205,Z1205⟩,⟨Z2169,(R Z5572 u93 93),Z2169,Z2169⟩,⟨(R u57 Z2939 57),Z6799,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z540 u76 76),Z4570,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u62 (R u30 Z1504 30) 62),Z5293,(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨(R (R Z2290 u76 76) u100 100),(R Z5691 u100 100),(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨(R (R Z3260 u125 125) u128 128),Z6906,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z742 71),(R Z4972 u93 93),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1725,(R Z5375 u90 90),Z1725,Z1725⟩,⟨Z2454,Z5852,Z2454,Z2454⟩,⟨Z3574,(R Z7133 u28 28),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3860,(R Z7446 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1044,(R (R Z5107 u84 84) u93 93),Z1044,Z1044⟩,⟨(R u7 Z1997 7),(R Z5516 u93 93),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2683,Z6717,Z2683,Z2683⟩⟩,⟨⟨(R u7 Z336 7),(R Z4288 u90 90),(R Z7696 u28 28),(R u7 Z336 7)⟩,⟨(R u57 Z1239 57),(R Z5197 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2210,(R Z5596 u100 100),Z2210,Z2210⟩,⟨(R u121 Z2963 121),Z6831,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R (R u12 Z570 12) u28 28),(R (R Z4907 u84 84) u93 93),(R (R u12 Z570 12) u28 28),(R (R u12 Z570 12) u28 28)⟩,⟨Z1572,(R Z5322 u90 90),Z1572,Z1572⟩,⟨(R Z2344 u125 125),Z5741,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3357,(R Z6990 u116 116),Z3357,Z3357⟩⟩,⟨⟨Z794,(R Z4996 u100 100),Z794,Z794⟩,⟨Z1763,(R Z5394 u90 90),Z1763,Z1763⟩,⟨(R Z2503 u128 128),Z5998,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3645,Z7188,Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z194,(R Z4060 u90 90),Z7492,Z194⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z5126 u84 84),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u104 Z2072 104),(R Z5534 u93 93),(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨Z2833,Z6745,Z2833,Z2833⟩⟩,⟨⟨(R u1 Z389 1),Z4350,(R Z7755 u28 28),(R u1 Z389 1)⟩,⟨Z1370,(R Z5224 u93 93),Z1370,Z1370⟩,⟨Z2236,Z5632,Z2236,Z2236⟩,⟨(R u121 Z3045 121),Z6859,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R Z650 u93 93),Z4928,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R Z1605 u93 93),(R (R Z5340 u90 90) u100 100),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨Z2402,Z5777,Z2402,Z2402⟩,⟨Z3428,Z7064,Z3428,Z3428⟩⟩,⟨⟨(R u65 Z840 65),Z5036,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1816 u100 100),(R Z5416 u90 90),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R (R Z2581 u54 54) u58 58),Z6154,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3712,Z7223,Z3712,Z3712⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35925 ok35925)
