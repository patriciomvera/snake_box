import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s39600 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211583) (lf 118759604551742) (lf 57349)) (node (lf 2886000675) (lf 116557293224020) (lf 2886000675) (lf 2886000675)) (node (lf 15637979273) (lf 1008908577555300396) (lf 15637979273) (lf 15637979273)) (node (lf 7181475939) (lf 1103472078054785036) (lf 7181475939) (lf 7181475939))) (node (node (lf 9740061028098481635332) (lf 3424613) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 837765199679471754) (lf 131948911951896) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 7449862223) (lf 100063611633716) (lf 7449862223) (lf 7449862223)) (node (lf 1908841) (lf 134703463465030) (lf 1908841) (lf 1908841))) (node (node (lf 936845489248239752) (lf 1008892087498440732) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 3557187621) (lf 85769960390684) (lf 3557187621) (lf 3557187621)) (node (lf 9002984002601856041108) (lf 7527136373262611120182) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1085498367919587504) (lf 7969660049559096819724) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 48929945329673) (lf 116553870114827) (lf 48929945329673) (lf 48929945329673)) (node (lf 5033746499) (lf 1035930175722176552) (lf 5033746499) (lf 5033746499)) (node (lf 122610379350219) (lf 8855464088253328293964) (lf 122610379350219) (lf 122610379350219)) (node (lf 3211529) (lf 882806692101259286) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1335429) (lf 3293511) (lf 1335429) (lf 1335429)) (node (lf 55528357437477) (lf 123153356161031) (lf 55528357437477) (lf 55528357437477)) (node (lf 58829979607107) (lf 963882476215304236) (lf 58829979607107) (lf 58829979607107)) (node (lf 1603338648727339076) (lf 1103489670912180246) (lf 1603338648727339076) (lf 1603338648727339076))) (node (node (lf 81000834017446539126980612) (lf 3285391) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3288719399) (lf 1080969471201902616) (lf 3288719399) (lf 3288719399)) (node (lf 12396716465226540220432) (lf 1026926274868150324) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 15638257893) (lf 828739306377019400) (lf 15638257893) (lf 15638257893))) (node (node (lf 7748434236364146507923) (lf 126452897726504) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076626847213796245654) (lf 8264961085922410414108) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 119311441748119) (lf 963870382929657910) (lf 119311441748119) (lf 119311441748119)) (node (lf 2023635) (lf 8560081960708442816524) (lf 2023635) (lf 2023635))) (node (node (lf 6862900449933387776138) (lf 7113965579) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 55531042086981) (lf 1080981565829988392) (lf 55531042086981) (lf 55531042086981)) (node (lf 15101305037) (lf 1008922872817385556) (lf 15101305037) (lf 15101305037)) (node (lf 3326223) (lf 118759604551712) (lf 3326223) (lf 3326223)))) (node (node (node (lf 2483101701) (lf 3342673) (lf 2483101701) (lf 2483101701)) (node (lf 56628540203047) (lf 2953117720) (lf 56628540203047) (lf 56628540203047)) (node (lf 44535388872717) (lf 1026938369496236076) (lf 44535388872717) (lf 44535388872717)) (node (lf 9003074085041038983332) (lf 1103473179177041956) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1187979) (lf 3506553) (lf 1187979) (lf 1187979)) (node (lf 1450033) (lf 1008923970718318616) (lf 1450033) (lf 1450033)) (node (lf 132506252353681) (lf 1035944469373550644) (lf 132506252353681) (lf 132506252353681)) (node (lf 62129856929895) (lf 6125057697579801018376) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 117108525670533) (lf 116553870049287) (lf 117108525670533) (lf 117108525670533)) (node (lf 102816283967642) (lf 1008892085552283676) (lf 102816283967642) (lf 102816283967642)) (node (lf 9076798002144061571222) (lf 8043744288718243676218) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2023639) (lf 1044916484389994516) (lf 2023639) (lf 2023639))) (node (node (lf 990878240020267148) (lf 100064887242806) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 125908377247941) (lf 126451891093544) (lf 125908377247941) (lf 125908377247941)) (node (lf 123710025195727) (lf 8486511200076538052698) (lf 123710025195727) (lf 123710025195727)) (node (lf 3178785) (lf 1071957877390688292) (lf 3178785) (lf 3178785)))) (node (node (node (lf 13221798021) (lf 3391835) (lf 13221798021) (lf 13221798021)) (node (lf 26940786663433) (lf 125351036813336) (lf 26940786663433) (lf 26940786663433)) (node (lf 8707854109071898132676) (lf 125351439925292) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 135805324288199) (lf 1103490771497566246) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 1140957193) (lf 102263641554968) (lf 1140957193) (lf 1140957193)) (node (lf 1080969475564880016) (lf 8053932056) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 14430134419) (lf 119854821228596) (lf 14430134419) (lf 14430134419)) (node (lf 62129856913489) (lf 1044936277747367944) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 100615985488019) (lf 9060679724) (lf 100615985488019) (lf 100615985488019)) (node (lf 96111964126363120197550110) (lf 105557411659816) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 12691900403601495457816) (lf 8265105220901695832128) (lf 12691900403601495457816) (lf 12691900403601495457816)) (node (lf 2015454) (lf 828759098391920660) (lf 2015454) (lf 2015454))) (node (node (lf 122056462254230) (lf 1026926277217255488) (lf 122056462254230) (lf 122056462254230)) (node (lf 8486466157489704943750) (lf 8053489708) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 53332690018337) (lf 1103464381204840456) (lf 53332690018337) (lf 53332690018337)) (node (lf 3244331) (lf 8560262118987189125158) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 548869) (lf 3350935) (lf 1044942878038360132) (lf 548869)) (node (lf 12013838499) (lf 117656804851798) (lf 12013838499) (lf 12013838499)) (node (lf 15638143113) (lf 102262634922028) (lf 15638143113) (lf 15638143113)) (node (lf 6913024067) (lf 1103464382010146836) (lf 6913024067) (lf 6913024067))) (node (node (lf 106507) (lf 3408231) (lf 106507) (lf 106507)) (node (lf 26941055131685) (lf 1008906378532012056) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040730831) (lf 981886979388424244) (lf 16040730831) (lf 16040730831)) (node (lf 66528037642343) (lf 134705745166440) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 3422724115) (lf 2953117707) (lf 3422724115) (lf 3422724115)) (node (lf 11437512784544503578646) (lf 954848888547082268) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 52232775721031) (lf 8265006136212335362102) (lf 52232775721031) (lf 52232775721031)) (node (lf 974947) (lf 6125012663782550487052) (lf 974947) (lf 974947))) (node (node (lf 50031738740763) (lf 117653515960331) (lf 50031738740763) (lf 50031738740763)) (node (lf 13624713411) (lf 105561169854504) (lf 13624713411) (lf 13624713411)) (node (lf 122610245066907) (lf 1080976068808933452) (lf 122610245066907) (lf 122610245066907)) (node (lf 3326217) (lf 999900282413105174) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1335431) (lf 3244363) (lf 1335431) (lf 1335431)) (node (lf 88253503491431971867082756) (lf 126452897874022) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 113813212455107) (lf 112157300195372) (lf 113813212455107) (lf 113813212455107)) (node (lf 128108474425541) (lf 134702523695130) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 7526974222789667537028) (lf 3457393) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 4228243499) (lf 1026932871938015256) (lf 4228243499) (lf 4228243499)) (node (lf 123709085573325) (lf 105561169854516) (lf 123709085573325) (lf 123709085573325)) (node (lf 61030076604459) (lf 6124985639985762959368) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 46732801122323) (lf 3490021383) (lf 46732801122323) (lf 46732801122323)) (node (lf 12886417590) (lf 7527109337371195686940) (lf 12886417590) (lf 12886417590)) (node (lf 135804250415303) (lf 8486484158687564480566) (lf 135804250415303) (lf 135804250415303)) (node (lf 1728691) (lf 936849886958714892) (lf 1728691) (lf 1728691))) (node (node (lf 1286173) (lf 9060679732) (lf 1286173) (lf 1286173)) (node (lf 11953940565910645915652) (lf 1080983764853276712) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 14832738461) (lf 1035944470581657684) (lf 14832738461) (lf 14832738461)) (node (lf 3277077) (lf 828753601907441700) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4630618117) (lf 3473749) (lf 4630618117) (lf 4630618117)) (node (lf 88859811120685952419553286) (lf 123151745089560) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 121510062301387) (lf 117655797940268) (lf 121510062301387) (lf 121510062301387)) (node (lf 57731273252903) (lf 134701180764196) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1695889) (lf 3416479) (lf 1695889) (lf 1695889)) (node (lf 62125695672361) (lf 1080981565829988376) (lf 62125695672361) (lf 62125695672361)) (node (lf 6107603027) (lf 981902372551442484) (lf 6107603027) (lf 6107603027)) (node (lf 110620845065368920025317422) (lf 8781388844198808289288) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 116558232961156) (lf 117653515894795) (lf 116558232961156) (lf 116558232961156)) (node (lf 483373) (lf 1035913684256079900) (lf 483373) (lf 483373)) (node (lf 1777753) (lf 1026922977675739194) (lf 1777753) (lf 1777753)) (node (lf 16577650871) (lf 828752501322055700) (lf 16577650871) (lf 16577650871))) (node (node (lf 2214846487) (lf 981886979388424203) (lf 2214846487) (lf 2214846487)) (node (lf 1630279) (lf 100059182432300) (lf 1630279) (lf 1630279)) (node (lf 15101321423) (lf 8486529217773582450784) (lf 15101321423) (lf 15101321423)) (node (lf 3326241) (lf 828759099599880230) (lf 3326241) (lf 3326241)))) (node (node (node (lf 319495) (lf 3162463) (lf 319495) (lf 319495)) (node (lf 57727649128485) (lf 8053424152) (lf 57727649128485) (lf 57727649128485)) (node (lf 8707854107422429315212) (lf 8053932076) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 131407143526567) (lf 1103503965637296166) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 2214731785) (lf 116557561364504) (lf 2214731785) (lf 2214731785)) (node (lf 3959857203) (lf 1026906483658653724) (lf 3959857203) (lf 3959857203)) (node (lf 1744981) (lf 1080987063388209204) (lf 1744981) (lf 1744981)) (node (lf 1657386792662138960) (lf 5682263784414951669772) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 963857191810515078) (lf 100059182432267) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1581121) (lf 119852807651368) (lf 1581121) (lf 1581121)) (node (lf 15101272279) (lf 963875881427320896) (lf 15101272279) (lf 15101272279)) (node (lf 3187075) (lf 7453367392674450538516) (lf 3187075) (lf 3187075))) (node (node (lf 53328528777241) (lf 105562176946240) (lf 53328528777241) (lf 53328528777241)) (node (lf 13356277897) (lf 954863182198259756) (lf 13356277897) (lf 13356277897)) (node (lf 1585320401457315872) (lf 1103478674856214536) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3178801) (lf 891813892698193962) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 548875) (lf 3195205) (lf 1071965575314260038) (lf 548875)) (node (lf 15235080355) (lf 119853881704459) (lf 15235080355) (lf 15235080355)) (node (lf 1044953874094915720) (lf 981890277923356716) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 15369789635) (lf 134702523645972) (lf 15369789635) (lf 15369789635))) (node (node (lf 1155211) (lf 3359083) (lf 1155211) (lf 1155211)) (node (lf 24741897609229) (lf 963872580610506776) (lf 24741897609229) (lf 24741897609229)) (node (lf 14966972615) (lf 102261695397940) (lf 14966972615) (lf 14966972615)) (node (lf 62129454227497) (lf 134704670638142) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 10403094675) (lf 102263909990440) (lf 10403094675) (lf 10403094675)) (node (lf 101717107859607) (lf 1026906483658752028) (lf 101717107859607) (lf 101717107859607)) (node (lf 47834326425623) (lf 918834387595395126) (lf 47834326425623) (lf 47834326425623)) (node (lf 811059) (lf 7453223273088327909388) (lf 811059) (lf 811059))) (node (node (lf 85232590957989897410068490) (lf 119856096297012) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 14161600707) (lf 1008922871206674472) (lf 14161600707) (lf 14161600707)) (node (lf 999920078253867162) (lf 8486466160781729382484) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3260685) (lf 828753601236353050) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1597579) (lf 3391821) (lf 1597579) (lf 1597579)) (node (lf 125355399856260) (lf 85765396856856) (lf 125355399856260) (lf 125355399856260)) (node (lf 927853687049044106) (lf 981901273039798316) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 125909316706469) (lf 16443179040) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 253969) (lf 3424627) (lf 253969) (lf 253969)) (node (lf 7449600047) (lf 981901273039798296) (lf 7449600047) (lf 7449600047)) (node (lf 16174948557) (lf 1008918473160097844) (lf 16174948557) (lf 16174948557)) (node (lf 1630363545428901930) (lf 8559955857719852957704) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 46732801155093) (lf 100064618266668) (lf 46732801155093) (lf 46732801155093)) (node (lf 1531963) (lf 8265006121918684200988) (lf 1531963) (lf 1531963)) (node (lf 122609976631447) (lf 1026920778652483638) (lf 122609976631447) (lf 122609976631447)) (node (lf 2023543) (lf 675621310113693716) (lf 2023543) (lf 2023543))) (node (node (lf 18143888187405) (lf 864791193073483830) (lf 18143888187405) (lf 18143888187405)) (node (lf 117111747289283) (lf 1080987063388209192) (lf 117111747289283) (lf 117111747289283)) (node (lf 53332690001951) (lf 8412724221582542372950) (lf 53332690001951) (lf 53332690001951)) (node (lf 3277079) (lf 828759099465662500) (lf 3277079) (lf 3277079)))) (node (node (node (lf 10000343173) (lf 3424599) (lf 10000343173) (lf 10000343173)) (node (lf 819750800901554310) (lf 8053391384) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 112713566560397) (lf 1080983764853276716) (lf 112713566560397) (lf 112713566560397)) (node (lf 61029808136231) (lf 1103496268921569316) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1302663) (lf 85771235328024) (lf 1302663) (lf 1302663)) (node (lf 91882494582086001678942224) (lf 1026943867054456856) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 6107586627) (lf 117654858416180) (lf 6107586627) (lf 6107586627)) (node (lf 16175194343) (lf 8781397851398063046664) (lf 16175194343) (lf 16175194343))) (node (node (lf 47830433718291) (lf 123154362794028) (lf 47830433718291) (lf 47830433718291)) (node (lf 532509) (lf 112155286667304) (lf 532509) (lf 532509)) (node (lf 66526963769431) (lf 7896161332227578953792) (lf 66526963769431) (lf 66526963769431)) (node (lf 206716307046488) (lf 7674584206371291693076) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 4228112411) (lf 102261695397899) (lf 4228112411) (lf 4228112411)) (node (lf 12027736550504384708614) (lf 116553870114860) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 122610245099679) (lf 1080987063925211232) (lf 122610245099679) (lf 122610245099679)) (node (lf 3227943) (lf 891813892429758502) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1368199) (lf 3342687) (lf 1368199) (lf 1368199)) (node (lf 10920940892388331929608) (lf 112155286732824) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 5436465223) (lf 918834384642424884) (lf 5436465223) (lf 5436465223)) (node (lf 131407143297191) (lf 134702523875376) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 5436088337) (lf 126452897726488) (lf 5436088337) (lf 5436088337)) (node (lf 3691405331) (lf 85765396987932) (lf 3691405331) (lf 3691405331)) (node (lf 1531272257522515988) (lf 125352379449396) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 132507192107217) (lf 6272559594774731063308) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 18143619768341) (lf 105557411659783) (lf 18143619768341) (lf 18143619768341)) (node (lf 12953518256) (lf 7113965608) (lf 12953518256) (lf 12953518256)) (node (lf 52232909905995) (lf 1008911877701107776) (lf 52232909905995) (lf 52232909905995)) (node (lf 3260675) (lf 8560262109091584475156) (lf 3260675) (lf 3260675))) (node (node (lf 87045020344130017658339344) (lf 112159515148364) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 15638143175) (lf 1026920777309929516) (lf 15638143175) (lf 15638143175)) (node (lf 123710025179345) (lf 1103490769484300296) (lf 123710025179345) (lf 123710025179345)) (node (lf 3309873) (lf 882806693846089776) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162439) (lf 1044953873154637912) (lf 77978150488493595035746308)) (node (lf 1351717) (lf 1035951068658057312) (lf 1351717) (lf 1351717)) (node (lf 50033081294923) (lf 105560230330412) (lf 50033081294923) (lf 50033081294923)) (node (lf 1035953273856082082) (lf 134700240994326) (lf 1035953273856082082) (lf 1035953273856082082))) (node (node (lf 1155085) (lf 3506539) (lf 1155085) (lf 1155085)) (node (lf 3288702989) (lf 963875879145439256) (lf 3288702989) (lf 3288702989)) (node (lf 62128917192783) (lf 954868679756480564) (lf 62128917192783) (lf 62128917192783)) (node (lf 13282196222757368004648) (lf 1103500669518282826) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 12013723795) (lf 123151745089543) (lf 12013723795) (lf 12013723795)) (node (lf 135801968320663) (lf 85769960456220) (lf 135801968320663) (lf 135801968320663)) (node (lf 103367511432038939215151126) (lf 8043744286519220420662) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2007267) (lf 828755799320117260) (lf 2007267) (lf 2007267))) (node (node (lf 120407060603027) (lf 125353386082356) (lf 120407060603027) (lf 120407060603027)) (node (lf 8338874188302428700867) (lf 116556286296104) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 14832853205) (lf 8412724220483030745172) (lf 14832853205) (lf 14832853205)) (node (lf 3211535) (lf 101166210138144) (lf 3211535) (lf 3211535)))) (node (node (node (lf 7158066364012550996100) (lf 3211601) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 56627600613411) (lf 1035913683047514136) (lf 56627600613411) (lf 56627600613411)) (node (lf 1679437) (lf 1080980466318344236) (lf 1679437) (lf 1679437)) (node (lf 9003074085041039229124) (lf 134704133701664) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 385055) (lf 3408249) (lf 385055) (lf 385055)) (node (lf 11745452199) (lf 116555346771992) (lf 11745452199) (lf 11745452199)) (node (lf 132505178579089) (lf 963886874261880884) (lf 132505178579089) (lf 132505178579089)) (node (lf 16175177933) (lf 8559964864919107715080) (lf 16175177933) (lf 16175177933))) (node (node (lf 83417800140907063963435012) (lf 105557411594247) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 102816351084699) (lf 954848890023739420) (lf 102816351084699) (lf 102816351084699)) (node (lf 135804653068439) (lf 1080963974181027894) (lf 135804653068439) (lf 135804653068439)) (node (lf 7986798679) (lf 8559964871516177481748) (lf 7986798679) (lf 7986798679))) (node (node (lf 121506572181645) (lf 100064618692662) (lf 121506572181645) (lf 121506572181645)) (node (lf 15369609413) (lf 1080989262411497512) (lf 15369609413) (lf 15369609413)) (node (lf 12913153249393756454942) (lf 1026938370838528086) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3195163) (lf 891813892295540772) (lf 3195163) (lf 3195163)))) (node (node (node (lf 11074117765) (lf 3227993) (lf 11074117765) (lf 11074117765)) (node (lf 8486322024707295297670) (lf 116553870049304) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 114912724033677) (lf 123152416636972) (lf 114912724033677) (lf 114912724033677)) (node (lf 128108608643239) (lf 1103478676869480486) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 1695903) (lf 9060122648) (lf 1695903) (lf 1695903)) (node (lf 132504104607889) (lf 1035953265466703896) (lf 132504104607889) (lf 132504104607889)) (node (lf 14295916739) (lf 1026940568519524404) (lf 14295916739) (lf 14295916739)) (node (lf 16040911055) (lf 8781442887394336833544) (lf 16040911055) (lf 16040911055))) (node (node (lf 84022336846697872777953286) (lf 125351036813323) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 35738356244535) (lf 7113900072) (lf 35738356244535) (lf 35738356244535)) (node (lf 53332287332377) (lf 954868681233039424) (lf 53332287332377) (lf 53332287332377)) (node (lf 16376496348) (lf 828753600833699860) (lf 16376496348) (lf 16376496348))) (node (node (lf 6375858207) (lf 918839882200645639) (lf 6375858207) (lf 6375858207)) (node (lf 15503777987) (lf 125351036878892) (lf 15503777987) (lf 15503777987)) (node (lf 14967038111) (lf 125352379498596) (lf 14967038111) (lf 14967038111)) (node (lf 3457321) (lf 999900283486847014) (lf 3457321) (lf 3457321)))) (node (node (node (lf 22541666230281) (lf 3490145) (lf 22541666230281) (lf 22541666230281)) (node (lf 90067113590792198824411146) (lf 123151745187864) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6375989323) (lf 1026920777309929524) (lf 6375989323) (lf 6375989323)) (node (lf 8781695141208057757862) (lf 1103496269726875696) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 14026940557) (lf 85771235524636) (lf 14026940557) (lf 14026940557)) (node (lf 12282388627) (lf 981870486713892892) (lf 12282388627) (lf 12282388627)) (node (lf 119311307415701) (lf 8053932084) (lf 119311307415701) (lf 119311307415701)) (node (lf 132507191877809) (lf 7231790286609372577804) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 48930482233367) (lf 112159246352436) (lf 48930482233367) (lf 48930482233367)) (node (lf 12953518256) (lf 1008906378532012072) (lf 12953518256) (lf 12953518256)) (node (lf 1558297154224275482) (lf 105561170198592) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3482023) (lf 1044917583901622294) (lf 3482023) (lf 3482023))) (node (node (lf 1335331) (lf 1026937272333533268) (lf 1335331) (lf 1335331)) (node (lf 15638077637) (lf 100063611633708) (lf 15638077637) (lf 15638077637)) (node (lf 123709958062288) (lf 1103503963624030216) (lf 123709958062288) (lf 123709958062288)) (node (lf 3473717) (lf 1044936280431722544) (lf 3473717) (lf 3473717)))))) (node (node (node (node (node (lf 90117) (lf 3244351) (lf 127555697705022) (lf 90117)) (node (lf 3422904355) (lf 116557561659476) (lf 3422904355) (lf 3422904355)) (node (lf 15638143185) (lf 1026922976333217836) (lf 15638143185) (lf 15638143185)) (node (lf 6778806339) (lf 1103473177566429196) (lf 6778806339) (lf 6778806339))) (node (node (lf 9740061028098951421958) (lf 3457381) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 95668988559498) (lf 8053489688) (lf 95668988559498) (lf 95668988559498)) (node (lf 14027448523) (lf 864793387331960884) (lf 14027448523) (lf 14027448523)) (node (lf 62129454243941) (lf 134703731900490) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1204243) (lf 1026906483658555403) (lf 1204243) (lf 1204243)) (node (lf 1387137825643986964) (lf 837755296490618908) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 9003002017000365523092) (lf 7822284278442500816950) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1085498367919390896) (lf 8191020978444014092300) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 48930482233353) (lf 116557561364532) (lf 48930482233353) (lf 48930482233353)) (node (lf 5570617411) (lf 1080966172666970152) (lf 5570617411) (lf 5570617411)) (node (lf 122610379350171) (lf 1026932873280389196) (lf 122610379350171) (lf 122610379350171)) (node (lf 3227913) (lf 891813891356016662) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1597573) (lf 3342663) (lf 1597573) (lf 1597573)) (node (lf 55528894308389) (lf 123154362990688) (lf 55528894308389) (lf 55528894308389)) (node (lf 99739700883462732043010058) (lf 981896874993221676) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1603338648727339044) (lf 1103492969447112726) (lf 1603338648727339044) (lf 1603338648727339044))) (node (node (lf 81000834017453136398098442) (lf 3309935) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 4228259887) (lf 105561169854488) (lf 4228259887) (lf 4228259887)) (node (lf 12396716473473078771728) (lf 1035933474257109044) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 16175145191) (lf 5534689829625983565832) (lf 16175145191) (lf 16175145191))) (node (node (lf 1220629) (lf 131948911853575) (lf 1220629) (lf 1220629)) (node (lf 1107986675685179542) (lf 819740901202378780) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 122610110881991) (lf 8855401025763917086774) (lf 122610110881991) (lf 122610110881991)) (node (lf 2023603) (lf 882806691430170636) (lf 2023603) (lf 2023603))) (node (node (lf 8043492070650799079562) (lf 9329000500) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 55531042021381) (lf 117655797940264) (lf 55531042021381) (lf 55531042021381)) (node (lf 15101304989) (lf 8486529211176512684116) (lf 15101304989) (lf 15101304989)) (node (lf 3178773) (lf 122058139484192) (lf 3178773) (lf 3178773)))) (node (node (node (lf 4630585349) (lf 3375445) (lf 4630585349) (lf 4630585349)) (node (lf 88858040197222780681601030) (lf 3489988632) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1495239061920104460) (lf 1035945568885194796) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 1892455) (lf 1103475378200330276) (lf 1892455) (lf 1892455))) (node (node (lf 1187975) (lf 3539321) (lf 1187975) (lf 1187975)) (node (lf 35737416622125) (lf 1026938369496236056) (lf 35737416622125) (lf 35737416622125)) (node (lf 8855446076609906966672) (lf 116555346772020) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 62129856929871) (lf 6493992579054663139336) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 85771907383428) (lf 116557292929068) (lf 85771907383428) (lf 85771907383428)) (node (lf 102816283967642) (lf 1026906484061798428) (lf 102816283967642) (lf 102816283967642)) (node (lf 9076770979996205891734) (lf 8855401027962940342330) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2023607) (lf 6125057704176870785044) (lf 2023607) (lf 2023607))) (node (node (lf 120956816359564) (lf 864793392096739386) (lf 120956816359564) (lf 120956816359564)) (node (lf 117111747289221) (lf 131948912394280) (lf 117111747289221) (lf 117111747289221)) (node (lf 15101321435) (lf 8855464095949909688410) (lf 15101321435) (lf 15101321435)) (node (lf 3211553) (lf 8560262117887677497380) (lf 3211553) (lf 3211553)))) (node (node (node (lf 7231862348606289805445) (lf 3440987) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 57727649128487) (lf 126450682658840) (lf 57727649128487) (lf 57727649128487)) (node (lf 8117504253868195217548) (lf 1080989262411497516) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 135805324288167) (lf 1103492970520854566) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 2214731789) (lf 105557411430407) (lf 2214731789) (lf 2214731789)) (node (lf 131954281685136) (lf 131949449314328) (lf 131954281685136) (lf 131954281685136)) (node (lf 14698569923) (lf 1026943867054456884) (lf 14698569923) (lf 14698569923)) (node (lf 62129856913457) (lf 1071957875511640072) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 118209782145171) (lf 8053424139) (lf 118209782145171) (lf 118209782145171)) (node (lf 11732417495893935505438) (lf 112155286732840) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 12691900407449987498008) (lf 8412679173491640680512) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 1949918) (lf 972878684514615316) (lf 1949918) (lf 1949918))) (node (node (lf 35736342749213) (lf 1035933476472012864) (lf 35736342749213) (lf 35736342749213)) (node (lf 14027382981) (lf 837769590141796396) (lf 14027382981) (lf 14027382981)) (node (lf 53332689952801) (lf 134699301470216) (lf 53332689952801) (lf 53332689952801)) (node (lf 3260715) (lf 8781695105466144456742) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 155655) (lf 3522881) (lf 1071964475802632260) (lf 155655)) (node (lf 15235063971) (lf 117657073287254) (lf 15235063971) (lf 15235063971)) (node (lf 1044953874766020804) (lf 918839882200645676) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 6913024035) (lf 134700106776596) (lf 6913024035) (lf 6913024035))) (node (node (lf 221195) (lf 3457383) (lf 221195) (lf 221195)) (node (lf 3288703019) (lf 100062672109592) (lf 3288703019) (lf 3288703019)) (node (lf 13893198023) (lf 1008908577555300404) (lf 13893198023) (lf 13893198023)) (node (lf 62129454243881) (lf 134703328297022) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 1812127763) (lf 9060122664) (lf 1812127763) (lf 1812127763)) (node (lf 11437512780695877238806) (lf 963856087936040988) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 52232775720983) (lf 8412580088802280210486) (lf 52232775720983) (lf 52232775720983)) (node (lf 974931) (lf 7305604284502109274124) (lf 974931) (lf 974931))) (node (node (lf 85231410240267290920763402) (lf 119852807651335) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 14161584323) (lf 1035940071326973992) (lf 14161584323) (lf 14161584323)) (node (lf 122610245001371) (lf 8043744303011894837332) (lf 122610245001371) (lf 122610245001371)) (node (lf 3178765) (lf 1044936278686892054) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1597575) (lf 3260747) (lf 1597575) (lf 1597575)) (node (lf 11074289796) (lf 131948912394251) (lf 11074289796) (lf 11074289796)) (node (lf 120410416455883) (lf 1080976068271767596) (lf 120410416455883) (lf 120410416455883)) (node (lf 128108474425509) (lf 1103509462390210586) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 918813498284261508) (lf 3482023) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 7449468971) (lf 1035940071326973976) (lf 7449468971) (lf 7449468971)) (node (lf 15101206735) (lf 954875276826345524) (lf 15101206735) (lf 15101206735)) (node (lf 58830516477995) (lf 6493920521460625080328) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 29139004497941) (lf 9060122668) (lf 29139004497941) (lf 29139004497941)) (node (lf 1515702) (lf 8855274910680699322396) (lf 1515702) (lf 1515702)) (node (lf 119311441649815) (lf 981884781439172662) (lf 119311441649815) (lf 119311441649815)) (node (lf 1108019663920054450) (lf 1044936278015803404) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 18143888236565) (lf 8053489675) (lf 18143888236565) (lf 18143888236565)) (node (lf 11953940565911115702276) (lf 119854821228584) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 8265136760400524181660) (lf 1080980466855444564) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3326229) (lf 8560036937906308562980) (lf 3326229) (lf 3326229)))) (node (node (node (lf 4630683653) (lf 3490133) (lf 4630683653) (lf 4630683653)) (node (lf 88859811120685952352403462) (lf 125351036780568) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 130306155323595) (lf 1008926169741606956) (lf 130306155323595) (lf 130306155323595)) (node (lf 61029808365639) (lf 1103489671851704356) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 1302667) (lf 3383707) (lf 1302667) (lf 1302667)) (node (lf 62126769446957) (lf 117655797940248) (lf 62126769446957) (lf 62126769446957)) (node (lf 6107619411) (lf 1008923970718318644) (lf 6107619411) (lf 6107619411)) (node (lf 13503521126143666798638) (lf 6494001586253917896712) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 954848892909928580) (lf 119855827861548) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 483357) (lf 3490021416) (lf 483357) (lf 483357)) (node (lf 53332287348821) (lf 102262635315258) (lf 53332287348821) (lf 53332287348821)) (node (lf 1693419988264484952) (lf 7231862348601457147924) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 4228128799) (lf 1008908580172857402) (lf 4228128799) (lf 4228128799)) (node (lf 56630687883331) (lf 102258474123308) (lf 56630687883331) (lf 56630687883331)) (node (lf 15101321375) (lf 1026943867457142880) (lf 15101321375) (lf 15101321375)) (node (lf 3178789) (lf 8560081975002093977638) (lf 3178789) (lf 3178789)))) (node (node (node (lf 581639) (lf 3244383) (lf 581639) (lf 581639)) (node (lf 57727112224777) (lf 100059182432280) (lf 57727112224777) (lf 57727112224777)) (node (lf 8707854109071898083468) (lf 131949449314348) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 127008828350631) (lf 1103509463195516966) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 3288473609) (lf 117656804573208) (lf 3288473609) (lf 3288473609)) (node (lf 3557187619) (lf 1035913683047612444) (lf 3557187619) (lf 3557187619)) (node (lf 46734814781461) (lf 123153356161076) (lf 46734814781461) (lf 46734814781461)) (node (lf 1657386792662138928) (lf 666609712812425228) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 963870385950048390) (lf 102263641554996) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 35738356162593) (lf 123151745187880) (lf 35738356162593) (lf 35738356162593)) (node (lf 15101272277) (lf 8412697187890150195264) (lf 15101272277) (lf 15101272277)) (node (lf 3195139) (lf 7674728321559367811092) (lf 3195139) (lf 3195139))) (node (node (lf 53328528777233) (lf 1008918475777507404) (lf 53328528777233) (lf 53328528777233)) (node (lf 14564335815) (lf 963870381587218476) (lf 14564335815) (lf 14564335815)) (node (lf 1585320401054597152) (lf 134702523547656) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3211569) (lf 1044936280029069354) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 286739) (lf 3227973) (lf 936859785516154954) (lf 286739)) (node (lf 12013887651) (lf 119856096542810) (lf 12013887651) (lf 12013887651)) (node (lf 1044953874766020744) (lf 1008911876090232876) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 15369789603) (lf 134700107022356) (lf 15369789603) (lf 15369789603))) (node (node (lf 1269899) (lf 3391851) (lf 1269899) (lf 1269899)) (node (lf 3020251149) (lf 1008908577555300376) (lf 3020251149) (lf 3020251149)) (node (lf 16040714439) (lf 1080966172666970164) (lf 16040714439) (lf 16040714439)) (node (lf 66527500738601) (lf 134705744511038) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 12013707411) (lf 105562176487464) (lf 12013707411) (lf 12013707411)) (node (lf 135802102669479) (lf 1035913683047710748) (lf 135802102669479) (lf 135802102669479)) (node (lf 65427317907527) (lf 8265096208204882935862) (lf 65427317907527) (lf 65427317907527)) (node (lf 679987) (lf 8560027917512914272268) (lf 679987) (lf 679987))) (node (node (lf 102815008792731) (lf 123154362794036) (lf 102815008792731) (lf 102815008792731)) (node (lf 15235342531) (lf 1026937269984591912) (lf 15235342531) (lf 15235342531)) (node (lf 999920078253801626) (lf 8855401042256591503444) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3293453) (lf 828755800259641370) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1335443) (lf 3457357) (lf 1335443) (lf 1335443)) (node (lf 125355399856260) (lf 954848888546885656) (lf 125355399856260) (lf 125355399856260)) (node (lf 981897982156300426) (lf 1008922871206674476) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 130307766132901) (lf 16442179616) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 385041) (lf 3506547) (lf 385041) (lf 385041)) (node (lf 11879702699) (lf 1008922871206674456) (lf 11879702699) (lf 11879702699)) (node (lf 14027432081) (lf 112157300195380) (lf 14027432081) (lf 14027432081)) (node (lf 1630361895557480490) (lf 675614713043927048) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 46731190509573) (lf 102263641554988) (lf 46731190509573) (lf 46731190509573)) (node (lf 3959840795) (lf 864776897476165660) (lf 3959840795) (lf 3959840795)) (node (lf 118211661586583) (lf 1035927976967716918) (lf 118211661586583) (lf 118211661586583)) (node (lf 8121147495) (lf 6051207677487115059220) (lf 8121147495) (lf 8121147495))) (node (node (lf 2214830101) (lf 963870381587218443) (lf 2214830101) (lf 2214830101)) (node (lf 125907840311491) (lf 123153356161064) (lf 125907840311491) (lf 125907840311491)) (node (lf 52232909938767) (lf 8855446079352376918102) (lf 52232909938767) (lf 52232909938767)) (node (lf 3293463) (lf 7674638258362913259556) (lf 3293463) (lf 3293463)))) (node (node (node (lf 11074084997) (lf 3490135) (lf 11074084997) (lf 11074084997)) (node (lf 1035923583015338118) (lf 3490021400) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 121509793849485) (lf 119854821228588) (lf 121509793849485) (lf 121509793849485)) (node (lf 108203214782563847118798886) (lf 1103500666968145956) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1433735) (lf 9060057112) (lf 1433735) (lf 1433735)) (node (lf 91882494649641645491191824) (lf 1035951066443415576) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 6107586579) (lf 1080981565829988404) (lf 6107586579) (lf 6107586579)) (node (lf 132507192058031) (lf 828755799051681800) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 47830836387863) (lf 123151745122315) (lf 47830836387863) (lf 47830836387863)) (node (lf 434221) (lf 119852807585832) (lf 434221) (lf 434221)) (node (lf 53332287348761) (lf 8043735284817523802176) (lf 53332287348761) (lf 53332287348761)) (node (lf 2007277) (lf 8191093040436098662420) (lf 2007277) (lf 2007277))) (node (node (lf 6375596059) (lf 102263910383674) (lf 6375596059) (lf 6375596059)) (node (lf 12027736550504854511622) (lf 117653515960364) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 14967070927) (lf 8855473108646722584676) (lf 14967070927) (lf 14967070927)) (node (lf 3260711) (lf 909828290939273254) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1630343) (lf 3375457) (lf 1630343) (lf 1630343)) (node (lf 1400875) (lf 116553870114840) (lf 1400875) (lf 1400875)) (node (lf 6376005711) (lf 954863182198259764) (lf 6376005711) (lf 6376005711)) (node (lf 135805189808295) (lf 134701986070576) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 5436219409) (lf 9060679704) (lf 5436219409) (lf 5436219409)) (node (lf 92484965266054652776169490) (lf 837755296490553372) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1531270608053633044) (lf 126450951569460) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 132507192107185) (lf 6493920523659648335884) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 13745439023113) (lf 105562176487476) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953518256) (lf 131948911951912) (lf 12953518256) (lf 12953518256)) (node (lf 52232909840411) (lf 8486529200181396406336) (lf 52232909840411) (lf 52232909840411)) (node (lf 3318163) (lf 8560289130689348747284) (lf 3318163) (lf 3318163))) (node (node (lf 87046200935750735069642768) (lf 963886877550231636) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 14564253833) (lf 1035927976698888236) (lf 14564253833) (lf 14564253833)) (node (lf 1013431976714764496) (lf 1103492968507588616) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3326257) (lf 891813893100847152) (lf 3326257) (lf 3326257))))) (node (node (node (node (lf 1106053) (lf 3211591) (lf 1044957171689521246) (lf 1106053)) (node (lf 55528088969251) (lf 1035951068926492768) (lf 55528088969251) (lf 55528088969251)) (node (lf 58829174317131) (lf 1080969471201902636) (lf 58829174317131) (lf 58829174317131)) (node (lf 1876069) (lf 1103472078725873686) (lf 1876069) (lf 1876069))) (node (node (lf 42334217805837) (lf 3539307) (lf 42334217805837) (lf 42334217805837)) (node (lf 11068262641749675245580) (lf 1008911876090232856) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 62128917192781) (lf 963875879145439284) (lf 62128917192781) (lf 62128917192781)) (node (lf 13282196226605860044840) (lf 1103500669920936016) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 14161207443) (lf 123154362794024) (lf 14161207443) (lf 14161207443)) (node (lf 828762948696850582) (lf 7084369465202851627036) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 103367511405016791359471638) (lf 8265105215404137693238) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2007251) (lf 7453250294686092181516) (lf 2007251) (lf 2007251))) (node (node (lf 120409073885339) (lf 125351036878859) (lf 120409073885339) (lf 120409073885339)) (node (lf 1613893) (lf 1008923970718318632) (lf 1613893) (lf 1613893)) (node (lf 14832853197) (lf 8486511196778003169364) (lf 14832853197) (lf 14832853197)) (node (lf 3244303) (lf 936839987327189024) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1089541) (lf 3244369) (lf 1089541) (lf 1089541)) (node (lf 30239724216359) (lf 85769020735512) (lf 30239724216359) (lf 30239724216359)) (node (lf 44535388921925) (lf 116556286296108) (lf 44535388921925) (lf 44535388921925)) (node (lf 9003074085041039229092) (lf 134704670638112) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 647199) (lf 3424633) (lf 647199) (lf 647199)) (node (lf 16040452267) (lf 1080980466318344216) (lf 16040452267) (lf 16040452267)) (node (lf 16175079633) (lf 981901273039798324) (lf 16175079633) (lf 16175079633)) (node (lf 15906676941) (lf 101164196823048) (lf 15906676941) (lf 15906676941))) (node (node (lf 83418980732527781374738436) (lf 105557411594251) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12550815914) (lf 8855392004271011168284) (lf 12550815914) (lf 12550815914)) (node (lf 135804116066455) (lf 8043645209526441345082) (lf 135804116066455) (lf 135804116066455)) (node (lf 7986798647) (lf 6051225691885624573972) (lf 7986798647) (lf 7986798647))) (node (node (lf 86321998758028) (lf 100062672109579) (lf 86321998758028) (lf 86321998758028)) (node (lf 15369674949) (lf 125352379449384) (lf 15369674949) (lf 15369674949)) (node (lf 12913153249393488019486) (lf 8855473100950141190230) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3244315) (lf 936849888569327652) (lf 3244315) (lf 3244315)))) (node (node (node (lf 13221601413) (lf 3277145) (lf 13221601413) (lf 13221601413)) (node (lf 26940786663461) (lf 117653515894808) (lf 26940786663461) (lf 26940786663461)) (node (lf 121510062301325) (lf 1080987063388209196) (lf 121510062301325) (lf 121510062301325)) (node (lf 135805726957799) (lf 134702523793446) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 1695919) (lf 3489857547) (lf 1695919) (lf 1695919)) (node (lf 105564995960976) (lf 1080989262411497496) (lf 105564995960976) (lf 105564995960976)) (node (lf 14295916691) (lf 1035947767908483124) (lf 14295916691) (lf 14295916691)) (node (lf 16040911023) (lf 891813890416492552) (lf 16040911023) (lf 16040911023))) (node (node (lf 84023517438318590189256710) (lf 126450682658827) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 35738356244527) (lf 131948911886376) (lf 35738356244527) (lf 35738356244527)) (node (lf 66526426865689) (lf 8855392024062220468288) (lf 66526426865689) (lf 66526426865689)) (node (lf 16577847519) (lf 6494019607249497178132) (lf 16577847519) (lf 16577847519))) (node (node (lf 10671579287) (lf 963875882433953856) (lf 10671579287) (lf 10671579287)) (node (lf 14430101703) (lf 126450682724396) (lf 14430101703) (lf 14430101703)) (node (lf 8265145767599913156766) (lf 1080989262948466788) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3522857) (lf 1044936279760633894) (lf 3522857) (lf 3522857)))) (node (node (node (lf 79790579942186610048679940) (lf 3514795) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 90068884478223274941366282) (lf 125351036878872) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7449731147) (lf 1035927976698888244) (lf 7449731147) (lf 7449731147)) (node (lf 9076843046387410583718) (lf 1103500667773452336) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 11879456905) (lf 864776899422322716) (lf 11879456905) (lf 11879456905)) (node (lf 12550824099) (lf 1026906483658686492) (lf 12550824099) (lf 12550824099)) (node (lf 121510330671253) (lf 131949449314356) (lf 121510330671253) (lf 121510330671253)) (node (lf 132507057856689) (lf 7305577262904345001996) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 48929945346057) (lf 112155286732811) (lf 48929945346057) (lf 48929945346057)) (node (lf 1597507) (lf 100062672109608) (lf 1597507) (lf 1597507)) (node (lf 1558297154224209946) (lf 1080969471739166784) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3514795) (lf 828752501456273430) (lf 3514795) (lf 3514795))) (node (node (lf 2617548835) (lf 1026937269984591883) (lf 2617548835) (lf 2617548835)) (node (lf 14027366537) (lf 864793387331960876) (lf 14027366537) (lf 14027366537)) (node (lf 123709823844560) (lf 1103509461182251016) (lf 123709823844560) (lf 123709823844560)) (node (lf 3359031) (lf 1071957878195994672) (lf 3359031) (lf 3359031)))))) (node (node (node (node (node (lf 155653) (lf 3277119) (lf 909834889216999492) (lf 155653)) (node (lf 11208532131) (lf 1008923970718318599) (lf 11208532131) (lf 11208532131)) (node (lf 14564335753) (lf 1035930175722176556) (lf 14564335753) (lf 14564335753)) (node (lf 6778806307) (lf 1103475376589717516) (lf 6778806307) (lf 6778806307))) (node (node (lf 9731907717) (lf 3506533) (lf 9731907717) (lf 9731907717)) (node (lf 102266259726474) (lf 864791188308672536) (lf 102266259726474) (lf 102266259726474)) (node (lf 14027448519) (lf 918836583665713204) (lf 14027448519) (lf 14027448519)) (node (lf 66527500755045) (lf 134704134553680) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1543675923) (lf 85769020735499) (lf 1543675923) (lf 1543675923)) (node (lf 1499191) (lf 864776894657495068) (lf 1499191) (lf 1499191)) (node (lf 9003002018649834291348) (lf 7896071254737473241142) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1085498367650955440) (lf 8559955859918876213260) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 1269787) (lf 117653515960327) (lf 1269787) (lf 1269787)) (node (lf 6644359235) (lf 981890277923356712) (lf 6644359235) (lf 6644359235)) (node (lf 121510733373595) (lf 8855473095452583051340) (lf 121510733373595) (lf 121510733373595)) (node (lf 3260681) (lf 909828289865531414) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1138823) (lf 3162443) (lf 1138823) (lf 1138823)) (node (lf 55528894341157) (lf 125351439925259) (lf 55528894341157) (lf 55528894341157)) (node (lf 99740291179273090748661770) (lf 1008918473160097836) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1603336999258325028) (lf 1103509462121775126) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 112710479126669) (lf 3342703) (lf 112710479126669) (lf 112710479126669)) (node (lf 7449485359) (lf 963882476215304216) (lf 7449485359) (lf 7449485359)) (node (lf 12396716473473078755344) (lf 105560230330420) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 16175145189) (lf 666607513789169672) (lf 16175145189) (lf 16175145189))) (node (node (lf 29138736029715) (lf 131948911853579) (lf 29138736029715) (lf 29138736029715)) (node (lf 1107986125593821334) (lf 819740902141902876) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 135804653084887) (lf 963870383869182006) (lf 135804653084887) (lf 135804653084887)) (node (lf 1859795) (lf 891813890684928012) (lf 1859795) (lf 1859795))) (node (node (lf 8043618172539944263818) (lf 131948911951883) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 11953868503918561476612) (lf 1026940568519524392) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 14832804045) (lf 8855464092651374805076) (lf 14832804045) (lf 14832804045)) (node (lf 3195157) (lf 127555697704992) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1409392645) (lf 3391829) (lf 1409392645) (lf 1409392645)) (node (lf 88859811084653856798556166) (lf 117653515862040) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1495237412451287052) (lf 117654858416172) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 61029942616135) (lf 1103478676735262756) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1302673) (lf 3187075) (lf 1302673) (lf 1302673)) (node (lf 62125695688745) (lf 1035945568885194776) (lf 62125695688745) (lf 62125695688745)) (node (lf 1728595) (lf 1080980466318344244) (lf 1728595) (lf 1728595)) (node (lf 62129856897071) (lf 828752500516749320) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 954848892909928580) (lf 116553870049291) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 532539) (lf 8855464061865049227292) (lf 532539) (lf 532539)) (node (lf 9076798002144061472918) (lf 8486529196882861523002) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16577781975) (lf 6272631656766815633428) (lf 16577781975) (lf 16577781975))) (node (node (lf 1302559) (lf 954865384644313146) (lf 1302559) (lf 1302559)) (node (lf 125908377182341) (lf 8053932072) (lf 125908377182341) (lf 125908377182341)) (node (lf 123710025195679) (lf 1026940569861783642) (lf 123710025195679) (lf 123710025195679)) (node (lf 3244321) (lf 8781695104366632828964) (lf 3244321) (lf 3244321)))) (node (node (node (lf 73735) (lf 3473755) (lf 73735) (lf 73735)) (node (lf 57727112241161) (lf 7113900056) (lf 57727112241161) (lf 57727112241161)) (node (lf 8707800064226900869260) (lf 125352379449388) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 128108608413863) (lf 1103496269055787046) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 3288473613) (lf 105562176487448) (lf 3288473613) (lf 3288473613)) (node (lf 1466419) (lf 85764860084252) (lf 1466419) (lf 1466419)) (node (lf 14698569875) (lf 1035951066443415604) (lf 14698569875) (lf 14698569875)) (node (lf 62129856716849) (lf 8781695088973470040072) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 118209782210711) (lf 9329115180) (lf 118209782210711) (lf 118209782210711)) (node (lf 11732417495893667069982) (lf 116553870114856) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 123709622509781) (lf 963875880487796800) (lf 123709622509781) (lf 123709622509781)) (node (lf 16510730462) (lf 1044936278552674324) (lf 16510730462) (lf 16510730462))) (node (node (lf 53328528793625) (lf 105562176831552) (lf 53328528793625) (lf 53328528793625)) (node (lf 14564253893) (lf 864791188308672556) (lf 14564253893) (lf 14564253893)) (node (lf 53332287299617) (lf 1103472077786349576) (lf 53332287299617) (lf 53332287299617)) (node (lf 3309867) (lf 828759099868315690) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 155659) (lf 3547567) (lf 999907981276201030) (lf 155659)) (node (lf 11476983971) (lf 1008926172358901850) (lf 11476983971) (lf 11476983971)) (node (lf 972891882010476680) (lf 954868679756480556) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 7181459491) (lf 1103472078591655956) (lf 7181459491) (lf 7181459491))) (node (node (lf 352267) (lf 3309929) (lf 352267) (lf 352267)) (node (lf 26941055131661) (lf 864793387331960856) (lf 26941055131661) (lf 26941055131661)) (node (lf 14966972619) (lf 1026922976333217844) (lf 14966972619) (lf 14966972619)) (node (lf 66527500754985) (lf 134703462531134) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 3422773267) (lf 3489988619) (lf 3422773267) (lf 3422773267)) (node (lf 101717107957927) (lf 981870486713958428) (lf 101717107957927) (lf 101717107957927)) (node (lf 48934106488855) (lf 864791191127326774) (lf 48934106488855) (lf 48934106488855)) (node (lf 974899) (lf 8781343810401557757964) (lf 974899) (lf 974899))) (node (node (lf 85232590831888008332066826) (lf 119855827861556) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 15235326147) (lf 112158239719464) (lf 15235326147) (lf 15235326147)) (node (lf 120410684874907) (lf 8265105231896812109908) (lf 120410684874907) (lf 120410684874907)) (node (lf 3195149) (lf 1071957876451164182) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1204363) (lf 3342667) (lf 1204363) (lf 1204363)) (node (lf 15302172834) (lf 9329115242) (lf 15302172834) (lf 15302172834)) (node (lf 120410416439491) (lf 112158239719468) (lf 120410416439491) (lf 120410416439491)) (node (lf 130307497681093) (lf 134701180551200) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 918820095555379338) (lf 3359091) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 4228243495) (lf 112158239719448) (lf 4228243495) (lf 4228243495)) (node (lf 16174948559) (lf 963882476215304244) (lf 16174948559) (lf 16174948559)) (node (lf 1630363545429098570) (lf 828743704423596040) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 46731190542357) (lf 3490021387) (lf 46731190542357) (lf 46731190542357)) (node (lf 12886417590) (lf 837755300651417628) (lf 12886417590) (lf 12886417590)) (node (lf 135804250415255) (lf 8412724203990356328502) (lf 135804250415255) (lf 135804250415255)) (node (lf 2007269) (lf 1071957875780075532) (lf 2007269) (lf 2007269))) (node (node (lf 18143888236557) (lf 9329115188) (lf 18143888236557) (lf 18143888236557)) (node (lf 14295802051) (lf 1026943867054456872) (lf 14295802051) (lf 14295802051)) (node (lf 1826911) (lf 8486484176279750525014) (lf 1826911) (lf 1826911)) (node (lf 3162391) (lf 8781397866791225835556) (lf 3162391) (lf 3162391)))) (node (node (node (lf 4630814725) (lf 3359063) (lf 4630814725) (lf 4630814725)) (node (lf 127005875298467) (lf 126450682626072) (lf 127005875298467) (lf 127005875298467)) (node (lf 114912724082829) (lf 1026940568519524396) (lf 114912724082829) (lf 114912724082829)) (node (lf 56631493189671) (lf 1103490771363348516) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 1433739) (lf 9060024331) (lf 1433739) (lf 1433739)) (node (lf 62126769446953) (lf 1080983764853276696) (lf 62126769446953) (lf 62126769446953)) (node (lf 5839151171) (lf 1026938369496236084) (lf 5839151171) (lf 5839151171)) (node (lf 13503521126143398363182) (lf 828753600028393480) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 116558702747780) (lf 119852807585803) (lf 116558702747780) (lf 116558702747780)) (node (lf 532533) (lf 102258474057768) (lf 532533) (lf 532533)) (node (lf 66526426882133) (lf 8412634137495366893632) (lf 66526426882133) (lf 66526426882133)) (node (lf 206716307161192) (lf 7305649324896429572116) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 6375612447) (lf 1026922976333217803) (lf 6375612447) (lf 6375612447)) (node (lf 12027664488512300269574) (lf 105557411659820) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 122610245099727) (lf 8855464099248444571744) (lf 122610245099727) (lf 122610245099727)) (node (lf 3162407) (lf 101166210334758) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1122439) (lf 3277151) (lf 1122439) (lf 1122439)) (node (lf 57727649128457) (lf 102258474123288) (lf 57727649128457) (lf 57727649128457)) (node (lf 1695823) (lf 837769590141796404) (lf 1695823) (lf 1695823)) (node (lf 135805726941383) (lf 1103478677137915946) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 5435957257) (lf 123151744958471) (lf 5435957257) (lf 5435957257)) (node (lf 3959873587) (lf 1080949679992406044) (lf 3959873587) (lf 3959873587)) (node (lf 48933972254741) (lf 1035953265466703924) (lf 48933972254741) (lf 48933972254741)) (node (lf 1657386792661942320) (lf 6051198665889813790732) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 963870386419851398) (lf 102258474123275) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 4362477601) (lf 125351036878888) (lf 4362477601) (lf 4362477601)) (node (lf 123159866687700) (lf 8855419045659984740416) (lf 123159866687700) (lf 123159866687700)) (node (lf 3227907) (lf 7674755343157132083220) (lf 3227907) (lf 3227907))) (node (node (lf 53328528744465) (lf 112157300195339) (lf 53328528744465) (lf 53328528744465)) (node (lf 15638077639) (lf 981884780365135916) (lf 15638077639) (lf 15638077639)) (node (lf 123710025212121) (lf 134699301715976) (lf 123710025212121) (lf 123710025212121)) (node (lf 3244337) (lf 1071957877793341482) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 548883) (lf 3260741) (lf 1044946176573243466) (lf 548883)) (node (lf 15235113123) (lf 1026943869403299936) (lf 15235113123) (lf 15235113123)) (node (lf 1044953874766004360) (lf 1026926274868150316) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 15504007363) (lf 1103500665894404116) (lf 15504007363) (lf 15504007363))) (node (node (lf 1400971) (lf 3441003) (lf 1400971) (lf 1400971)) (node (lf 3288703013) (lf 1035930175722176536) (lf 3288703013) (lf 3288703013)) (node (lf 16040845519) (lf 102262634922036) (lf 16040845519) (lf 16040845519)) (node (lf 66528037642281) (lf 1103496271069052996) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 14161191059) (lf 116557292929064) (lf 14161191059) (lf 14161191059)) (node (lf 135802102669463) (lf 85769020932124) (lf 135802102669463) (lf 135802102669463)) (node (lf 52232641372183) (lf 954863183674900534) (lf 52232641372183) (lf 52232641372183)) (node (lf 1666396739890462770) (lf 828753600296828940) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 120407194837147) (lf 123151745187851) (lf 120407194837147) (lf 120407194837147)) (node (lf 14161633475) (lf 1035944469373550632) (lf 14161633475) (lf 14161633475)) (node (lf 990912328639266970) (lf 963886876543598676) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3326221) (lf 828759098794573850) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1597587) (lf 3490125) (lf 1597587) (lf 1597587)) (node (lf 15302172804) (lf 1008892084880637976) (lf 15302172804) (lf 15302172804)) (node (lf 981896882577490058) (lf 1026937269984591916) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 128108474179749) (lf 134703328296992) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 647185) (lf 3252619) (lf 647185) (lf 647185)) (node (lf 11879702695) (lf 1026937269984591896) (lf 11879702695) (lf 11879702695)) (node (lf 132506252353741) (lf 1080976068271767604) (lf 132506252353741) (lf 132506252353741)) (node (lf 13355938164155175485482) (lf 828744803935240200) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 46732801187861) (lf 102258474057739) (lf 46732801187861) (lf 46732801187861)) (node (lf 34638576115755) (lf 8412670146501176623132) (lf 34638576115755) (lf 34638576115755)) (node (lf 135804653068487) (lf 1080963973644107830) (lf 135804653068487) (lf 135804653068487)) (node (lf 8121147479) (lf 828744804740546580) (lf 8121147479) (lf 8121147479))) (node (node (lf 2214830093) (lf 981884780365135883) (lf 2214830093) (lf 2214830093)) (node (lf 125908377182403) (lf 1035953265466703912) (lf 125908377182403) (lf 125908377182403)) (node (lf 12913153249393756520526) (lf 1008923972329013334) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 3326231) (lf 8560081973902582349860) (lf 3326231) (lf 3326231)))) (node (node (node (lf 13221568645) (lf 3178841) (lf 13221568645) (lf 13221568645)) (node (lf 1035927981061849222) (lf 102258474057752) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 130305886871693) (lf 1026943867054456876) (lf 130305886871693) (lf 130305886871693)) (node (lf 131407277777123) (lf 1103503965503078436) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 1695879) (lf 2952986635) (lf 1695879) (lf 1695879)) (node (lf 91882494649641645491159056) (lf 1080987063388209176) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 14430150867) (lf 117655797940276) (lf 14430150867) (lf 14430150867)) (node (lf 16175194319) (lf 828759097586614280) (lf 16175194319) (lf 16175194319))) (node (node (lf 47832447000599) (lf 123154631229484) (lf 47832447000599) (lf 47832447000599)) (node (lf 434205) (lf 123151745122344) (lf 434205) (lf 434205)) (node (lf 66526426882073) (lf 8265096213702441074752) (lf 66526426882073) (lf 66526426882073)) (node (lf 2007261) (lf 8781388850795878055956) (lf 2007261) (lf 2007261))) (node (node (lf 4228112407) (lf 102263642062906) (lf 4228112407) (lf 4228112407)) (node (lf 98531217821735768159698950) (lf 119852807651372) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 14967070879) (lf 1035953266674679908) (lf 14967070879) (lf 14967070879)) (node (lf 3309863) (lf 936849888703545382) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1122313) (lf 3408225) (lf 1122313) (lf 1122313)) (node (lf 58827831877675) (lf 117653515960344) (lf 58827831877675) (lf 58827831877675)) (node (lf 7449747535) (lf 963870381587218484) (lf 7449747535) (lf 7449747535)) (node (lf 9076870068535266394310) (lf 1103489672657010736) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 9731940489) (lf 85764859985931) (lf 9731940489) (lf 9731940489)) (node (lf 12550856883) (lf 864776894657429532) (lf 12550856883) (lf 12550856883)) (node (lf 119311307530389) (lf 126451891093556) (lf 119311307530389) (lf 119311307530389)) (node (lf 132507192074449) (lf 828743704692031500) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 48929945346069) (lf 105557411659787) (lf 48929945346069) (lf 48929945346069)) (node (lf 1581240) (lf 8053489704) (lf 1581240) (lf 1581240)) (node (lf 50033349713947) (lf 1026926275271098432) (lf 50033349713947) (lf 50033349713947)) (node (lf 3326211) (lf 101165136347158) (lf 3326211) (lf 3326211))) (node (node (lf 87046201075363972919820304) (lf 1008922873824018516) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 15637995657) (lf 100062672109612) (lf 15637995657) (lf 15637995657)) (node (lf 123709958095064) (lf 1103496267042521096) (lf 123709958095064) (lf 123709958095064)) (node (lf 3277107) (lf 936849889374634032) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 1138821) (lf 3227975) (lf 1071984267011932264) (lf 1138821)) (node (lf 55528894275619) (lf 123154362876000) (lf 55528894275619) (lf 55528894275619)) (node (lf 58829979623499) (lf 105561169854508) (lf 58829979623499) (lf 58829979623499)) (node (lf 55531981545509) (lf 1103478675795738646) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 80999653353768227677749252) (lf 3162479) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1433647) (lf 1026926274868150296) (lf 1433647) (lf 1433647)) (node (lf 62128917192721) (lf 981890277923356724) (lf 62128917192721) (lf 62128917192721)) (node (lf 13282196226605860028456) (lf 1103509466550960216) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 12013756563) (lf 125353386082344) (lf 12013756563) (lf 12013756563)) (node (lf 1107986675685277862) (lf 7822239228152575868956) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 122610110882003) (lf 8412679167994082541622) (lf 122610110882003) (lf 122610110882003)) (node (lf 2007219) (lf 8560054939110678544396) (lf 2007219) (lf 2007219))) (node (node (lf 120409073901723) (lf 126450682724363) (lf 120409073901723) (lf 120409073901723)) (node (lf 55530505150531) (lf 1026938369496236072) (lf 55530505150531) (lf 55530505150531)) (node (lf 14832853149) (lf 1008922871877861460) (lf 14832853149) (lf 14832853149)) (node (lf 3260687) (lf 101166478606368) (lf 3260687) (lf 3260687)))) (node (node (node (lf 872488965) (lf 3260753) (lf 872488965) (lf 872488965)) (node (lf 56628003282983) (lf 1080949679992307736) (lf 56628003282983) (lf 56628003282983)) (node (lf 44535388921869) (lf 981902372551442476) (lf 44535388921869) (lf 44535388921869)) (node (lf 9003056068993060733092) (lf 134705073340448) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 647215) (lf 3449251) (lf 647215) (lf 647215)) (node (lf 16040452263) (lf 116556286296088) (lf 16040452263) (lf 16040452263)) (node (lf 15101206673) (lf 1008922871206674484) (lf 15101206673) (lf 15101206673)) (node (lf 131957302001868) (lf 972852292208558088) (lf 131957302001868) (lf 131957302001868))) (node (node (lf 83418980840614172431630340) (lf 112155286667271) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12550815898) (lf 954848890963263516) (lf 12550815898) (lf 12550815898)) (node (lf 9076798002144061571270) (lf 864793391090106426) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7986667575) (lf 101165002129428) (lf 7986667575) (lf 7986667575))) (node (node (lf 120956816408724) (lf 100064887128118) (lf 120956816408724) (lf 120956816408724)) (node (lf 14295801989) (lf 126450951569448) (lf 14295801989) (lf 14295801989)) (node (lf 12913148743045081579550) (lf 1035945570093285462) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3277083) (lf 972878685588357156) (lf 3277083) (lf 3277083)))) (node (node (node (lf 11074183301) (lf 3342681) (lf 11074183301) (lf 11074183301)) (node (lf 22542605918217) (lf 119852807585816) (lf 22542605918217) (lf 22542605918217)) (node (lf 130306155323533) (lf 123153356161068) (lf 130306155323533) (lf 130306155323533)) (node (lf 131407277777095) (lf 134701314981926) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 7600842271574581133446) (lf 9328558104) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 131954281685166) (lf 125352379449368) (lf 131954281685166) (lf 131954281685166)) (node (lf 14698602707) (lf 119853881704500) (lf 14698602707) (lf 14698602707)) (node (lf 1080995317645164718) (lf 972878683709308936) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 84023517546408279848181766) (lf 7113900043) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 35738356244511) (lf 8053424168) (lf 35738356244511) (lf 35738356244511)) (node (lf 66526963769369) (lf 954868682172563520) (lf 66526963769369) (lf 66526963769369)) (node (lf 16510730462) (lf 828755799856988180) (lf 16510730462) (lf 16510730462))) (node (node (lf 14966579355) (lf 981890280943468608) (lf 14966579355) (lf 14966579355)) (node (lf 15503843527) (lf 7113965612) (lf 15503843527) (lf 15503843527)) (node (lf 1843297) (lf 1080990362460094566) (lf 1843297) (lf 1843297)) (node (lf 3162411) (lf 1071957877524906022) (lf 3162411) (lf 3162411)))) (node (node (node (lf 9739988966106397196292) (lf 3375461) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 90068884532267569981440010) (lf 126450682724376) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 6375989319) (lf 100062672109620) (lf 6375989319) (lf 6375989319)) (node (lf 9076870068535266164902) (lf 1103509463866605616) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 14026940553) (lf 954848891969896476) (lf 14026940553) (lf 14026940553)) (node (lf 12550824083) (lf 1035913683047645212) (lf 12550824083) (lf 12550824083)) (node (lf 9003002018649834406084) (lf 837769593363054646) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 132506789224625) (lf 7453151215494289850380) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 18143619751945) (lf 112159514787892) (lf 18143619751945) (lf 18143619751945)) (node (lf 4765294659) (lf 100063611633704) (lf 4765294659) (lf 4765294659)) (node (lf 1558295504352788506) (lf 8043744298613848326220) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3547567) (lf 828753600967917590) (lf 3547567) (lf 3547567))) (node (node (lf 2885984291) (lf 1026937272601968724) (lf 2885984291) (lf 2885984291)) (node (lf 15638143173) (lf 954865381221548076) (lf 15638143173) (lf 15638143173)) (node (lf 1859683) (lf 1103512759717183496) (lf 1859683) (lf 1859683)) (node (lf 3522871) (lf 8560262124484747264048) (lf 3522871) (lf 3522871)))))) (node (node (node (node (node (lf 286725) (lf 3309887) (lf 936856486981271620) (lf 286725)) (node (lf 11476967587) (lf 1008923973335646294) (lf 11476967587) (lf 11476967587)) (node (lf 15638077577) (lf 1080966172666970156) (lf 15638077577) (lf 15638077577)) (node (lf 7181492323) (lf 1103478675124649996) (lf 7181492323) (lf 7181492323))) (node (node (lf 79174032212100) (lf 3539301) (lf 79174032212100) (lf 79174032212100)) (node (lf 102266058326154) (lf 963870381587218456) (lf 102266058326154) (lf 102266058326154)) (node (lf 14966989007) (lf 954865381221548084) (lf 14966989007) (lf 14966989007)) (node (lf 57731273498665) (lf 134704671424600) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1812111379) (lf 9060057128) (lf 1812111379) (lf 1812111379)) (node (lf 34638307581975) (lf 918820090991247388) (lf 34638307581975) (lf 34638307581975)) (node (lf 1761367) (lf 8043645207327418089526) (lf 1761367) (lf 1761367)) (node (lf 1085497268139327664) (lf 8781316788803793485836) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 50031738724379) (lf 117656804573236) (lf 50031738724379) (lf 50031738724379)) (node (lf 13356277955) (lf 1026926274868150312) (lf 13356277955) (lf 13356277955)) (node (lf 122610245066955) (lf 1035940072535146572) (lf 122610245066955) (lf 122610245066955)) (node (lf 3293449) (lf 972878684648833046) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1204359) (lf 3195211) (lf 1204359) (lf 1204359)) (node (lf 55528357404677) (lf 1080989262411497483) (lf 55528357404677) (lf 55528357404677)) (node (lf 99740291233317385788735498) (lf 1035940071326973996) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1603338648727093284) (lf 1103472078994309146) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 702640716170477700) (lf 3408241) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 3154468903) (lf 1008918473160097816) (lf 3154468903) (lf 3154468903)) (node (lf 14027448525) (lf 1080969471201902644) (lf 14027448525) (lf 14027448525)) (node (lf 131957033582820) (lf 6051198663690790535176) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 46731190509587) (lf 9060679720) (lf 46731190509587) (lf 46731190509587)) (node (lf 12886417590) (lf 7084387479601361141788) (lf 12886417590) (lf 12886417590)) (node (lf 122610110881943) (lf 8412697182392592056374) (lf 122610110881943) (lf 122610110881943)) (node (lf 1859763) (lf 909828289194442764) (lf 1859763) (lf 1859763))) (node (node (lf 8043618172539877081226) (lf 8053489671) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 11953940561512599404548) (lf 1035947767908483112) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 14832803997) (lf 1026937271326900308) (lf 14832803997) (lf 14832803997)) (node (lf 3227925) (lf 6494001601647080685604) (lf 3227925) (lf 3227925)))) (node (node (node (lf 2483134469) (lf 3424597) (lf 2483134469) (lf 2483134469)) (node (lf 88859811120682653817520134) (lf 119852807553048) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 114912724082885) (lf 1080981565829988396) (lf 114912724082885) (lf 114912724082885)) (node (lf 61029942616103) (lf 134702523777060) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1433745) (lf 3219847) (lf 1433745) (lf 1433745)) (node (lf 35737416605737) (lf 117654858416152) (lf 35737416605737) (lf 35737416605737)) (node (lf 5839167571) (lf 116556286296116) (lf 5839167571) (lf 5839167571)) (node (lf 61030076833839) (lf 8560027915313891016712) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 116558702747794) (lf 117656804573228) (lf 116558702747794) (lf 116558702747794)) (node (lf 483381) (lf 1035913683316555804) (lf 483381) (lf 483381)) (node (lf 9076798001593970114710) (lf 8855464078357723643962) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577781943) (lf 6493992585651732906004) (lf 16577781943) (lf 16577781943))) (node (node (lf 2214846491) (lf 981886982408585274) (lf 2214846491) (lf 2214846491)) (node (lf 8412670172895966150788) (lf 131949449314344) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15101321431) (lf 119854821359706) (lf 15101321431) (lf 15101321431)) (node (lf 3277089) (lf 828755801064947750) (lf 3277089) (lf 3277089)))) (node (node (node (lf 188423) (lf 3490139) (lf 188423) (lf 188423)) (node (lf 26940786647049) (lf 131948911886360) (lf 26940786647049) (lf 26940786647049)) (node (lf 8707854109071898132620) (lf 126451891093548) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 131407143526599) (lf 1103500667102363686) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 5435957261) (lf 116557292929048) (lf 5435957261) (lf 5435957261)) (node (lf 3691421747) (lf 85765396955164) (lf 3691421747) (lf 3691421747)) (node (lf 8043744303020015894674) (lf 123152416636980) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 62129454063665) (lf 5534689831825006821388) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 819742003734659206) (lf 100064618266676) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 11732412989545260630046) (lf 117653515960360) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 14564384981) (lf 8855401031261475225664) (lf 14564384981) (lf 14564384981)) (node (lf 3162371) (lf 1044916484390240276) (lf 3162371) (lf 3162371))) (node (node (lf 18143888220177) (lf 1080969472745799744) (lf 18143888220177) (lf 18143888220177)) (node (lf 15637995717) (lf 918834384642424876) (lf 15637995717) (lf 15637995717)) (node (lf 1585320401457315920) (lf 1103473177297993736) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3522861) (lf 8560081977201117233194) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 286731) (lf 3178821) (lf 1044943977549987910) (lf 286731)) (node (lf 12013854883) (lf 1026940568519524363) (lf 12013854883) (lf 12013854883)) (node (lf 1044949476048404616) (lf 963875879145439276) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 15504023779) (lf 1103473178103300116) (lf 15504023779) (lf 15504023779))) (node (node (lf 614411) (lf 3342697) (lf 614411) (lf 614411)) (node (lf 3020251173) (lf 954865381221548056) (lf 3020251173) (lf 3020251173)) (node (lf 16040714443) (lf 1035930175722176564) (lf 16040714443) (lf 16040714443)) (node (lf 66528037642341) (lf 134703730999358) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 10134659219) (lf 100059182333963) (lf 10134659219) (lf 10134659219)) (node (lf 101717107957911) (lf 1008892084880834588) (lf 101717107957911) (lf 101717107957911)) (node (lf 52232641470535) (lf 8855301946572114755638) (lf 52232641470535) (lf 52232641470535)) (node (lf 811091) (lf 6272631652368769122316) (lf 811091) (lf 811091))) (node (node (lf 85232590957989897477251082) (lf 119852807651339) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 13624729795) (lf 963886874261880872) (lf 13624729795) (lf 13624729795)) (node (lf 999920078253867210) (lf 8412679184486756958292) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3244301) (lf 8560262110191096102934) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1335435) (lf 3375437) (lf 1335435) (lf 1335435)) (node (lf 125355399856260) (lf 85764859985944) (lf 125355399856260) (lf 125355399856260)) (node (lf 8043708269824413548682) (lf 963886874261880876) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 130307497681061) (lf 134701314785312) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 918820095354028164) (lf 3391859) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 7449468967) (lf 963886874261880856) (lf 7449468967) (lf 7449468967)) (node (lf 15101206733) (lf 981896874993221684) (lf 15101206733) (lf 15101206733)) (node (lf 1630363545429098538) (lf 7969660047360073564168) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 29138736029701) (lf 9328558124) (lf 29138736029701) (lf 29138736029701)) (node (lf 1573049) (lf 7896071240443822080028) (lf 1573049) (lf 1573049)) (node (lf 122609976631495) (lf 8486511180285328752694) (lf 122609976631495) (lf 122609976631495)) (node (lf 2007253) (lf 8560262104693537964044) (lf 2007253) (lf 2007253))) (node (node (lf 15944730714125) (lf 837769595309211702) (lf 15944730714125) (lf 15944730714125)) (node (lf 15369543875) (lf 1035951066443415592) (lf 15369543875) (lf 15369543875)) (node (lf 53332690034775) (lf 981902374564741206) (lf 53332690034775) (lf 53332690034775)) (node (lf 3227927) (lf 8560054952304818077732) (lf 3227927) (lf 3227927)))) (node (node (node (lf 9463472261) (lf 3408215) (lf 9463472261) (lf 9463472261)) (node (lf 127005875364007) (lf 131948911853592) (lf 127005875364007) (lf 127005875364007)) (node (lf 121509793849541) (lf 119853881704492) (lf 121509793849541) (lf 121509793849541)) (node (lf 65428391780423) (lf 1103492970386636836) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 1695883) (lf 85770966892568) (lf 1695883) (lf 1695883)) (node (lf 91880723694654925561987088) (lf 119854821228568) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 5839151123) (lf 1035945568885194804) (lf 5839151123) (lf 5839151123)) (node (lf 13503516619794991923246) (lf 8560036922513145774088) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1237015) (lf 119856096297004) (lf 1237015) (lf 1237015)) (node (lf 532525) (lf 105557411594280) (lf 532525) (lf 532525)) (node (lf 48934106603545) (lf 918839885153534016) (lf 48934106603545) (lf 48934106603545)) (node (lf 206716307161176) (lf 7453223277486374420500) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 2080595991) (lf 1035930177937129530) (lf 2080595991) (lf 2080595991)) (node (lf 12027736546106338197510) (lf 112155286732844) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 14967070935) (lf 8855473106447699329120) (lf 14967070935) (lf 14967070935)) (node (lf 3211559) (lf 882806693175001126) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1237127) (lf 3318163) (lf 1237127) (lf 1237127)) (node (lf 10920940892388331929636) (lf 105557411659800) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 5436465227) (lf 864791188308672564) (lf 5436465227) (lf 5436465227)) (node (lf 135805726941351) (lf 1103509463463952426) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 3288604689) (lf 125351036649483) (lf 3288604689) (lf 3288604689)) (node (lf 3691405347) (lf 85769960357916) (lf 3691405347) (lf 3691405347)) (node (lf 1531272257522516036) (lf 1080989262411497524) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 1657386792259289136) (lf 6124985642184786214924) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 7896026205551422750854) (lf 102263909990452) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1441187619047604256) (lf 126450682724392) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1794139) (lf 1008911876761583680) (lf 1794139) (lf 1794139)) (node (lf 3252619) (lf 8560226080294565445652) (lf 3252619) (lf 3252619))) (node (node (lf 53330676293657) (lf 112159246712908) (lf 53330676293657) (lf 53330676293657)) (node (lf 14027382921) (lf 1008906378532012076) (lf 14027382921) (lf 14027382921)) (node (lf 123710025212113) (lf 1103489669972656136) (lf 123710025212113) (lf 123710025212113)) (node (lf 3260721) (lf 8560262121186212380714) (lf 3260721) (lf 3260721))))) (node (node (node (node (lf 548899) (lf 3342661) (lf 1044949475108126800) (lf 548899)) (node (lf 8338730055520019054755) (lf 1026943867054456843) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1663051) (lf 1035933474257109036) (lf 1663051) (lf 1663051)) (node (lf 15504007331) (lf 1103509461987557396) (lf 15504007331) (lf 15504007331))) (node (node (lf 1663115) (lf 3457387) (lf 1663115) (lf 1663115)) (node (lf 26941055082509) (lf 954868679756480536) (lf 26941055082509) (lf 26941055082509)) (node (lf 1712209) (lf 918839882200645684) (lf 1712209) (lf 1712209)) (node (lf 13282160193960349040680) (lf 1103500669115629636) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 10403111059) (lf 116557561364520) (lf 10403111059) (lf 10403111059)) (node (lf 100617327796375) (lf 1080949679992504348) (lf 100617327796375) (lf 100617327796375)) (node (lf 103367511432038939215151174) (lf 954863184614424630) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2023669) (lf 8560036924712169029644) (lf 2023669) (lf 2023669))) (node (node (lf 102814874558611) (lf 123154631229492) (lf 102814874558611) (lf 102814874558611)) (node (lf 15235375299) (lf 1080980466318344232) (lf 15235375299) (lf 15235375299)) (node (lf 15101305051) (lf 981901275053113428) (lf 15101305051) (lf 15101305051)) (node (lf 3162383) (lf 8560262112390119358490) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1597603) (lf 3178833) (lf 1597603) (lf 1597603)) (node (lf 1368103) (lf 1026906483658555416) (lf 1368103) (lf 1368103)) (node (lf 981897982089117834) (lf 116555346772012) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 130307497435301) (lf 134703462531104) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 385035) (lf 3375481) (lf 385035) (lf 385035)) (node (lf 16040468655) (lf 1035944469373550616) (lf 16040468655) (lf 16040468655)) (node (lf 123709085556881) (lf 112158239719476) (lf 123709085556881) (lf 123709085556881)) (node (lf 16175177957) (lf 7969669054559328321544) (lf 16175177957) (lf 16175177957))) (node (node (lf 46732801122309) (lf 102263909990444) (lf 46732801122309) (lf 46732801122309)) (node (lf 34638576050203) (lf 8486457122796149047324) (lf 34638576050203) (lf 34638576050203)) (node (lf 122609976533143) (lf 100063612059702) (lf 122609976533143) (lf 122609976533143)) (node (lf 8121147447) (lf 7969669061156398088212) (lf 8121147447) (lf 8121147447))) (node (node (lf 86322065875085) (lf 1008906381149601846) (lf 86322065875085) (lf 86322065875085)) (node (lf 14295867589) (lf 125351439925288) (lf 14295867589) (lf 14295867589)) (node (lf 105784551419033653416149022) (lf 8855464093750886432854) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3162395) (lf 8781442902787499622436) (lf 3162395) (lf 3162395)))) (node (node (node (lf 10000375941) (lf 3211609) (lf 10000375941) (lf 10000375941)) (node (lf 1035927981531652230) (lf 105557411594264) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 130306155323589) (lf 1035951066443415596) (lf 130306155323589) (lf 130306155323589)) (node (lf 128108608643271) (lf 1103509463061299236) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 1433759) (lf 3489857543) (lf 1433759) (lf 1433759)) (node (lf 132504104607919) (lf 123153356161048) (lf 132504104607919) (lf 132504104607919)) (node (lf 14698586323) (lf 1008926169741606964) (lf 14698586323) (lf 14698586323)) (node (lf 16175194287) (lf 8560081958509419560968) (lf 16175194287) (lf 16175194287))) (node (node (lf 47832446984211) (lf 125353386082348) (lf 47832446984211) (lf 47832446984211)) (node (lf 368669) (lf 125351036813352) (lf 368669) (lf 368669)) (node (lf 66526963769429) (lf 8412670166292385923136) (lf 66526963769429) (lf 66526963769429)) (node (lf 1941725) (lf 6494001592850987663380) (lf 1941725) (lf 1941725))) (node (node (lf 6375596055) (lf 102263910498362) (lf 6375596055) (lf 6375596055)) (node (lf 14430036163) (lf 123151745187884) (lf 14430036163) (lf 14430036163)) (node (lf 14967038159) (lf 1080989262411546724) (lf 14967038159) (lf 14967038159)) (node (lf 3326247) (lf 972878685722574886) (lf 3326247) (lf 3326247)))) (node (node (node (lf 22541666164741) (lf 3440993) (lf 22541666164741) (lf 22541666164741)) (node (lf 32438747488291) (lf 119852807651352) (lf 32438747488291) (lf 32438747488291)) (node (lf 5302214727) (lf 981884780365135924) (lf 5302214727) (lf 5302214727)) (node (lf 9076870068535266394278) (lf 1103492971191943216) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 11879456909) (lf 85770967089180) (lf 11879456909) (lf 11879456909)) (node (lf 12282388643) (lf 954848888547016732) (lf 12282388643) (lf 12282388643)) (node (lf 117112149942421) (lf 131948912394292) (lf 117112149942421) (lf 117112149942421)) (node (lf 132507192074417) (lf 666609714825691148) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 18143619768329) (lf 105562444922932) (lf 18143619768329) (lf 18143619768329)) (node (lf 1581232) (lf 954863182198259752) (lf 1581232) (lf 1581232)) (node (lf 1558297154224275530) (lf 1035933474525855808) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3350935) (lf 972859988789952534) (lf 3350935) (lf 3350935))) (node (node (lf 87046201075363972919787536) (lf 1008922874092453972) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 14564335813) (lf 1080963973643681836) (lf 14564335813) (lf 14564335813)) (node (lf 123709958095056) (lf 1103500665089097736) (lf 123709958095056) (lf 123709958095056)) (node (lf 3391797) (lf 972878686393663536) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1204357) (lf 3260743) (lf 1044953867785797694) (lf 1204357)) (node (lf 29140078370853) (lf 1080987064931844192) (lf 29140078370853) (lf 29140078370853)) (node (lf 58829979639883) (lf 954875276826345516) (lf 58829979639883) (lf 58829979639883)) (node (lf 57731139018789) (lf 134702523662358) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 81000833945388945089052676) (lf 3244399) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3288719403) (lf 105560230330392) (lf 3288719403) (lf 3288719403)) (node (lf 12396644407632502292496) (lf 1008911876090232884) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 132506789404901) (lf 5460866824533992112136) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 14161240211) (lf 125351036780555) (lf 14161240211) (lf 14161240211)) (node (lf 1107986675685277846) (lf 7896026204447548293148) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 119311441748167) (lf 8486466144289054965814) (lf 119311441748167) (lf 119311441748167)) (node (lf 2023651) (lf 828759097855049740) (lf 2023651) (lf 2023651))) (node (node (lf 120409073868947) (lf 9060565044) (lf 120409073868947) (lf 120409073868947)) (node (lf 55531042021443) (lf 1035945568885194792) (lf 55531042021443) (lf 55531042021443)) (node (lf 15101305045) (lf 8855446078252865290324) (lf 15101305045) (lf 15101305045)) (node (lf 3293455) (lf 108863999754272) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1409359877) (lf 3293521) (lf 1409359877) (lf 1409359877)) (node (lf 56628540153895) (lf 85769960259608) (lf 56628540153895) (lf 56628540153895)) (node (lf 42336231399437) (lf 1008923970718318636) (lf 42336231399437) (lf 42336231399437)) (node (lf 9003074083391570215076) (lf 134705744511008) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 81605370723245044590002182) (lf 3473785) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1071953480082866342) (lf 981902372551442456) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 16174948497) (lf 1026937269984591924) (lf 16174948497) (lf 16174948497)) (node (lf 1957999) (lf 1044909887320227848) (lf 1957999) (lf 1957999))) (node (node (lf 117108525670547) (lf 112155286667275) (lf 117108525670547) (lf 117108525670547)) (node (lf 12550750362) (lf 8486511165991677591580) (lf 12550750362) (lf 12550750362)) (node (lf 8191327264458147414166) (lf 7896161328929044070458) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2023655) (lf 972858889278324756) (lf 2023655) (lf 2023655))) (node (node (lf 120956816408716) (lf 100064618807350) (lf 120956816408716) (lf 120956816408716)) (node (lf 15369543813) (lf 1080990361923141672) (lf 15369543813) (lf 15369543813)) (node (lf 123710025195735) (lf 117655798104150) (lf 123710025195735) (lf 123710025195735)) (node (lf 3293467) (lf 1044936279626416164) (lf 3293467) (lf 3293467)))) (node (node (node (lf 13221666949) (lf 3359067) (lf 13221666949) (lf 13221666949)) (node (lf 57727112241189) (lf 123151745122328) (lf 57727112241189) (lf 57727112241189)) (node (lf 130305886822541) (lf 1035953265466703916) (lf 130305886822541) (lf 130305886822541)) (node (lf 131407277777063) (lf 1103489671985922086) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1187857) (lf 100064618266648) (lf 1187857) (lf 1187857)) (node (lf 131953275027600) (lf 126451891093528) (lf 131953275027600) (lf 131953275027600)) (node (lf 14430134467) (lf 1080983764853276724) (lf 14430134467) (lf 14430134467)) (node (lf 1974385) (lf 999900281473581064) (lf 1974385) (lf 1974385))) (node (node (lf 84023517546408279781031942) (lf 131948911886347) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 35738356211759) (lf 102258474123304) (lf 35738356211759) (lf 35738356211759)) (node (lf 12691792317210438565912) (lf 8043744292016778559552) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 2015470) (lf 8560054943508725055508) (lf 2015470) (lf 2015470))) (node (node (lf 14966579351) (lf 1008911878707740736) (lf 14966579351) (lf 14966579351)) (node (lf 15503909063) (lf 131948911951916) (lf 15503909063) (lf 15503909063)) (node (lf 53332690018385) (lf 1103463281693196296) (lf 53332690018385) (lf 53332690018385)) (node (lf 3195179) (lf 8560199068592405823526) (lf 3195179) (lf 3195179)))) (node (node (node (lf 9740061023700435124228) (lf 3391845) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 102816082649251) (lf 7113965592) (lf 102816082649251) (lf 102816082649251)) (node (lf 7449731143) (lf 1080963973643681844) (lf 7449731143) (lf 7449731143)) (node (lf 9076870067985174806694) (lf 16443179070) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 14027202705) (lf 954848892238331932) (lf 14027202705) (lf 14027202705)) (node (lf 837769598262853778) (lf 1080949679992438812) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 9003002018649834406036) (lf 837769594302578742) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1085498367919587536) (lf 7674512144379207122956) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 48930482233365) (lf 116557292929076) (lf 48930482233365) (lf 48930482233365)) (node (lf 5033730115) (lf 1026922976333217832) (lf 5033730115) (lf 5033730115)) (node (lf 12765570287405265141786) (lf 963882478497087564) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3178761) (lf 828759098526138390) (lf 3178761) (lf 3178761))) (node (node (lf 3422855203) (lf 116555346771979) (lf 3422855203) (lf 3422855203)) (node (lf 14564237449) (lf 981886979388424236) (lf 14564237449) (lf 14564237449)) (node (lf 6913040483) (lf 1103463281961631756) (lf 6913040483) (lf 6913040483)) (node (lf 3162431) (lf 8781695110963702595632) (lf 3162431) (lf 3162431)))))))
set_option maxRecDepth 524288 in
private def p39600 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe048bc50eba1d602fa8ccc2a7216d209e4638826a1db025415980dc8867025c219479780ca02fc3cb88c50efe01fc0039168903b02fc876815a80fb02fc3cb879b118a22d43bf881d00fa00241e651978d4619ea8cac0f7232510de04b8436a32701c415a80dc8107020c8c8d11303ed463e2ee849ea31b0c1c863518b896603728c4c61b045d461e01e80a0a2e303ac23b9170a30b11bc0328381079d460e03283cea30303ac23e864922e145fe05f8797118a20dc250517d80ca002403e47a18f4202fa8bdc06502ee056a8bcc6a9084d45de1828250a2eb178c82551738f0620ea8b8c26d0edf01943b7512982ee44a28b7c797017d45b634f822ca2d702fc3cb88c50efe01fa8b4c235048945468a880be915f23244578714a2cf1bf41705165906e127a8b1c0e922c30194041515f80ca0974020807aa2bb1e0c3f6515b82ee03a413082a1218d4566032807ca2af0194021807ca2ab0dac16a51538bc6128a863c06521ee21bc3ea82430026001c86350f780ca1e1c3d990f6a1d743ac12451518f3a20164508804a29f1bf416f50cf817e433c0fb514da1de1eea86ac019017e43543b547e590de1f928a5c06f03be149c0b4514783a2022c8a34813916a204a411c80910454526192832aa28f0d840c58807228b21bc3df47cd8f9a02fa8a1c0592283081c11547998f3202fa86bc337017e435c0c5504b817e128c8258796a27f00fc03280e9035601f43d28138a27b444c0f8513b80ba446289cc06501c2027403e91378f061e3a89ac10b02b109e619b8278a2670cbc18f5131899616bc2bc48a980e222a2897c4c909dd44b6046827884df09bc3ec88bea25704440e1512980ca03a40e481f102b2449e87787c4a0cb01b40289064a24b21044048794a2471f944378792a20f024407b9106957328ec53f8cc3025a2c5251dca3b025604c459c4a3b957204d451d5121856a09423ecc8ab0fb142ce05f90b300f9447e06280d121e94296264855b21491dee3bd884a91530ad44544861919221823f0d0ef0fc122ee45e88ba8f3f1e7c05f48459192211288ec68520751e963d288c70f01446e24480dc8eef03d43bb5119840a08aa579c34715e51f7646287dca22f0804328824aa22b22d43e851138f8a1e0e45a8782a22305dc0f8510f80ce02fc876815ea21b1f7c3f582d08f1b231c3c6510ba16a0b42884c623217b1c5485e887ca20f01640535105918e1f7a875d0eb0fa143ee03490faa1cb071c0d680bf013e1f363cb88c50f151dde048804f014d1dce41180bf0eee1e823b4c7cd0faa1da43b9877f10424392881c79b017d1dbe05f87970f361da43b7877f103a4396872807ea20302fc1e7879b21ff22d440e50fd8faa21bc41050fb8402091287cc3810a2a0f5287bc07b000a0562873d0e7017d1fae46387eaa1eb014404350f3812e120c06e50f1a1da02fa874d0e9017d43be45a87aea1db1ebc875c8b50f3543a63ce905f02b1439e3cf82d30fe31dcc3f850e580120f3a3d6c8c50f59438e033804101d205dc870c07b21bf02fc859d0b30efd1ef645087bc976f08945db50c3a1861f3286ec1cf02b1436e46287cc8f73231c3dc4819918a206286cc0bf21af1ee486ac8c70f31434e3e081f2a1a303bc0f880bf219f42cc3e041a581260692866c0c505b5432e07a8086a193043c0b347b18f6222843e950c782b201ec862c7ad218723143bf50c18f8642fe46387a4a17b232c456505b812e416a85dc7730fa9224e4648892a17303c40f842358faa02fc3b9879e845b08b40108234834f024c0d350b78402090a0d3c117034d42d605f87e9216723143cb48a9840a09423bcc779115142c60118037045542be24b8460a15b024c0d350ab895e1bfa854c6d10ebd1ff639783b70b4a13f23bec77d0ff9429e10782110e5541f62d4907ca14b13c4425874f0ef71dec46041e983d217a2851c0a508d5428645c87f791921fda84fc2cd0dd542761058038a137211c27847fb91961fea84cc4cb0af1425e60a9095869a2f62849c4c909e142462cd8758916322c438a4847917a211a847c05d045d4236421885f9196217a845c85f119622da844c579210f1c5443188bd11612136465884ca10b0cf419f82fb0505420e1bb908185b20b5c06e4619806600d430c507f842a0aec141507d814a06fa83dc73d0aa641e60aa8518a0ef0ae414150758992134c839c3a50032203c4628766a0e31d2c2f3906f917622f443b506d898e13ba835c209040e0d02834c5370a5e0482833c06d20cb03ec0434545871e15126c3c09709160e3c21b4d859b0a1a0c3478d869b0b36243428d84a0c712440ef85370bb51ffe46287fea0c3207c82fc8a10f61198632b86610e55417606780d50071082e104820b0e55416e2468436a0b3045427350578b42119a82ac06d010d21a64628868a0a7043c0a250518b4211aa827c49f209b2064825c8c5106d151604b848b085d14fe2a287210a7d17be2f78758a093025c1c48447090610ba823c7370aba1d3a822c71b208716a43ac504185760a1281fc20d050140f620e86b0a0771d343119039917221fe464887ea06f16843ac5035883a15f2819c1152063047c0de44ab895612f406e502f8e6a15543a7502d823e068a815c7370e9d40a626c84db0071409e10682b904b140962d79023899615da810c23f04dd) (ReplayFast.packedGroup 6 0x168c0e1525d80860f3c92dd1a122b1496602780a8a4af0adc37c84890db917362e6925589ba163a929c1db022e0682816c589205949463a0875ea3fb02748fe81f2a49f076c0b3524d86d6072c89e524b83aa0c1c0ac524981ce012422080a0a21b0a240fe910ca48f010403f5241856e4902922c035022604541f092438cce19b439552418df20b8291fc5a5247b1cbc3ac523b8122070291cc5a70eb148de1f0840ea46b16a4055439187260e44395523390460f3286bc08d0552435a918c5a108c148be8618244a45b135427e522b912e218c2bb5187809e461c88347e18fc209f2914c6d50eb9489e15b875ea2bf07ec8af9225a186090a87ed0fd048d488e1a98138a2cf03fc8b3522189220f8290fc1ad03e14876239887aa4371d042e38760a43300f42209217a2b2485689b809ea427077c0b35211803e4152869c7ad21a5483e15b82daa41b0adc37b82dea41715bc0c852098d721d62903c2f5068148162b384d50ff9480e2f2849ea4030df41e651ff8a0e05a28fec78d0f8547ee12291f9802e0f3a87ed0fd07a547de3d3878ea3eb444c0f951f38c561caa8f8c78322b147ae3d3878d23d547be220809ea3db1b7c34e51eb82720d4c04e51e9806e08c28f3c5e503e5116e32e83e0837303e40dc845b0151479631b8758a3c721ec3d0877f104601fc00483cca3c314540af51df90f6434a8eec4ed027545360ad914d0319476e3d48770a3b3179456a51d7870e0f828eac0290455474e283864307c147461058232a39f430c8cc51cd8f0601fa8e5c05320a9472632491c786fa0f3a8e2c48507c1117622e80aaa3571d043ae51a789761c1a8cfc49301b9466e2588706a21b0a7c886827aa30f02ac2d481bc871b03e422c80aa87170e341c5872a88bf016422f80aaa307074c43d518180f6431486e517b8e82171c3ae517980a241528b8c1490b4e06fa8b7d15b02d145a60bb90dca2b71d2418e4323806a05a218dc31b0e460c8a8aad0fd079d1e6e038879a8107019404147cd81121f32875c06922d1439603490eaa0eb038c87244d189a241d28a9c0f3234d44fe0479170a2730a848c0511788ee467a3b4c06b0ed1438e0e490e28fa301a43e84279811a09e287cc0ed093d43d6239915291970a8c8aa48c9811e45e2463c08f233516f624085bc918b01ac88b48bd88f243e245ac107227d22ce0449138916301cc8d548ad839245ea455c1c922b522962389182914702248c348a180ba08aa03fc06500fd01ee032807a81030194040418b8116062a121c0690485028604480a084f7023413d418d811606320c8c08b03210f4603583d0879f01ac1e7409d81120272212c08f08490f3603583cc87ab01ac1ea43d380d60f4a0c7c08b031d091e0348246849701a4125424580d20912124c0690491057e033815e82b7019c0ad415d80ce05720acc06702b1108e0478422813f022404f40a38112028a13ec08d04f9109e0478426913b01bc87a4897917a22c2428c8bd10a1220645e888090632324418476d916a1db242cc8b510b11e9e45a87a690f723148b74767918a1d9a412c8c51139203646288249017203440547e7901a1f9a3edc80d0fb521e643d887890cf21ec433485390f6214a425c87b109520d643d8834912322ac44b488b9156222a419c8ab1065220e45588828eeb232c3ba488f91962242404c80911492236404888e90e32024438485d90122172420c8091081205e404881690df21bc451486d90de2232179c8a105e5216e450886c9023228442d47c791421f1a3b5c8c70ed51fd646388108e2b22cc38a4775915a1c52179c7f505e500663ba80188ee31dc400c476d8eda00623b5c76b00311d9e3b38018a27b03a4032913ca3870cdc0e882a906c146660349198a1bb042c03390dca37f071c8df512180e2448283fc09520fd41de04a9076885f025c21740af812202ba055c091015518ee396863a84a301c41284431812e10c221ac09708690966038825884ab01c412a425380e2094a12bc07104ad0a0604a8280850702541414285812a0a1281fc095207d0a1e04a828689ff1cbc27f416780de059a0b6c06f02d905be037816e8153024405440ad812202b20b5c06f02d505a603781688c731cb431c46418e5a190231ec72d0c7918fe396863e8a0b1cbc28245018e5e140227ec72f09f9140e3978502a05b024c81641a38126068a0d0c0930341409e0389026a383060c0f9513da27a01ea864c06f219146fe04581070356062a041c5e5010546f635d8758814f024405347eb854603bc1b582ce8fbf1fac3ef513583a201a41839134a2a31ecc40383668b6716cc8a88366a377015c0a143e180e60f828a2d0ef100542de87b880790de201a3ead1450fa91f4615681d1066e42dc1b387d1116a200a416c80910591ede46287b6a37302240728297008e02728dbc09303ba46a28dac1b303e546ce111903aa36300dc1e35041812a41023cec4910cfd02fe3ce80bea197013c03690caa35f15a42fd506780a6419a8d6c04f20cd46ae07f848501b946a607f848701b945de07d80869afb14546be40878052008404347cd8f9a02823d7c4bb0bf51ea645087a88f37019405f80650f3622d43d7917702b1469e37284a0a34b0dac0f851a3811a443a8d0c8190efd467e032808f0ee646128cec8af1111449e89381f6a337)) (q (ReplayFast.packedGroup 6 0x1c4368867c91c30d1c47048e791fa239a4abc3471389247648e892b043e088c4ab53ef8b3a1d629f6c9cb068e264a9f5c34d11b14fa61a389c29f3f01c403782f506493e0e039806f00da3e0c76d81771f3d4f9e038806d1d9a3f241338fa8a7cb098412e8fb0a7c701cc03893e18c1e19ea9efc01b005208c29eec07100de0c6a9edd055004209428bec785103e45f41e65269839649a23b4c76904894f6614093d785ea0cf29eac1db0a5605a29e9c59d03854f460fd93cf855e09129e6c49f2797473441d53c98cca4cfa83bc20d20ed4f1e22893c5871210ba9e1c7430ebd4f0615280e522054efe2c490aca77b429c12853bb8ae606429dcc1d905620d9a9dbc1cf0216057a9dac58b0a894ece153824aa763046c299816ea75f06dc0a653ad83aa057a59ad21b16694eae2b485f30a7e12aa9d4c1bf24be4e9e08890aca74b123c94fc397086136ee2e385650be6135494f853c966b1cd439887370e662cd26a1c89110c9348e9399056966b348c6dd87110b961d7c36d8b351a860d1c6694b3585ea4bb41418033049a28de0b48324933326649d28a3702622cd29d2c12b026a2ad24ccca7b162204b465f48e7919e239c09a88d891fb266447b813111f92666096812b12fd24769d2891d043e26629d2c2250442242a9d1c06f02d200b406e53a180e2094c01780dca73f22e443f8620a73b1b4439f875ca7371ccc3a5539989aa4e5e3a4872aa38b10448e28414a143180431047f98b4617da388c7430ec11c36347870d1106188c38487110e9a4284181470d8ff222fc181870d0e994e563ab9393837e06f49c8c05701554e163079384a71f180443e888f0d594e3636086070d594e2e1d783bf00714e2602d80aea6db0dcc16086eaa45f08fc7ed496fa45e01fa49bd36d12de24da9c3c12d26b54e163508638a1531cfc85453838442189a9c0c12309e14dfe04b80930b3a164a9bec02f04a10bfe17f872aa6db0d249b653638b424d8a9bdc4af0bf54de635f8762a6ef0e849bac71526e7212c2775371812200b400e8093029207029b7c41d20494d8e35c9362a6db0d1c497536b8ad613f29b4c73720754d76048809326b925be1a9896ea6cf167c2b292c0a6cb1b34437879ea6c7025c04884b508cd4d863008622a6bf1a543a6535d8b4606fa9acc6910c4523fe20e857691f3156484948e9812e024c2cc935891a3234447c88dd026a23a247cc12d0256260a468c8d111f204c447f535b898e153c2785171812200b400e809322e206ea9acc4d70b294d5e3ab81bea6ab0074017822aa4df1954395477d88ee49ba184c73706121d3c3be88c2a26f025c04984dd0b29228e01e9159226e228a9a9c2c10dd94d4606680c105bd4d3e3b983cca69b0ae41068252a697455c9a4d0c502b14d1e15a933ea68b016c0555343842608543955341811a0a7c3cf533f840a094a99ec0ff09854cee32883d2a67310c421b859b25c94cde047847910f54cd61368fdaa6670ab40ec91029f6703ac0768fb2a66305ec0ae532f8bbe16ea996c2b305054cae1599329840e0a02993c4c90af14c963478627264740e43a6453f80de14fa990c4dd25714c7e3008624a63b10f421d8ef8a6374a4c35753198dd64c5e3bc88bea4b7496c1e653159e0205ec773453f80e614fa935c47124d60f4a886c6a922194c4e01e843d013d4c462b98422a61f01740a4530d8ce20962985c7bd0f22027a984c1cf0216062a983d1370139477602591dca60b412477e530389da157a3d2c4ed0f4a4562980c10502163ba23d2c7a502754bfe3b58780903b019c40e52fd80c24bee31a8230a5f3018401c52f78e8e1caa3efc29f059e1f7c896427b853e07f4144827aa5eb11fc32283cea5e71b9416a52f183b6045c0b750f1839243c40ae52ef856a0b7a171c0f701550b7617180c705b94bb617a833a96e72dcc9768b750d2233c2976c6950d1e2db25b9ccfb16e61a4c67752eb8bfe188a974c4c70a9613c2884c5ff22114b9e2cf84fca5cb13742c8414d822206820a3c14d003e051a971c39b08894b863928638a5bf135c27e52dd9102225296dc6b70e0d4b6607c80aaa5af20cc22252d58b32135c27f52d3908a21fc310870f09dd4b461d08444a59f135c28152cd8e5a1d62965c6a50c714b263a4831ea58f0eec962c4d50a014b0e1dd8504a583135427f52bf878218fa95ec59d25714aee43a85e6a573066c2c8509ba136218a95bc7f510714ad645c874ea567050428152b18c26184401c52af8aae13c409181c2a55b023c04686b0a5571c5c3ac52a98dae1b5406e84c10bed4a9e36b80dca54b1c843b052a38d1e1d2a950c5c30ec14a7e1f184fca53b16b43b0529b85764a661038282a523023c0449290a52f1ac494ac6bf0ebd2676047808d2505256e4ad835313394a4e45d8894a523126c221528f85820dda946c19b06794a2e898928990c64a1e45d874ea50b121c26080dca50718043595281899215f293fc069104243fc85d9103001e091293ec08f08f621ea93dc01f045549e62d4907d01ba02440df519da33a194a93bc05b015149d619b8366a4e710cc21b838920a149c63c6881aa4df0e04936c3cf24d7468403f48bd80ce145445e906102bd49a6151836b06c1499e3968230a4cb010c075826d00fd498e151836b0f3e201c1b0526181ca10fc02480a0a4bf) (q (ReplayFast.packedGroup 6 0x5f445a48b3807a22ca927c59f26d540fe107948ea05b0184a344f1188de517a787c1dd28893c3602294349b771d046dd4f0b822e4f52784c0fb25dd265634192ea92b30af498649538b3a4c82484c117249d117607c845c91eb07749df48d58cb25152433c1dd205906e602b81b8906b0ae481f429b92a60a6ca4c8867106a022404786b7053623541168f1091ab1adc48448358536254ca4c86b7053620d4433899508721d5c044808d11ea2564045808920ee3c3c06d848f09160a0c1428037042a10d40cd85911e123c34785872111a93c3e2198431006e0e5495c828691eb23d414d4959845a2424787494d8c0e1aca44cc6510ed1219e14d8953106a52ac43380f706ee528a433d4a72932265421c80ab00ae02b49a287570116023c35b835329422564a56899d129a2264433857d250213142818944a95b066c2c954ab853620d44ca8439295a032421984310046257ca5580aea95b265421c80ad0156008401184350862036c14194aba9421d5c0cd85910e520d02484c9090446087c4ac54a9891e1d8a4afc0c7019225261418037086120d64a9829b0b5a20d248fc49505760372484c91f044a242246ac6510cfe256a41ac35312ba26543ab808b011e02244af86b712b2267444a8899117620d443384450af60e6c1d0894d128a135c27e88d50ace2524817896292a70a6c4a994a786a62572a52c49b0bcd528e1a68353127552861a383531269527e391833aa6a71d8c1bb86bf26a523d61aa88f4920b0d5448248f586a623d2a4dc90d0ef71dec81752978ad617ea4a9c99506a6023c046949b12a6230444c949f252d254e2d6808b011e20d443392910af6254c2e1894ca93f1cc439f895b12c61a243a6549b811e02343b187610d7e1cc439f86b112b6258c44a868911761d329acc20504a126564ca86bb26b126564ca835312b126564ca93590d7252661a9895ea6b30d4c49f499586a625744ce8601112a22043f3890892f70bd418e490d82624d6a3f3c22326b10a6e3f389a5053624b4164890c8fcf1d5c045808f01121ae435b89a112f6266c4ce8899106a219c222839b07422604a4d89950fce263c2be9025098a262444dc56709f91f9e3ab89a10d6e266c4ce8899106a023c04486b912f611141d089810736225445d84d709fa15242b389ab284a262214dc089011a52644d286b7125a26844cd899d11361f9c14d82211219526e045808f07360e844c0856b09fa131426b857d131d52664d5890d2932526c35f89a10d82256ca4ec73f0ebd526e047808d0d622682a4cc89511761a54a4c935f0e6e25a2a4cc893114e1baca4bc6bf27855256343822125d5524e15a8256827b13b409e54918066007c118407d80fa000c008925aa91f0c3412a548d840a0952a45c87b00220f32a44d2930e9d521e0bb867ca90b1bbc98b8750a90703ac3b45481a18a456288cc053223151fe1be83d0a8fb0a243f5526d891e0aec36e4769a4da1da29d9c20127654b962e792e4a8f70d1c1a28a6ea8f301740a5531f87424c7aa3bc35506ae2f82a3ac59f09fd51ce07f85f8a8e31d1c3078674a60f00f498353bf823e4efaa37c5e5094551b60fd82ad0485496607a9258a8d7014482954698c6a519e103822ea8cb135c2c8414d83ba0532a31c72b0716518630b8038a8bf0dfc21d8422a60f0384983807aa8bb013430f83a6a8b7516ca2e8af104462beaa2ec21f04422c42a2dcae515d208945735459812e01bc18c8317214e1cac1cb8038a8af19e433a83190e8a05ba6b8d4571aaa15346b854578a9615446ae54558e3e1c6439290a728a70ad4129504b854603cc373904aa56f110402480e708e20df495b9201103643fc3fa883b074a156424f52b788820124073854f0aa60e9495b849ea8a3022c08581cf21a936862a785530aaa36823b9c08b00d614240e987732401513e87f83cca73f1ccc2ff939f0e9927cea2789f50aa227caa27c5570a9a281a9e7c651279d48d6061801b246a029aa26c5a9038550ee0d8943aa8971aec3969036a89317c4a23c56f0bb551162c581a2a8870724077881ca88308ac31f543fa25a1f949a0543d83ae14540ad543b852e0272a1cc1d50cf9475600d91d4a86b06c4a1a5437811a08043b5543581c6027aa19c7a70f7550c62d09208a85f10fc04f51f7808a038c8fb542da62e1ba2a15c307115550a614b80a0a84f22fc3a854258e6a1d3aa11c20121d543ee15390faa2bf09748af542182f207240fb541f81a6030c170541d83364f5aa0dc7431f3d27561a389d4a8331d2ca0bc775116d505640f90ff20be440c006815aa827183c31d4ecf8e4a1c7c2a149c5938a3b3a83ac08b20e9504641387ce8cfb0ab48c646798cfa1c7c33c540f83923b9a8fbc1b123ed23f639f88fca8170354015940aa81b0e0421151f7813e47dc09d540b8d7210c2a04d3eb11c949b600b800724d9501e2d49208a80b1adc31c540380864564a00c3a727ff1fd43c04f3d80de01b479e53fda4e2027a85ec2e7217949761be925c93c325cc11189e0a7f7457416850bd8bfe4bac39d90bca7f301cc03784d50a854fde3fa83a4a7eb26dc50c823f12354fce4ed834d130d3cf679a8f3d1d5a01bc03693f182e23ad279ec06f1e6a01b475d4f359e7a05dc0be8f349e7b3cf40b98f749daf092c3d8815e938b096c76b48fd80e6) (ReplayFast.packedGroup 6 0x56fa4aac9552b9323a40cd95c7867a57163919085a10a0cfcadec2bb0ebd56be39a87371a3525562d395bd09aa1d0427e85032b5e04fc0a095c50bae148cac8843306a625444aa94ef073200e2ae2d5bd2b871d043b055bdab7a16b4ac8955d06a6312c6128a5f187e1074265902f211615daae0c2f50e8655e419255bf8e521c8419e81dd0bb612543af4a3789b61ca439093d70676077483b8a36ab7b5644aae83531896309452f8c3f205e26843b188b904e61afc449903cab770bd4a6f87432b730cec83f872aab6f04ec86081f2ab6b1ca4390831eab670e2421855b186a631aaad7c72d05f6184c395489b89aa169c44d55ad86a63172ad5c5af25764092ad4c4d51135569e1a98c50ab4b0bd451b54ef8b4e1c94309861129de140aad1d3990c71568626284fcab3f1adc966559d81ae4212acdc2bd0cf55666115863ca9ab1aeca6a5597841608aaacac353069a304aac9c33b067a41dc0c98197146d564639686bb2085563e39f946290a3218c428907aab1b0e2421a558b90a2218aac4c18527ad52bea5789a0aa170d34a85558786a630f2ac2c22504462d52ac1c2b50e01560683d8a82aaff551c654557d8e8e185c395557b844a088c5ae5579a0ee0ceaabbc74f11720d4c4308c131822409460755758d7248faab9c2f5261951dea3b8b18aa370d54a8d55718d6e183c34f8638975b087c5d6556f84422daaab6c59909ae018402e8502872f1adc1cb556b86a630eaab4c4cb185d4c8e99190a0aacf0d3c5e8553f869a549ea938bdca6e7068c19e4dafa14222169b98884960b131c6d74af595ea2c12a20c22504462d3a582d44116092bd61a6835515e92bee1aa8afa8b0b16143b189a1091e1b5ca9f8436a14716a48515565869a304262fc35318bd558e6519561869e2f6aaafc13109e155761a98c58aab7313c1a98cdcaab30d4c634553d890654f2aa4c34d2a91555e1a78c5e95f30d4c57c5545aa8a327aaaac35318a5554e17388af256955461a98c4aaa9f0e84969554d86a63132aa5c221207555261a98c1caa8f0d3c5f05545869e2f5aaa1cc9d069e2f52aa0c693170954fe01b8282aa7b12d42194f559e863d543288f4c961300cc141495f97a20d5c58445858b0a1d5ca9a895ea817059c2a3495f8d72502c04b87631342123c36b895f01b954ee1399282aa7321b44105537869e325a588c357162154d60ce92a50b2154ce112911d8bfe1ccc88e553185ce1cec3ba552fa92a2dd2a96c55719c954ae1a98ca8aa530d4c60a5527869e3292a92c34f17b1548e25a85f695eb0d4c57a4b0595e20d3c58255218d7e1bfaa8fc75d2a3b1afc35640af80b202baa8dc353160154662a685571b610e5e01b8023072d545e07f82daaa2b12ec37f544186a25102a89c353186d54461a98af6aa1f0d34a86c35318192bee1a98afa9b97178c6e5550b86a63062a20c35717990e5e1cb838928815426352863aaa0f016405455059952327c6508c971946155c1d0868529864e6aa81c685273554061a68b0e9a9f0d346a754ff8c1e1a7c31d54c18b2e1d62a2ac4e5033e16422c2d4550ec21614a6054fd890610c2a7dc3a120d953e63a2867495cf1a4c57354f7871e122c218549f8816015420949a1a93e1d82482c90513414ace06292b2a9eb1694223848309fa136426b8436a9e71d0439554f18e8a19faa77c13f007153b6845857ca567068c0648035086d0f0e2d283c3256553ae44a888121414aee43092ba9a770d341a38d3aa9d332241a28c9c9adb0d346b654e782622b8a852c131214953961978e46a9c700d40118148a55f16a445c8845255d53863a2853ca9bf1d0c3b2484b90962212a6cc48f05765362a6ec73f0cfd536e10a82070c7553661408037086d522639994892719535e344939aa9ab0ee49c254d38e9613bc340839b0c7153460ed81170345533e3408750a99b1a3c37554cb91721d32a64c8bb0ea1531e45c8750a8530b9419e4b33966650a2a62c4e10e5542362649281211a13baa61d2d311715306391833ca36703cc8bf48738d2646ca42fc85f10e552fe09690a4a97b008c11854bb867a1c8c3b0506fa0de1d42a5cc6070ee952de44b88950d6518fe1dc863ea96b12c435283b9081d43c603390f0a9674b74311543791721d2a593cb27286d50a658a8351194923ee47d9428a9630aec38054af8ec61d8439f926ca95b0cac1ba54ab87da19fc35354a799260d2c58b54a18222052a557c551155d23ee1aa834d11f52c9e1a68355068e2c9a599c34d06aa2ccaa2fc2bb0ec550dea2f9436a91f155c2a58cd4a8bf0d441a28b02a8ab1d64a1dc7170ec14a4e94986b2a86f2c141a58c82a86b155c2ac8a82a85323dc1a88972a79b03b49e653a98b464ea28fec0e323f9435e0e890d6a30f03dc8c3408381da020a09ec04b02794f56076946ea783123c99c477388fa1dca9cfc685273d4efe077943aa2fb03b48be53bb81124f02917c68d245d4bce07992f2a66701a499951c181d24702997c473265d49ae076926a917b075c45e5275855249d2922c4932489445e0769116a7331c9c19e536b808e50a299dc069286d4c860e993baa61b1cbc9cc52eb88fe4cea8f7c0e723dd4ae607f914ea3371ae48cd521981ce486213cc2a904f143d607890f4919703bc46548c788ee231a2dec1d90b79231615588c4916b)))) (q (q (ReplayFast.packedGroup 6 0x4c9caff95d292f3260c655897f2b8e10740c28a5d198a126c4bc855d14e525e6acc95ff2bd5217e66189a3133e32cc26485572b8e061452e8cf7093625e466887410ec216b42f3885f0af10a6635883992a4e56fc26485572a6e1074611829910c62194423883309e244bcaf181230736126ca4484432ac602649c2875703850a6620e8c230aae4a04812818527324f5c14c95e32912558c39f95e107be19ec83b833e984b0d3c63742998d021a84af1829929121cdc63d4c238aae1adc3528c2310c621944308847112221d4897839b132e17f438f86ad0d7e1bfc3ae84970b5a179a611c6b709924a042bb81850b5a568c19e939d07360b94897956310861ccca5c4c1f8c1e54725fac6bf0eb927be17791db0271265e35b92ca8d630e6439689971962264c65e8ce7083a1324aa295f72b8e573c0c9886511222974674938d19ca183c350873f0ec21d7c35f84950db61ac42ed827307be0cec33d8729277923e609888f8804b56441cc86b70d4a2f9c4a7839b077e0ebc01294db2b9257ec19d89a1030a064c037807313de280439487230bb6150c20e854921192f9e35b86a52b4618e4320894f0126184cafd801b0455297635b86a52bf6253e36a84ad0dfd18363a2960082535644094860d2aa924fe15e82508c1b0e641a98c3b18ba183449ec55914d121de1ef84128c1b31a4616841d0992573c431884709e204c4534412987325644094955106a60d346188c231296253c60885572bee2fb439b874f1172230443c860d098e30f43a092510ec216b424a85d90bce126c8418c508c1b2114278813114b904de103932c8253564430d8c1f184a155c1a995f7025204dc4318865250e224438487310e6e2fd420e95ca826f1324af983530aae13245fa87372b9e4a1c3a7887711722114277843b0bce16b42d787610e823112094c35309922f9c49e8c29127e0b9c39b92870e9e218c45c95cf108a22bc21084ef09e2183409481372baf1d9c40783a698b7183c31e4c25899255741a98c25083a573c43188bb2bee2fbc1738737112e181c62b90a918b64d7c5aa551d87be53e2a7fc6b729fd307e1cc95d7183e57dca89841d06a62fa438788b9208e2962387c86111264094ae78c2f24a21c3ca8e56038d6e1902b00c3df0cf5307e1cc8353183d575e1cc95d6abff16b4ae155cf8aee573c2be55fda05631caafdc193210557ce20e95f320694a7694e85e6abef4f5c0c981972bed57e62649034abef4bb483b82f50e5a1d0cae0871127865694afb85d70a620aec97b86dcabef1d0c17a871127861b5483f85db0a621caa97bc72d0c1e4bdaafac5cf12a54c6e98d874cabcf5524abf55dbaa1e56faaecd56b198d575e1a98c32aba30bec19d55c9867a0cfc01282fb257556fe5e8834f19315676065959cab3332ec4bc8cb8804b024c01295d0a9b7536c95d54ef9a020ceaa6fc029042e09fc06e52bbabce5712947c0a501b9422e049833ca10b24ac1a7897298ff05a418d439987760e6251bcce10aa233224bcd1310b5e4aea1ccd5c90b4e56a41cc4955869e2f2214cc74b117222fc460952710621de443c95370936107437785eb08860db414c8bcc873356442d3959f12aa57c4adf95db29be169c28181412b3e28dc4aa95ed18fe53bc1cc86812bb21c9c17d9598873357b43a588bf0ef20e64657849b251e1bba1ccc8b7109a22fc3bc88b910c220c49b78979204a44c41cc841d030a1c7c4be908492f32f4c656849b083a422c3774399916e213445c88610b5e409489884cb0a2e105c20e8185079225e41cc95d0a6df334453f8c7d26de132c83d54ef8b4e140c0a0813f2b3e1cb48b895f50d021a24aeb94ef2ac618f439f820b00720f6433a83990db210caafac74b1172549c43095e12a86409420e9537aa6e2f3aaedccd7199632c46738ceb14f2132c20e902f11722184aed95f38aee573e0c295ceabe357946758cd50aa62a0aa6fccf919c233ec65b94df19a957be30386c10d5d57b639b873518e956fe39095bf0ec157ae2f3885f0af557865e9834f19354dbe66e85af19a1422e14c844298ff2a0463f936f2116411a9b7ccd3196a337c9b78cf6abb3050409f833d0676024ca7795e0abaf01b403980c301aa575aa77c6130c22183ca77905d07c201b4aec55e996c20d3c5a555e781a60a0aaf2d5df14f2155466555e397be0d3c65355e1a28218f2aefc55d0aa229d2aeed02b18fd576e66b8cb1206a339aae9ccb32ba632baaecc0c32baf130c20755d586760ddc15980f705bd574e8989035195925561dd8954aba30cf419f80951a01573e2d694baab9b024c04a833eab8b340401c95ab832e0cf2952d3d7032e4f5cae0819302d148ee06485da9a1b314c8988c489a030bec17e80389817024c91d4955ab92169cad48d0d2b22340451b89550b4e567c60592a52aef0cfc19e80952b894a960c985db06ee343e06d80c905bd3436adf8d00981713f42a4834d18153406ae1834d0b4e4a94ac884fd0a9228dc4aa959f295a302e6059548958f2b1c20e8aa49817340439b8c0a9a03341c6808d051a1e3434a6fc49b29bd302e1a9950b2aee304420e8c0aa9bf1074ad54a378b4e1cb417a874327ae0cec0c994df0506184c9a187112ae628daa6fc2f50676570406d82bb29be56fc2ed852709f9572e94a86ac92ab2554ad655bf89aa) (q (ReplayFast.packedGroup 6 0x420c39b8c5110e61d3c34788b9117e57744498779043a549c37486eb01e61f7a432c55717aa24ac5e4932721061cdc4318bdf11764a8a3f3c7410fce0d342ab87411832304422184c927ae4bb452b818504e64294a1f87331172305c3a890a90d1e306a3f3c55717aa2f7426487e717924f5c976818504e650fc45c95030ea22f6c34790a917bd1f9e3008737205622e445782e5067a0cec0c28273287d110e60c8c1117ca180426492b4851f1c3c312801908860d3c14744438e1e189400c95f50e821d840cb92510b5a175c1a995770326061404985570fce1324993844310c60e8445d884712fa13c40918377289a0adc052874f01ba1cdc4b347e78d7e263466e908319be1bb634788a6851f0d4cafa85572a5213243a08ca5051e4f5c976818504e650fc45c95030ea2328c34790a9194d0a3e4bb8ca512e657d42ab952909921d040128c6f0e6e0a3caf190a90dda1d7c3b08ca30daa1b5c2ec950301ba0294957428f8c021a3c3a595dd11720a3c4579429287d1bb66529505192e1b441ef86a306821c9ca7c462580321c3c3128be12a9231a4300896512c257d462987412aee1d840c281930b5a175c993908310c631ac44087e716b91896312834f2a5518963878019186e13243a095770ec249440498185032616b42eb857910c6219444088910ef21afc1a98cf9135218049cc95272106105c20e828f051633ec65b93610c4a1bb434185a90736125c67a84630db64a3a61bd5f517ef0d4c6704bf3aa9233824bfcbf721522fca4a2c80d0f15220e441942692834a24993470f803257d43a095d92bb655dc3b08093030a064c3af85d7032e25fc5f48c37128a250c4a08bd118621cdc300908318721a3c3a69323207622e4026821d0e1e262c20e84d0a96708943009368832f1d043b085d70ebe55dc0c98197012657d4976941b05ea57045c2907f210614c414194f300421d540a495d5038525fe35f835312fe1a3c66188a7a966229c43f889326c2544e147952692ff25fc8418cc4a12b0d3c84a54eba9d6549aa69d5d30ea150fe43088930af2549c5fac5ad17e9221e14f943e80330064aa892a50032221c4f7854d098e534ca89835317dd544e95a86012ab9534e44392a5003227bc2a695af19ce2f5ca47cb6b2ade1a4caee49ef98ba0d4c6754887803230cc1a98cbc80334a94abb819b2a26221c2ab801913de523c1a98c44a91f1804ac384c9256a0d4c5f552b58e6e554a4f7c5572aee066c0c287352516556c26387350c02554c1a98bec8033155c952957703360614af6801919a2332430084c9256a262e4308893115e15e417285ad06761d8c277c2730d7e1aba00cc5572516337463b8601098e155c4c5898f205622e44228893115e4ba427782e505de04241d0839f07460cec00c8273105a1abc359847b0845221ea8992a52aee066c0c281a9110e27bc686c353189127be26389a7934e1804aac49a786a63434afe8bf8910f335467089ab134e33e4640948f098e16bc89886010e7a534c221888710c60e7c1d18157108e225c4f792e8aa274a94abb819b030a5764afd95e12a2618041a98c3117d2132c89895fdab16218aafdccbb1972132c2d787350aa244c44438863029e22ecae095fcabef0d4c6635417a82e40aaaf9c6d50bb557ae38e928cabc30d4c61755dd8e96574e81c9360ab97156c2a68ac0a9a71cf40aa94d2a0431cf481054d38b5e221a810c155110d212e425931e910f534c2bc47db910e1f6c81055c998aa0d4c67155c786a6339aadfc0bf10b616daad3c35319d155be112956eab470bd4abc897aaaa330fc1a98cca99af554466b55958eea21f49b04c9fab2a327aaa2d5952a895666619834f1aa9562e173873d112d559e0c281bcaa9b553466c5563a92a2da2aa3d5a719bd50a60c29428a9671804375828b052a52cca93553b869a578aa87d50f194d54a61a98c9caa4f1804357551d8442290aa87c35318355436303873b0d82536e11f8652a9a7562c28c54b9891a176a8c5c4a723154e6694093539a861ab28cfc073233d4b5e01b84e68887110c99352cb804a40f681e929daa523282846d50b19490d0620e83a1225e42344248185112254ec1a05295aa1e559a8edd50b2a4d42be6ac834f186d4256a868c98a07b0d3c84a4851899616bc4289130a04b1c1c833840e87230e441f04d6b989a0d3c6b54cb3a5ae2192658c1bd037e32ae02b8148995318e4030822a98f71cd49454c7190c6219445d88910e9a1c243574b8581b60aec5c24c298d2a0b34a424c2383262f9e24a85da970b49442ed876294bb105c857498385960b245c24979891a10ca43ac4df0e55217e241843290671a5416494848d6342fc40d444390c6211c89743998862008c0a481bc85330efc31e4025804a0a4e0cd9576825312342184025ab220e640948025195e32ec66b8ce1131a26442ab95432bee571c63b8a5d2056337c45f88c109361de443c85e70b5a4d4a012c39902520a6466384c919f2564465b841d17c233acaa38ca92b9e00944328cfb1066224424d938d088633d4149873f252a40f214cd59102520e6435882992bee217c4bc84c90aae25f420e95cf10c6219443088bb108e20cc43a84f1225e048c1cd8be72bba126c221809903861d5c94e871f0e62534a4bec557099225f463895c70e6e06143a788b910c2) (ReplayFast.packedGroup 6 0x1af43ac49538b7e254a254c4a924360062427c1932b391466263873d02aa408428c8185109e06f4422938093eb209c41c49a78c02089417395949317064c19e4971896a12dc2e480dd014a348a441c6d70ebd12a600c95ab0b4612a4441837706760acc141802105c605240e149618b921d8a441c4a91106258461d8c69068230b24b0c9712a9225824b8c34f1af1258644184a9198e0d0465b4883a51a2fca25bc5a325521d72254c4a9096e1d0ca56954890a3517c19d44b7a51a0064ad5908b096e552425447e7899255a2254d28d003256ac84584a92afe12deabb876106ee064c19d875f0b9241dc159907f050600a401b820729be089c2738437014a12dc3a9905689531c5c39f940719f22f8467a84a919f515d665284a9194515c626484cb1b2912deadc875e89531a0c36088a6852756f419d428f8b46089c23180a50ff2172406e4227896e12a406e421595a215546d840259a8640d200cc21500320094ae4401980320bd4a568292803300644fa8025251a0a3c10a82fb2a9a089c3f38c4085f715442ae8ac285270854965428f804a0a3c10ac21505ea52b4aa2821505f60a4c2b8950a85270bec10a8bdd133e268c00c85a70e461c740128293069e3294abb876117ee269a17dc2fb042a15c617a94ac89a742041bc42fb92c2214410a82f52bea00648b882fb06a6262c300873710e60d345a742fb85fa0bec39187290aea180417a872305ca134c5e68bd51792294c815873703de22e44608893115e21e42b885e889a7134caa145758b4e15249fc84ff09fa05041d6803889a70bd4612860105ea0b940d483310e6e0d3c4b8897514de411c45c88c1112622bc43c84d317de17a444185e703da07942ba818b0d5a4a0c3de8475055602fa5f7c6010e4615c24b0c2150e460a4c4d34851982e579c4288353003225842d382150e461c7401295770ec21d640498bee982f579c4288215135226b400c85a70e461c7401295770ec22fde3ac8bef8326175c84192050d792d56373910a90a3180410a82f505ca0a4c4288bf91892314c39e85af099622bc427907b14d1214610a82e505ea1804149835310a1269eabb876118461d7a428cc8119aa1cf467085af099622bc4279580842b0854428955d00321cbc4d38bef042a214495286012b5e2d525f7c851042a56b25f6c7450e562fae30a946096ab21cc1a98b5493ef35c46b0494187365682428c9410a92214410a95ab2116006439785a7132657c43a084d5258213f40a0839b28c64e7c6724941842a339c4fb8851042a2f5c6658735291d2146675821590a225042ab855d0a9208541a98a372b56422c4698a590e5e169c26a92c109fa05041cd939f14c61d14a314a378aba154452d4941946e08544a0885100321cbc4d38353044e31125a9c34d06a62d3a51bc0190e5e269c51b45718b5a15c4a8f4a378032180410a894110a20d4c397856f067a4a9411381930676296c5f58273170a4ad48238283098a22e49a188930e7e1acc3578c43083a1b046109575188d134626884cb256a262e1a68be489a30d34607421590a2085400c872f134e577a10ac851128208544fb8cd10e6a1d3c668856f117222dc430884d226256249b7421593ee08544a0885117a6089e39a84d0842b006411382152549089e00c872f134e250442895ed044e31d4268ca370679089e42895ed003218044a0833d044e061419d957521524a2c1398cad199e10749499502844f21444a080190b4e1cbc300856f004a0cf40c2819325161d6419d8985131229d466986bd170a411c3478439050622e4311932303f2262c11384d08c4b18043124a37830a4a2a441ca6f18de411c45c88610af610749028c968c47220c3114941928227de00c89f58e5e269a4f7c2210d26534a4a0c851251a27bc95289412ab61804439835316a527be51b8cdd17aa4a9419d8c7704e640ac45c887f1126549c35f875f0e7e558c66d46ed98622fb461e84c725690856a0d930d09aa169c397874921164bb4ae086ed2b760854293814109fa0e2cae2485180321cbc42889a789aa27d2428d2a513de0cf40c28851030a34342b784cb134d21466408cd510a22a0a4fac7412b7249424f7d28d12ff2fdc629497d8e86568a4bbc1ef02aa3dd24a0c7350e6e3462432c56725811c3e03091d08ddb169cae092a509aa4b0429395ba8c4b1a4caa5419787be102a00cc025003257243128019004a55dc0c2819b0e1e065c2ab8865189a2fc439b928b128257fc62041978dda065c95248658aae21943a087610b5a250439b835318f125062ab89412a9921964328d2718f63472432c7372a9a4a2c3f3c35319991c3e0128019186a0d4c65f46ed8032009484b802500320d3c1a98ca08c4b0064012828f98ca0d4c678401980321d04afa828f0c4a1c3c3f395770ec249440498185032616b42eb81970dda31645eb8c4b17de1804264873710c91bb637695c690cb0b9c84446ed8d7e1bb4ad3908306a6264a3f3c28f2a891f7e892849e8e1f189400c828f0e8236744fa89f71866180438795770ec2064c2eb90831b3e1a3c65e8197044a4da4689470f851e5662312c9ef051f0064afa874106621c3c3128557051e1f9cabb8761032e49440498185032616b42eb88650fbe4c9c43188bb2a061d3c3a887370d1e25fa3efc6bf06d2313c4a58bed0c02))) (q (ReplayFast.packedGroup 6 0x396072936a914f16744534d338b324b7a695c59f1b7534860ba91f09a2b019c8744cfd8396498a232c0672829118e232875708c531f63289155279d2dee0e48c5096471f4c3c2807b000e0912545c17722fa417c4568015000a496a4dec053213926e63e5801886670ccc36d8d2b1a6e2a2c63e8b230b461fe42fd85ad0b8e15246908735099626f468a928710c615e40c289b8937b0ccc63e8b230b464a5a4dcc1bd02461dec27846db8b2e357a199d21b097634d436d833316f634da36dcd351a42125c54586bf1a6e155436d8d330d1250b4a6b46db8e7e1b6c4dc462790fe189a4dcc9bd137212ac325c5cb0ec10cce199875e8a2f43fc1e74333892e34d469b917b1a421cd454585550e9622fc3bc86e9116e213445c88610e461cfc69987630b5a170c69584cb0a2e15e432581850eea0cf41998cfc9b5f1cfc36d875e9b3b495c3b14b7b8d2a2dea6cbc75f05760a4c19f811d034531f61aa8c7c9b171b54953442b8856163a6b8c75f1ad30adc1bb4d5f8b8617da234c091012e11a26aec093012e16526a1c1631d9d349e0b18320984b30646124d238e421c8c0904d1d81ea02aa1dac611076a18e22e6c59d0b99344e3dc8780929719bc39545cd929616542e681dd01b934363a3867a9a0f0be48564ceb8c2632a2639c34d18e521d63a48874862b0c543954ce7868a2f2a672cf351d764fc47564cbf8e8a5312654c6b72a11314e04b8c52994f030406682da914f0664453428585660a12652c4dd272d325e06d8c9692ab0d344aa4c9d83b605a264cc0d72199325e06482da98ff01248f74c7b840e0a1a63bc727041232a262cc03324f5314e1c4803898030d4c6004c4f989e3cfc75781771e6d3146082815a95272a4c2ab8a8e989f313475b817d1eed31360b881731d79312e1ca842e987b45bc18d4b058b3a2c1261bc4e102412c162728199160a04a42ca4b058b3a252c2c88431033241722b8c571160a365a61ac1950b2130c63a38c190e5515d62ba8ec527ca3ea2617c11b0e55149628e8525041530963a494c498330bdc60c438d80b60e32611c30f0e55308629685210e5530061a38c00983704148944ab189ba252a2bac5751561306617c8038982f0af41294bf79fde407c19b8f968aeb099c12d8ecc89a315d42684bef9dc23fe41308fda97d31d2427082f90e552d6e2d39029007204fc27f4b4f8e520c72558cfc927ca3b5203ec06b00f92a8e02f81489533044c08a872a94b70be418e498b908e3f241328ed492e30cbc18e494b8b3a163a4a1c91b0d1a2862494c9e912261a344f148a789ca1642429c32f18fd214615b82e0908f098c1368ecc8f97168c3ac44d189a235722bac5750a9a15d42ad8a988a9f153c2a6855b157d1dc600d802b00da01cc1e3840c8ddb0acc16f45759aa2155454b454f956215546c544298852415a268cd690a9e2a8a214d2730852416a221c4430211112e3498b5a888715241cc801887870f0c2a6855b14b50f0e617855514b1089e2258758821300642d181090e5e1d6411386bd0ad600642d187ae844f00642b580190b461cbc3ac85fb08ae13f439482268747150c909853c873f104ca4f9054873312bc13fc5a30bf508a614b9306844f00642d1908b13160cec113827f05761d7c39084fd07860ec495d42278452168c11385fa851f12ec209422980520a0a084c0190212486c95294ac8213476caed860102120bd438e82e5051e08a4a038399073e0d34300839f2a6e0e841a78bd51792132439b9374873f0e7c1a98442873f32746378c9709921cdc9bb43998e3a501c1cc4229abb6042417a82e5051e08a41cf834d0c020d3c5ea8bc909921cdca0b439f82121ca41a0cbef00310bce0aa8f868453576c08482f505ca1ca4147801917de15d4a9484c906a618046538c6f0d1e1cdca0c41ff87be15a4208410982120a3c1cf91db05e6262c946908b003218041d186ed09920d041a78229256a134449881fe845308a400c46ed8c0200641a78bd5129607fc37643a385e64a341d1857588862f321d1c2f313164a3484583a3068200641a98229aa6e421411443a3993a341caa094b2873f42bc9468109051e262c84580190c024254618894317a207fc42342f380321d0c90d95928453501c35c8717110625c20ffc5c70e8212da084c73d251a0a3c2ba92952a7e56ac8458019069a06a41a786010d1e262c1988929125a2f542648daf07460e7c4288bd30e6a1d2caee88b9108a22bc27881ff02121d9c3b887a30f960bcc09c8229060a0554166816f06520b747bf48478fce4ad49528be88aeb0a3c9468847211a1a3c84580190aea2f342218851254915d645383530d7e52742ba48478d1e32646ac8c0d044a534a39ed53b2a1d1c563a386768b8313242638d5e89530e6c9cf428f8032168c254871d0e460a3c3ac95e706ee1bcc3af428f89521c7400c85a3169e00642d1828f0a3315a49bd428f85ea1c8c17287290032579c2e0956b00324d742d18bef2aee1d842e583770ebe16b435f82b7051e36fc6e38d370a322b82147c1850c0255542b893990af2105c4318847225e13c41cd813111e60a3a2e0ccc719f233546408601098e1cf438a8853095e1fe454185ad20f10e6617e87290032168c0cd92bd0b2a17041cc4bf3803a05246054bef8b864af2428c5a30b8e262c42893aa969f) (q (ReplayFast.packedGroup 6 0x15ac1e351b18bc607d28bec06501d60a7c05f517b8a424ef27d1cf8704ce3e8a838c7350b5e41c28b7c105039256da8b5c5970b46068a68ec04f1a39455626588fea2631bdc93651298d761902893c111022a164288fc5a70a0543a625a9230a19b0ab41244b4f8e422d3a44cc47f113142d62868b7aa167010c1bf843f2802427e070807ea12f072c07887a0a12b1b7424a87609bbb0aec1404dd59baa3efc7fc825b1fb537566ea826904be3f226eacfb104c63ea263ec5a50a092f0623f81fb06fa31f25dacbb51baa2eec5e386831781374e5dd8b75044a2d725dfc21f044233c25dcc8fd0ddd2ed66e98bbf17721a245da4c799bba31e410f8bf09bbb088c1108bc8977f1a143478bbe9ba71a3434986951ba5376e02995969bab37746ed868b1ba9377634386911bb942469be80dc9f0f01047c3508984da4582842c04122b141ee62c8142a0f3095c1298313214d415e01e809ca08f042c0ad503f8b3e48f2815c10b031940869a18280a01f12342c593c4a01b12349e25001839205dc4a14fdf841a197c1294fa3a2ba0b3a7c6c2a3219d3e2632c872a9f0f099c03d4f838a1a157a7c0c38108ee0f3a7bdc03d22b13dde08d816e9eeb120cad94f3f813629a279bc1df02d9233e79e88ce9e2f0a9485a8db09dbf072489381589d7f0a7c16a4ebd902e1e5275ac0530455372607891e69a27083415c8250993b043c88f81669867045c64e4c2b80a20522613cdc91b46155c6ea4b5189160e3c1f04a298c8e4f443eb888d0d2d288e93f83cf143f004400b90ea943b0e240944a19890211d42f34a15821e05aa506c2bd04ad2826422890c940f03ac9fd807e846701848d8823293e730b45a8868d0d2a309c8548c2a93d711bc25049df891a10ba4eec9dd14be155c52c493d987624f462e49dd8aba156c61949db88761ba24e5c671082126fe0308c52935f173c55849a98ae63e424c9c6510c8e403a4c6c2a12905261e032916a8b0b1614a6c89870e361d542c849878de60aec24794d9050200dc848843092ef429c12a4967807e041c0d580e9031a344c8ac494788765172499d03f07c20e4401b831304a924c60eb850b18a1249e23e920091f711c4286920091e7025415c80dc91e311dc1c083cc91cb10fc90b48df8bc207348e048d3822e3c3a3fdc0a9004610c23d2c03f0f4919360eb91e08a230df41b1c4ed07490c262cc946483cb07944c38353128d07962fe864d06c60c240f2807112a23f5c183900086c71544288430983ca1934182806f06563e1a0f2c1e511b20d4c46941e58ada19340f28305295907b6075807e83cb05542a483050bfa01c4037806d06523cf446f8f751d6a3df409184f905ce07bc0f281ed1f0227a4021902f06120d1c45c82ad0fee0d8c181880304ba4732326c64d1262259a326d41b0c9a1fec4b5464d868e19323fdc34912551936a0d83531265154ea0d93e88a7f1e148ac4361855a0d82185c5fd0616249c2ae89b711ca17f418589270aba4faa288c55311e50c2e4db830b13d20d344d444cd8e464a32185c9b7004e006c18585ad099a239428889db0e9214fc2b3832902923cf2288c9b7099a0c2c2d685fd0e4216bc4ee897311f60d1c95e89c2899b0d3418585ad0bfa26dc3908741130e16bc4c688fb257a0d144b5430b936e0c2c3a093f286171d0c32685fd136e502439f87310e9e22dc42687fb11721fdc194872300de01b4013801b1f063cf4091814311be14441a3875b06164a344d7430b85ce055483d83031f1a0c2c75a84cd04ba11fc0fd8c7c91bf01bc4b9897712cd193628389b701a2035403785db0e7e1d0c194851112ce264c7c4451180e601c4037806d1f1240347ec8edf1f4614440bb88f10c9a237a498c353126126de3a194ac8c9b193495a499382aa23624a1c0e903e2444c8ac49278e8201c40378a091286249c7be8743137e055447949279286249c4798741141217f4037806d003600a42a989931d6a3e1c3a1826504ba26fc7c58f7b047e0ff41188633270a28a24c9ca0902aa4f744df4951860a0caa4a1c7430655246e1dd89968a8f1d04039806f09ba151a480c56727f1151e2e7854691fb4c5c3a6487382e605c475f47fda5fe01fa2fec91b144617f43fe86a510e628523fec7fd14321ccc4a194cb0bfa21fc3fe894314320354061807300e201b4015801b12a2525450a872d0d6e52d44f580ab13e64fd478b809b12021d642ce8a0d085e3f7c20e8a1c90e71ff450c85ff0e663af23fec5fd0cf71a8c47e465380e601c403787471a1a1c9c19245fd8ca6264c511867b0bfa1a8450a8a1d0c0221cc39b89b7068e506c4e5467b8e7e194a2feca1f14461a544c9865300e601c433d93e30bfa285450e82230ffa188a329ca23143e286434586530d7e1ccc9af88bf0ef2281c84f89de940f281c3298a190e66287c9af88bf0d161afc3bc936c940f0cac4f9d41b27d9194e5118a1f0d2a27cc50c873326be22fc4458f3727864fd450c86530c0e28724f9c07100e619e43508a1529ba4f0c2fe89b70e6e3af23fec72501aa030c039806f00da152476789f3140e1ff439a84c326460e6c2064f378d82287279ac04321653af643989929d770eec9c24eb788661ae4a9e92729d5f19c460b4dc7808a4efa6ddc47122f936c615292f29abf074493a4b7b82e22dea69ac6bb257d) (ReplayFast.packedGroup 6 0x5c00880f308e201ac222882f111e1acc14590e7068a221a6d8c2a50dca03cc238806b1dd63bdc0e58db125ea0dec0088381209645fc77e85e308724eaa6d8d3bf27ba36c477582631dde3bdc0e580f3054a11c403590ff2206023483b8ef0a7bb3bac9e5c36b1ded4efe32282a50dca11c43f488250d994eae0948f02a73311fc328808d055e01a41e7882121fe42ec4628305272e4e04881539781d23baa9c0c90926fb3ba40e88ef6a6df4dbc782937784be419c776536f87ea3bec2008ef9011a0abc034865108fe0df47758ef7080e0f3c8d08efea4df196c9374c838d724e5251aca33146a155c51f452997f60d241a78c828a3f14a428f872aa6db14bc29a90a69e6305ec0c081831e614b267288e4b08823802888c0e9222127766f4836b1bd924f64ee893c95ef30649644a5994b24db457b813115e14db6095812d17a1296652c8a2f026a294a61ac59d18694dae265928e97f70d341a9834717f52a36a3d8a8d069a29b27b5d31d1ed54da69b48f6d087e3bfa9b4c44108763bf29a9c0ed279627aa993c17702b94c967e59316a1bb03c403381790bca128c41d8837107a43bc43d87c721ba0d7ca10531b86fa4bd298bc4931d5e19c401b83e0a61b0724286815ca60f11c4a3752ff8b9248a25b6c34d16d94bce03083c69147038445152df865e3a0a969c0570295335602d872d0e5e3352965c43b13d61aa4961c839104e1092960c305118933561c48cd4a57f393c4f5c43b13d52e065b7834717014af615782650f2d4aee1978e109b7b03b4251917322b12e7e6de8693173d4ad61938deaa55f449425052a9865e37aa953c0ed210a455c725509b903a1194762c01507992cde59b8fbf1fb609747704b37966e099412f8ec4966f3ea41358ecc947328e459b813116252fbe4c58bee9f4f31dc1164ec384be09947644ec18992426c2bb49c5823a06822c0c9c51d823e9c2c089c51d823e9c7614ecb96c251045c34ec1938a09a4135825f1d9516061318ec0889f113c2c0900ca54b017c0878148a50f1adc943528b8c1e1b4439f928b0ce917ae24d85eaa547131c2a684f0a51b12c494652978ad61eba94ac3bb25c2493a949c3bb2b512fce2cf856b258523a62ce802d11d22fca947c41d26a615da946c09701220ee4231528baae21adc1f186fea5130a441468f46a50f1b44a8a52838e461c9c33a469d807a1a7484f888d0f113e9e132826d04d63e9a93dceed0c3e3be28f3c1ad03e546864119096a073573449b4da98d7618e26ccc7570dfd338e396822c98ab419c1bc4bad95ae126c5564995a07226525b5c2051d5d2cf638e908b126d2c2e07680eb1cf12b668c98676848f07ec12e8246950f0d44585491596d6338c1108bd691d756145d68c5491a3206442a453d8a7a15243aa88d102fe0604475855b0aba38c471f8de3065e0ddc8338e2d122a101c2fd49fd84422f4248ac72d0e5e36645c88223197923ae0c0817f024624543aa88eb038524566d48ad891d7432c6f148d191a22b2c541872f24360d4c49e48d18e5e2344539943514ea486c53c48d18e5e23441a98a5891a315242ab91a1158223444fe8ac891a32cf48d08915044613b44689325068e1cdc5488a8711d61c428d0c5572436478259ec72d0e5e2b0c55a855724362b42475c7170e3a0a4c7d585570a921d5456088eb167937368d088f09b53156c098812d1631369e3bf807a9b4746840404d9b9032203a66ac451078d116622c927698a3039c478843d27f9309e0ea8c50981703b48ab4b958bae48a259ec4ab0bf52b7e6cd855d156d2b76541822515b92b663978cc7157a04ac59e4a4d8aae156c5694a03967a04c458c48d182461d5439788d09403155c2ad8ad493fb1d543d7453d8a7a28044fe891494031cbc93d8d9493fb1cb44fe8cd502622b2a4fec693122f156c56149158e5e29145c7855b174514f634085490e5a245448b89fd0ab6292c3478685149e14f452649fd922e152448a8b75026229424fcc4bf0e0d245e2a489150d021cb448b86870d261a444fe853d29ce2dca29ec7170e320f7c33a871b0a7a12542a181df0ea61b4c94389f893fb2b7c0988cf4922f152448a872d122e33c40988adc922f152448a85570d1a1a542ad89170a9224542ad868d0e5a0f7c56c49178e361c5c2a4853d0a86077c340872d0e32245c4fe848713f2479c396872f184e12ec5da49fd897e12f46e649f980de048c3aa872f01ba234660588d0922f1d5439685fb15a12456340872d0e321c5c39787530e36245448b89fd1b4e27e434686951b464a0c9448da4922f1a0438c87170e5e1d4c38d86870d261a446d48a0114064a2c6d549158d021cb438c87170e5e1d4c38d89151726245c5cc868f0d0a2e5c5ca928b87be4a262a186750a7a077c24a86d301ba4a1e25f870701f6104a941c72d0e5e0f7c6d1527b8e5a1cbc6c78693171d14460258510a4eb1d5438d80cf24e735742ed4f1781e63c5a931c74706491cee39d94daa4b73f6c7c58307200548e630386c10d124c6a918c33910ce56e24edc6c113b64e3290bc1111e1d47c639792388b0f0e542c38436a3df4b4ca1b51e7ab3619d28f0ca7906a6297a8e8c5a5078213f2612cc2500713f2e3a085d90ec13eae0ee833c9d8f137462549c59f5627147634fab9f56098412e8fb49f573eac1338fcaa39b))))) (q (q (q (ReplayFast.packedGroup 6 0x3a7c0748ef72b2a3becac491611e061dfc0ee87ad22d23ba29bcce9f1dee071406b8ef305463e8c18290b69f473a7c77b836b054603a49ac8eed1f460a24778820d05053e1e7c38eec83c33a7c07481e11dd207749bc559b9a26023477850b781d20dac13690b706c9565606b8671267d562607481c5018a035c28a847d00fa2a2c15882a31dfe3c1c77986f905bd0786ac981c51d3e022c0f08efb0c8a11fc3b7959504d6081477641e1829e06140f0808b2b26036474f8dff2b1200dc102936d1dda0f84135867321c6429c23d85871df95626085959301ae3a7caca84751dfe566cac4559d8dc60b52acdc1c501ae3a7c9ac8305269656661f18ef8ab2b042c04581c501ae1e6aac9c2b11ded5626776804104d64604ac3c30504a156160768986ab03415474f557f89260f82ab7d0392ac63bdaab4c20d1a26111486e556385460ac47798f0701fe12248c95461891a3c0a86ec0fb056a094c82a8ee71dd6463478280230076014c02a927b18b63bdcab18ef91e0a3bfc77580fb056a43741f98efb08e20df4a30881b103e1fd442d83a708724da409484351e0615bc2f185150b6d437677f8eeb1e0a40e40388f01081617940bc867107ba2b444778f0701ba17e423a86e103ba4374774556380aa3be43218eeb060a1014780817907de3bec286930d20c251fa46ac8d508e20ad407695692ac655ae01d804100863bb477c820525f555a60358dff0efe1e0c40c83cf0c864d3412982571de200cc10783190e563bdca5981c503b207447818ee90b125744856556381da11c4035940118663ba4045955b0c86197c1e78f0721fe3bdc15881d122055576128803302d5556e15a934704ae523c776555988de0dfc212555387ea3c12aa8c00d02b1552e37389eaaa930c1c8cc87d710461434a3f554587de3bfa514ceed24f628a2aa0c3f31e0154fe32182b91de20ad477982bd1e0e019c14e9341296621bc87f86cd0dc63c1433283d31df54d9615c8ef1011a0ad477982bd1e0e019c14e80f308ea1b949b2553d83aa019c1838ed72206443c88a801304953b5e006800f1dad54ee14e82b51dde3bdc10083072a73092c3d893b6a3671b948d9552985523bda617c119185d547e1f28f00a09703ec74f804101fe3bfc06f80c51bfe02f4237847108e611d477e8efb1e063c1c29b8b51209619c4182948f1dde090c861d0c300fd542e07d8e9f1dd603fc77f80df018e542c77795292a3e094aa95d0c5264d54a677580fb1d3e05dc0e4806501be42143c194b31ded547e6ff846f08e211cc77e8efb1e064db45a8550b82ee072412e867d1ded54260bb950582ce3b9aa81c5070a2a50b2a73c5371e0545d623991749493037c77f80fd07d60fb47758e9f1e023c140c190888f5f3bac07e8eff01f63bcc1fa83f31e0a3c0437381790bca293c52487070eae1ebaa6fc3f5282a3beaa6ec06d01f60372a6dd25f11a5536619894d383520682a65c1cb054621eaa62cee906620682a59c08d0552440aa47c25d25f33bd41888eee87170e2c97c548380e237fc7c3807b1dda00ec102804300720e2c77c546f83aa519677a946386223b9aa30c3cf25ea190c3248f071dde021c60b543f81e601ac237808f1076440c4f58fdf0dce3c12a0ac0f100d611bc04794151de63f7ca1f918d2205517e8a58f00a82b50547818401263a3be407d80f108de102482a8f01003e480c41d90ff11e223ec2838ee728bb077c0b4541588024c74078846f0bc6127c41d90ff282a23c2a1fd0ff11e2141ca1f81c9038e3b9c6198ee8a87f3f7c035808f08de03c443d8837081203c42378f01287e480a7efc29d053e0a841528ef11dde3f7c783543f88024c72a1bcef304ce03cc15286e5269a0b441448ef085170a2c251543580825002a16c16f1dcd50a623a8f06a84f08147769423010d50867788eed1de60a24a10542384220834778821901f63bcc14483f507d23c1431e927b284309a45ab5419860e3bdaa0bc37d1df15056284940988123c02a00c0ed00fd4ff61518ef6a7eb4fd41e753fb81e61b9c25153f988123c124a4c2bb091e25222d8c6b31dde08140798825106e227c87f886f08fe01ac251828b0c864d3477893411dee07547738255088b0c4477a428b88fe22948c283d305163bf42d884451e054fd6a9c8696a7e712342c353f187020dfc77d83e91df14fb60469422a7d7101c78286e3055e11fc32893e927c6227c36653e984c609847828e9f0d664f962038efe8d67194423f80f30dca36c47828f751d3e10247808eeb260e20ec87f83cf07a60dec1c0828b0a123bf4781848d0d6610c29f1c65108fe43fc88a83cf002e4f3a7bac0f3055e098444c4447888e3dd29eec58b08654efe2c58d86a7630fbc77d52bd8c8e25bc95e53ab9dd646360e58ef68ccf3bfc32182a112de37fc3cb847108ea11cc77d8f071e063bac77b942b1dce077c333496f8006003c4b750cd811e11bc3cb466787b20f7c81c82630cce190c039904b060a433486d877f00fe00ec0b4811b1861454e21c94f6a1cf075477385371865412e0b793b10232490a417cee7262a4632359c1c9038e3b9c774944d11a511162388445113e209487f8837079e454c1bd84390251111615286e508e21b32145c011054a1b94079847100d61e848bf880905161b2a1c2d34d1de10a2e1c0837d070a) (q (ReplayFast.packedGroup 6 0x21c06b8dff029e505ca7c8f071dea0c4412b955d0cde45ea0a7c1e1010e3bac074806503be3c0c77b814f038a031406b807b0f0e1e0c3f8825f04a2344c1028ef11dda51f4a598ef3090211cc16f8f070df23bfa12fc445010d078604380d701a2032c6ff804100863bb477c820504a609443a3831702c20e2a043c14f1dce097c78380871d3e0784a0b90e31dd5021e7738eeb010e570449940878ee6097c783814f018a3c14a138efb0c8a021c9fa9378a84f3c143b9825f1e0e509c86e8ef30dc63c1c1528eeb060a053c0e28ef706d6232c3f487ff06c94de64998773060a3bac12f8f071dce021c86e8ef301de4de2499c773060a24cc77351818cca094a0f0c25f1e0e3b9c0a781c51d3e505c77580e903c23c048c0933120be1e148b0425f9dce053c06280d72b12094c128825f1d5e190c32f8efb27ea569ead38e9ea7eb3c14773905521ba3bac02980551de605e477c927b1e0210141be8eff0dce11c49fa5589818a008482a8eeb1d3e3b9c0bb9588ab6711cc4c353db9de23bb4779828916994c1623e95a083c33a7c0a780e902ee4c14783825f040a08347768ef1008201ec3c387f11dee0784a3e95b2a60b3a7c0bb95af27b601049828eeca7b705dc0a790e301d207149ed807b001a4d229edd41700ca053c0e280e92b2643828c0ce9f0a0e053c06b8f0129f2142c2868f031df60774add93171dd23bac7828f0701d24f24871918100823bb23b9c0d704a2021e0628086829f031406b95b70ee64f6c0a79464ab6f053c77380c501ae56dc74f90550042111412855b7829e3b9c06b94171e0e3bd4adb831126b1053eade814f1d3e569c3b955bd818a035c1288021040a56f482a8e9f282e56dc78355bd81ae094401080c520aa1dcaadcc1dd0ec1053eadc8eeb018a053c32f86651e0e3becade95c182f25022adec3051dd64f940789379a6f23bda0a7c24d029e3c1486e8ef304d2472c77655b9818a035c0438252948b11fc78349339dd6102420083f5080e3c0477c8efb1dfe4c3483088fa8ee7035c74f8773267e095c776948f12663b9a3b9c7731e0a3a7c03281c5018a035c321865f0cca198c7838efb08fe24cc77381db1dee3ba477582b1011603a492e87990f3e3be4882886f0d9a1b7c52282511a2607e4778827905920b7c7794a4581a2032c6ff824d291e0c5c0b0838b1dd924ce4998eea8ee73a7c06b826b1dda3bd49ac83112b71097e06b82530cbe3c147578efb04a20c1432181c5018a1dcc52295bb1e0611f42228ee70a2a097aaddc1df2b733b9c0f08eea948b3c1482a83ff00a6316c93d8a4a8ee73abc77d80d704a6197c7828f0104a20c1432180c50ee63c0c0ef8ee71dd60784286930d20aa1ed402a882328fe3be23b9ceaf1df6035c128847d0a121dcc52281651dcd562677b8eeb041a3bc41548e9f040a56dc0468eed008201940e280e900f643843c387f128fa3bccadc95891e063c140ef81e11dcd56e623e93251df556de776826b04ce56ce78295891de51dce28581c501ae094c1288eaf0c860c1477d825f82ba1ed441195a083cf3c0406280d729f23a7c775905502f200847738ef503ce3bbc188825083cf3c04a7c8e9f1dd605e477381db1dd2022c0dd80c520aa014c7768055038a0ab40fd87731e0a49ec12f95b321d6079c5748c5b15d556cea7c8e9f018a3c0482a8eeb02f23b9c0ed8ee9055a1dcc78280230b5a036432186491df60f8429d8760ab57142449385bb10b6207a3b9c1831d3e100477c83f5080e3bec77f80f10ee5505ea0b94f99e02060c77554179dd653e478280d71bfe05dc7738ef5282e3bbc18882572aba09443318521214d505ead594f91e0a05dc77383f11df603a40e280651dee0ac40ed8ee90116440c87f95b307fa505c1e755b38ca20fc477d54f99dd6060c77a94f91e0156ae24095af1e06077c98a54f9ab5e1a0435f80d72b563bbcad38ee70622094412b955d042214aca7c55af88fe11d477d95ad87d63bfaad5c265055e071477580e92579569e0bb8eeaab470fac77d55a18a2a0f4aacacd5f1de1438e1828d131de20aac04680d704a20814776802104ae031482a8e9f03c2438c782847f0cca3bea499c1e11e0a3a7c0748ef7038a035c0328933060a4d6468982571dda3bc4332865f1df63c1c23f90f1a9661e0c842493383c23c1474f80e91dee036406b8dff260a3bb41338ef31dea562478382b126f23bec3328253269a24cc778850726da0234781848121e1562606c80d70dee197c36e5379838a0ac423f93790a2a3c0c0ee8ee92602022c68a537988ca43c4046934b80223bc41ea864326994c160f08f051d3e03a406b820527924cfc77d86430cbe3c1c23f925d25fa3be20f0ce9f01d23bdc0e280d701a2032c6ff81e11e0e4de4ad0826b1dda3bd41029359268e5654189830d060a190c3348efb0e56562478181dd1dd24c048b4934b0f6a417c77c88230f0a0e2c8ac84e5001222941e78eff08ee4c12ad0d37903c23c1c74f80e91dee071406c80d700ca37fcad0830511523bb40208a0d04a2344c03d86430cde19c47788783214e3beca59877d08fa3bf42c38f02ab4307847838e9f01d20714ad08eed0082460403d8ee90efe1e040ee87ad0fea3c0c99381590a0e145428580151df63c0433883e516a20fac77c8efd128e3bfaad0c1e11e0e) (ReplayFast.packedGroup 6 0x4bbe99c92ef1ddd4ce632186511e0e1254885c2b70db924ce156806f1dce0754183941f1dd60da40bb8365100620148779551017d1dce9a68eee8d330234144910a88cb11941e6425f810e0a7415294dd1de502de85d93b2810f097c77f89470d323bec0438eef016e11cc78181df03ba3b9c77b8ee91dd60c1c4998e9f0ee605dc8b4826520be3c143c293389dbf455c77c49338d323becaa080871dde097c77f80b708e63c0c77b81df1dce0c1c77581dd26021a6477d846f1dfa251c2f2817924963b7c3da941710821b7c0f3d153094902de77b825f1dfe251c49993b11d3e02dc77586991df6021c7778069038a0ab405f87c727f23b9c0ef8f030bc645d436f941703ee0fcc0f35417818a035c1b4836b05c23bca0f3c1df03ce3c0a9fcc0871dde01a412f8eff128e02dc0e282ad2206445434c8efb060e092c00983f31a2a4fd60bc8f00816f097c77f89470d323bec0438eef011602dc77481db03ba3b9c77b8f032a7a142caa053b19dd6097c77f8947010e3bbc9d8808b0006003477481db1dce3bdc0bb948124954ec612f8eff128e24cc0438eef038a4ec4782826526f21e5a9d8c0871dde4de434c8efb07ce3be412f8eff128e021c7778069038a440c3c1915707e253e299cd15724170f9c77c494781e23baa499c6430d323bec12f8eff24163a7c77583f507d20fcc7828ef91e02179449986991df6097c77f80871dde01a40e2894716a2141c99c80bf10f6216c41b849f087215142b785d10b6e3c0a4a3c25f1dfe021c7778069038a035c77e936906fe127c41d8837102621ec4a382a71dda4a64778520ba4164ce6043930da6f23bba905c6430d323bec0438eef261a53e49d88ef907ce3c1413293390006482a9d8d4f9010e3bbc03481c50086455c905877f047e1eb443d808b001a3ba40ac81db1dcd4c3634c8efb010e3bbc0e283f107ca3c1477c82650086261c499c08f1dfa3f2c5a8469984be3bfc0438eef00d2071423886991dce076c0ef8ef71dd23c0c77582ad0116178c0789103017e21ec87f8805106e24cc74f9175093e1b7c98685091e024ec478393f50c86192478283fd1df2010c9b4898724da08fcaca53f58ed20f3c132837d1e0a0ff477c53b184be3bfc4998e9f010e3bbc03486991dce3bac078847103b63ba404581c51dee0ab4881878321fe505c328915900120f3a9bbc0431df14c360438eef0d323b9c77b82ad038a076c774808b04be3bfc77580f103be3c0c0348471017e216c8e4c5e30b7524ce12f8eff08e21a6477381db1dd2022c0e280871dde01a477580f11dee0ab405f885b220643fc0ef8f0321c63c04284932e8d33097c77f8471010e3bbc03481c50d323c0477580f11266145478181dd1dee3ba498082ad060e022c8818d1521fe05dc89ace9f21c710241ff8f0523923be2499cef704be3bfc775847101e22a2c74f86991e02021c77782ad2a7a19249fc46999dd6097c77f81c501e217940bc913521de1f146e4835103ed097e0438eef04be3a7c34c8f0521c63bcc9bb8932a26b05e40438eef28324c32499d0e31de6097c74f89330d323c140438eef20ce3bdc77682ad03f644d412249338fae208c34c8f0504be3a7c0438eef080a0fbc1fd8f011df63be4324947f0a1214344998f02a1c71a64782825f1d3e3bac0438eef038a098c15080ef080a0fbc1fd8f011df63be4324837d1446438c23e87d71e06208c0ef83d10a1a3b9a8b3c30728d944d632493b09267077c773469984be101c74f425f9dee1a6478280871dde071406b82ad12663b9c0ed81df1dd23c0c775808b01d244d412f8ef322ce509c3e093f4a84f021c7778069038a21ec23e83ed1df5459e1b4916684bf44d44998ee71dd603a40ef8f030d323c140438eef038a09841b5825f27eb07dc2f08b2388063c0212fd13512663b9c77580e903b63ba404581df1e06021c77782ad00d207143e087c710f62c8c23e864304be3bea89ac699226a3c12499c6991e0a24cc89ac40329f124ce0438eef060e0714499913502ba3ba40ee8f030a161454ad18f009267021c7778307055a1a6478281c501ae1ecc403893304c23bcc8b3836906c924ce0438eef0d323c140e280d70cfa03ac95c8ef28d334e5c49980871dde09940e286991df619245119379855a3bda99cc0871dde09943b993391e051a6634c8efd011e021c77782650ee63c0c49983eb29f24ce68b0878326674ccc77b4699810e3bbc1328773126607141f583e329f23be48b080430f021e1c3fa886d257a3c1c90582a705423bc4779869924ad482ea7c80871dde01a40e290e101163ba40ed920aa57b099415792bc8d330f7c32183e31df20fac78094f71b0e10e4257844929aa4ce4103927b0d3254641d5533981ae54d41404933810e3bbc13280b50ee63c0c23e8efb12661dfc8b083eb29f11dce0438eef038a077c77387731ded482e4178ef6a1c702f40438eef0c9211f41248f0303be45ea499d0db0f6e02f40438eef1266190c87d824504923bc40fc801321c645eea0c8ee6a1c7071406c80d703b6077c7748f0308f23bf41c78281086e0cc49054933816a021c77781c51dee097c78181df1dce1dcea438eea84bf02d405e80871dde071406c85ad08f23bf41c78b5107d620bc0ed933883c303bc775414f854a5672043c087029e3a7c2228772829f))) (q (ReplayFast.packedGroup 6 0x3bcc74f836b04c20b5436f86dd0c8643ec997482b88e611f477f8efb01fe29247794765804e00b404380df128e03742448efe83d7045c77481d10232040c013802d0066021c783876501be251c06e8eff090a121c2418efb1e063bf42b981eb1056231c997d5291de107ae4a38eff090e3c0c2418efd0ae602d43de885b031a16e40f58eea8ecb3c1c08b8ee903a219cc777806901163cd43b287e3017e440c42d90ff2b12141c99792eb1df54cbe28381171dd20744013802d010e14dc2958f031e0216f4997856f0ae63bfc77e918b0a89562608b8ee901163cd40e886731dde01a43f187a1105a1e7c85d95891e06564c32886471df63c145a883ed1dfa0f9c77f85731e223be2ac9c6731dde046408b8033010e54a477893b3060a05b2ac4c7e3006a488477d8f370ce63bbc3288069022e3ba40458f3503a21e7c85d8033060a4ecc9ec8ef08fc7046408b848108fe11ec7818efb1dfa41a45a84765810e1d943a2874702d91d9678381171dd207443398eef00d2022c08c8f35020600d401995291de2080419b87e304fa1aa477e9589017e1ef40c8856f20b61d92ac4c035004e00b4043846d08ea10c48c58efe8fc7022c79a81030fc644143de8799032211fc23d856f1df655766c38efcaa530cf41404673888a54a2335c66b0ce61caaaadc331050155466ff86691e0e11fc321808b27021dbaaa0ceff01fe03f47758ef31d3e05dc84455398066094aa94c03304a13cd679a95931e0d534e0af906111e13cd614e80331e6a0a04a948ef09e6b00b414e8027261a00d400f80331bfe340479a894b84a619a6334894a9e6b00d40168027003e340408f833c9b97177c2398947108221c424f84390a8a15bc9d885b68caf3a7c2ef8473128e372c77986571e0a0f9c77c915727621dfc3c48869108216dc87c856f0872151232bc9470cae42148b08eed04ca4d1c777465788e6251c3bf878910d2210432b849e9b973a7c2ef8473128e372c77c83e71e0a42248b993fa9b973a7c2ef8473128e455c3bf878910d2210487c8657887215142b785b48a3f021c0b4421180ca01cc2ef854908e6251c0438dff220621ec3c1883722ae43e4a7c93150872025c1c7848b0a8a15bcadf850707c208440b68657003e1394618421180ca177c4a380872b7e142c0b48ee6841f372c6ff936d1e06083c108851f1e02177c783820d1de20aac0468475128e0f9c1fa8ef91d3e01949618d8709ba429c29d8ee7262a075c79a52c388ea125c77e936929f21aa41bf92c29b9700dc1f08b512afe11b42488efd1e0e3c0c04794d31dde083477886a91b960fc41fa83e71e023a7c77c931d0bbe0dfc96190f89b97083477882ab040a3bb41088f03128e3c146e58e9f04d601049d895b29b973c14781849707d20fcc77585f90c7a49ec6e554d3811e1244781846d128e01a415794d31e0a1b84775950b839a45d2a69c3f107ea0f9c7808e9f1df24c742ef837f008643e49e6883904ba209c7768425040e1aa47785327855e14543289538a60311d423f847b1dfe3bec77e8097116142de15b80dd092a1c427c3ceeb03920c1406f80c11de60af4043807502ee040477b956306d642dc1b28f051006197c3c1933f1f0d44f60bb81c90206001498094d322790e160ea8067128e05dca8595190efe1e0c40c87ad264e0564283800d002a516478393171df611c445294b30c860e12a8cc94722b1542e0ea8067128e000c00480050082056477687b521de4d1c4118643114a3bec3388f0728b311d41589102a79701a4778808d0efe4eac43d533b83963baa95cc77f10320fb41fc8efb1df20df495c82b71e0e11fc32883ce83db09840f643158bc6073477d84712676191418a533b8bc6073477d837d08e20f3c87f883b21ea1b8418acf05081256ac78040639df23bec1be847100d6025c4a38087091a0c547838eeb00c601b407d919321da3bbc7788ef70ca2072c28b94b280c7025c24683151e0e3bac77d8ef9092e021c6ff8e9f081e103446a86430ca23bbc9a382b523263bb4031934d2926094c77880332a16161ca2c8ee691ab0df4238806b128e49741e7817710463b9c29388d518663bbc77482af1dee022c84b4315891a3bec77c8497010e0adca6e840f081a3bac37b8087091a0adca6e8e9f08e2251c6ff83150c8649740bb8ee700de149c8a58f37003e00d408d865518610c56021837d08e201ac4a3926d1de23bdc04681cb0552261c88187990f06455c0bb8ee72ab6452c77781032675079e4118ef9128e021c6ff81e71df611c498388fb2402480c3728ee70a0e142421c8f071e064e940b48f371dea0be408d831483cf4f2c2f289471e0a1b9c0f353cb8bca251c1fa83e71d3e3be40c191570f0a1f1c9d593cb03ed53e64a384971dfa4da4237849ea90f124c04382b7290340e4a6e511b856e446aa3ec263080e3c12a13c37d08fe190c1e788230f12010ca0fceeb282f03a49fcc18322b14b0696093b183b23bda960c94708fe01ac155808d017e21ec3d0905f0efe208c9d892c10ca23bbc9a394931dda0c14020807f2ab63b9c28a8ec50c994b0604682ab08fe4ec403589470f3e42ec3d08823010e1dbcad083d31dce141caad8eef258205b29d8c06b128e1e8441180870c861dbcad083d31dce141c0b4816d05f2046ca4792f729223bb299cc6a90d9d) (q (ReplayFast.packedGroup 6 0xcc04381d504fa3bcc29c8eef056a02fca6e8e9f1dd605dc3358d150d9f4c04783867104a519ae15a86638066561a05fc27d1de614e477782b500f23b9c0ea808d00ce3cd4019846d0922122c24980bf0f3e3c0c77e8f07100a21bc35493b9060a1b3c32182588a7301e477381d5011a019c79a83070cc611b42488493017e3c0c7838805277109f603c8ee703aa019c79a8103006a09f477783070a7211b4248849326823c0c3ea8f0684fb09f4774811f023a01e477381d500ce00cc6ff866b0f7e036c2368491092609649a08f031e0e0c143eac80727711efe6ff827d1dd2047408f866b0faa3bf4046803500660f843df850708f61f84783830512b11f5613e8ee9023e047401a80331bfe122c3ea8eef0cd60f8428386730fc301e477381d51e6a040c8a893ac8fab122c331c0791dce075479a8103006a0c1c29cc41f10060d9a20fd0ef222a057c8e993b284fb01e477381d5020614e40c8856f2aba040c03c8ee703aa14e40c88f35011a15bc331827d1dde0c1c10080350faa0f84283910f276e107c3f047d58c864ecc3e9880524d23baa331c49109163c0c2b98efc84fb023479a80791dce075403381850cc602fc82f934110de00d4019827d1e0e1efc32186651b0e3c1477e86e30d521b223dfc0791dce075479a8103006a00cc1f085070f7b443c339c30504a909f615e867104f9198e03c8035006611b433189590ce20be461b83e08cc73c1c23d955c8a7301e477381d5011a019c79a87bb0f7a1e0c87780bf03d63bbc29c82bd1e0e11d477f83e307de0fb477c8e9f0cc34994782453988da01e47738035004e00b4019808701ba09f43388f0708ea292213ec25907c20c1428393b683d71efc40387e50f764454100830704f2090c16391c280f33cd40818035022e3ba404581eb0ce601e478382b705760af47798ef71de23bbc0f0833700d2198413e8efb10563c0c9e08efd264211e486c427d83d601e478382bd1dde198c15d8ef1003e031c15b8ef30d2e4664182808702da07ac03c8f07057a3bbc33182bb1de2080479a801f018e0adc7798697048a19247828069022e3ba477b833703c204641a186730116046c08180331bfe4f6c13e81910f7a02fc23e8f03045e14e48f9427d803e07ac06380791e0e0af477782b71de63cd482a8e9f00d2078433981171dd2022c2b7827d0f021e6423b84711dfa3bfc0f6904926ed09f62b781eb00f23c1c15b8119022e0aec1a18ee91dee3bc419b801f018e3bcc15e8eef0d2e4f6c33182011e6a09143248f0520aa3a7c06d8035006644143fa827d045e10dc30d86351dfa3be41c0841d00860e9a34bc2612b01198e0f580791e0e0af47778069022e3ba477b82bb1de20cdc15b8ef303c219cc06d808b1e6a040c01a87cf222a1ee4ad591028cc307ac03c8f07057a3bbc15d8ef104020adc77981e11dee036c08b8ee90236046479a8dff0c86490c9378efb1e0a098cadb87d5048901e633981eb022e3ba4045811b02323cd46ff86631de60acc15a8ef11dde1a5c3e780790c8643ec9b78e9f04ca3c143f186611df51f8e777806908fe4e5c3cc40798d2e1f3c0f586631de60ad47778069022e3ba477b82b31de20cdc1008119068619cc0458f350fc61e643f78efb0ca24f3c9b78e9f00f22a523f7c1eb022e046435f80db006a0f8483491aa8d2f045c77481eb0cc63bcc77b82b31de20cdc15a8eef040219cc06d8f35020600d488287b904fa064435495a28cc707ac06d811b023200d40198dff0d2e3bbc3318efb0cd60f840b182548cc71a5c77781e10fde3a7c01981190236198c77a81171dd2046408d8f3500660c44aa882548cc737fc1368f051dea0c4412a86631f111fbe0f580c724211a5e34b826127d2098c74f95531df51a5e0f08673022e3ba40458f350d2e3c0c24087ef1d3e28a477d8eeb00d207843cf87f11dee232c371955294531acc9f58efe8fdf19cc03481171dd2022c79a910321fe1e7c85d80870fde3bec32893cf21ca005c18283d50a0e05b23f7c673022e3ba40458f35130e4af40218797a4163c1234bc01f00661e5c23a847f0fc63bfc77d864307c60fbc1f68ef91d3e3c14371926514521e1c43691890d2d1e5e03481e10ce6045c774808b1e6a1e7c3f88ef70f2e3a7c77588cb0dc61b949f28f048f2f19cc03481171dd2022c79a910303d6036c01a879727c63bea3cbc53707c2190c3cb4673822e4df20f5cef7022e3ba408c8103006607ac3f787bd0ce6125424795931e0519ce3f787bd03d61d9408b8ee90ce63bbc08d8119005a00cc6ff95890c86490c9378efb1e0a567499795b783a23cd40818035066e4fb4ad5c19108ee568e2b784371df95676043826304ca3bcca6e8e9eab1300d40f58765022e3ba40458f3503a219cc7778069023200b4013808701ba56243cf87e5020600cca948ef10402435c1ab8278ab273bf49908337265d5626ac48f0308fa11e477d8efd27834f04abf558990563bec2388eff2b1211dc77e55898dba12e4094482b8a6e55fa3f7c1eb0eca045c77481d10ce63bbc034808b0236046479a8027005a021c6ff8785017e11b406e882b1e061fbc238846f1df63bf429b924316a11fbe08c81eb0f0a045c77481d101163cd43398eef00d21d9405f802d004e021c23680dd10563c0c3f787d300663bfc8d480fd1dd6) (ReplayFast.packedGroup 6 0x52cc9a5453982423ba408f8dff03c23bcc15a90790c86079a25ec1eb1dde19ac77981e1060a01e477381d7017e3bec28a803304aa54fc12841eb80f23b9ca0c84bd1de602fc77d81eb1e0e194429c80791dce075c28a8f350206079c76b910e8a7302fc77d80791dce040c1598ef11dee0c1c29c864c83d712f477980791dce075c05f8efb0a2a3cd408182b70eca07ac2c3c1211dd200d4019808d011e3bc42c38efc897b01e477381d7017e3bec28a80671e6a040c0f084bd1d3e3bac3f08f070cc620743d0817910461f8e8718f008cc700cc0468ef10cc637723f0c1e100f23b9c0eb80bf1df6145479a86738ca24fa40c84663817e3bec03c8ee702060cc477b83070c9a451493444bd83c201e477381d7017e3bec28a81211dd23cd401a803304c206443288f07097a02340478ef11dfa0aec2c3c48f0502067c21b44bd80f23b9c79a81d7017e3bec28a810303d750648874191a4fe287c1ea412183d6064478381211dde01e477381cf011602fc77d8f350206009c0168087056e1d9425e80dd29ba03fc74f8eeb1dfe05dc23894191a2912f60c88f0700f23b9c0e7808b017e3bec0338f3508da123c24a87a11dfa3c0c41183810a2a0f320f5c0791dce048477794191de63bdc0f581e102423bbc01986630b0e12f4aad8ef08cc702fc77d80791dce009c016808708da11c406e8eff01fa3a7ca158eea83d707840c88f0702423bbc03c8ee7039e02fc77d8f35020600d406d82bb1dee3bc4183833703d656ac2c3419182423bbc03c8ee703223bcc0f0867283231f8406d80bf1df60484777865100f23b9c0e78103010e0acc7788ef7040254ec19b8307264e141c28688c50cc63c0c78087cf128e1ee477f944903211f8605f8efb02423bbc32880791dce1f84a0c81e68fc301e477381211dde19cea0c8663817e3bec23f80791dce073c79a808b00ce1e84411879f2176048477786510495107e3cf87a12176208c125d1f90495079e05f8efb00f23b9c0818027005a021c06f894701ba3bfc24384831e0622f477e4121806604840f381e128a63bca0f3c12103ce00cc20f82b9056a3bc477b8ef30ce6161a20fc1212a71079e05f8efb00f23b9c013802d0066021c236847f08fa11c47838f031dfe0af48d4825901ba03f47c38e9e8243048478281e7128e3bfc203827da72e3a7a0f3c6431dee0484782865f04fa02fc77d8f0708fe01e477381cf0116019c79a8103004e00b4043879f0f42443c40388230a2a14347818f01083e079c77991a908123bfc74f91851dfa0ff403141e78c863bdc0908f050cbe3c1c13e80bf1df611fc2c38ef103ce12f603c8ee70116019c25e458780f23b9c0458067066e12f667e8eea883f0ae4aca427d817e3bec783847f00f23b9c0e7808b00ce3cd4081803500660c143358ef303c2094468987990f3e036c77887b910de0cdc0c8856f086e4ce477e41219dee061405f8efb00f23b9c013802d010e1a0409082bd0eca09f4236847101ba3bfcaa080ff01fa3bac3bf8ef31d3e1eb48b48177060a3e8a13ec079017e06143408121057a1d9477381cf0116019c79a879f100e198c6af83671de2079e19888348243348c94186750e4a04820a7c4851dfd02fe0f380791dce107c25e8e9f029e09f40f3830500f23b9c03380330ce219948908d131e0e3c147798ef10dc607841368ef703aa02fc9a083590fe23afa25ec27d0c86079c18280791dce00cc77581c9097a3bda0a7cef7029e3a7c05d827d0c86079c18280791dce00cc25ec3071dde09449b29544829f079c18280791dce00cc25e814f262a56bc7838959083d12f6236827d03ce0c1403c8ee7005a00cc04384bd018e161c782826d04ca3bcc8c98eee8b0f199420f44bd810e0944777826504c23c14779865d26023c1a0a7c14f016a45820a7c46d03ce01e4773814f1dfe11bc77e8587083d053e2368103017601e4773877f0f5a056c28381e7010e0fac1f68f011e0a142c78187d51de609b40a784bd0bb64b548f0854b0aa22af20a7c7870fe202d4236827d03ce009c04387e11dde19c44798f071dee3bc40a78359017d1f860f3807922f51f5603c8ee7005a021c07f8ef723260c1c777466183aa3bda13ec1e7060a01e4773827d083f5064777427d806609520f3c0791dce019c79a810303ce11b4248848b090a124c7818efd1dfe3c1c0eb808f128e1e8488788410a163c041f283f11df23c1437089ea83cf01e420f905f0f0a079c74f87d51dde09f47798797262a0f941f886611df11e5e0f0915721121e5a367c3e71e09161e03c803308ea11cc7838f0312b20be49df8587024109f6019808704fa0ad436747d583ce3a7c20f905f0f0a1ecc85d8f350f7e1f5477980b504f9079e20f87b510820fbc1f483f31dd63bfc77c8f010bca53e40f38ef304fa521ca1447d580f23cd43d882651e0a0fc41f393151dbd1ec63d8807e8f7f09840f687b1800e090a20fcef700f23b9c08181d502b2107cad3453f84ca25bc872441f87e64fd4775427d80f23b9c0338f35020600d413e82b7056a0acc7838eef1dee3bc40ea808d083e440c4a38eff07d60fb47828647276642ec1f787b31d3e4c5492545398f624eca13ec0791dce3cd40818027005a021c06e94dd01be3a7c77581770392056468a905f000614fa05fc08d00f23b9c79a8103005a)))) (q (q (ReplayFast.packedGroup 6 0x83c782826b0dc201fc9a987891df2210425185df2a3d083e10791808ee7199c04393a08ecb021c2488765056a199c9d047658eca12446ff8ef30ee60f84283853726da3b9c98a87970efe1eb43cc479b928e0ae415e8ef71de23c1c0ea808d28b11e6612a83050cc205723b9c947006e0dec1c3838f1df23bf4237934d182e3bc478386e525951d9624883e50a463be41f08b5107e2010c0188efd1e0a1b3c779826d0dce4d4a367c0870cce464a18cc697231a0c1477981e100ee021c77b836b0d9e0c6477a831106260c347739483227a4d22367cef71de2024c7749207066e244218cc697231a0c140f0807706620bd49348803100e1e0c87b948306323b9a34bc17728c9199e33394928cd7484c78146679dd603fc77f86639dea0e1618283111dce0e1477b464d8082507a2dec2610542078403b80870f0644548b087bf262a0c140b34587a7f61b3a29cc49704c20a840f080650c8625bc43d866708ea3c1432e8f06897b1e242a48261054207845a885071b963c0c29b841f9dee3b9c0ea882e879711fc15281e107963bc4046841f1dde4fa444c441f9e02523477b83111dce4c5428681d521350f2e15281e107964d349f48eee879722643b9436582d2059c290852d184508d61b280fd1d3e08d47798f051dea107c77782611dd6078420183cb1e01107e063865f04ae0c447c38ee686cb3c145918f05046a3bcc1b284071d3e3bac0f083cb830645843c387f107f23be40218ef703061fac1ab924c82bf072c0af43658912021c1258eef04c251f474f424b857a197c9d042359e0a495c32f8eef080e3a7c20183f91e023be40218eeb2572505a0f5c077010e05a40b385070a6e0c1478193b90b7a1f44198856f215a3ba20f3c1cd266d02de81c8073010e02da0afc36b03ed02fe043903900e611e477e80b7a31653da058c0ff223501e67758e9f00f202c477986f901a6030c16f4079a072021c03c82b7235102c603880b080f33bac74f8ef3016e11b404380dd00f23bbc7c380be82431f143c19416817f3a7c05b81771f4502de15e80b19dde01e6a158ef680ef00d405f8efb02423ba403b846d08fa11dc29c8f0280ef048477480791dce3cd40818027005a021c0f38f0300ee02c405b8f070b0e125406e815f1dfe46dc07e8eeb1de63a7c0bb944282bf3bac05880b71e0e161c0f38f0303d601dc1b28eef017e3bec03c8ee700ce3cd408181c9151620748818e9f02f243fc3f140b78162079c781807700f23b9c1b28eef03d63cd405f82351df502c603b83651dde02fc77d80791dce3cd4058824b046a3c1a058c0db00ee0d9477780bf1df601e477381030162251c0f08eff1de61f5415b82b302be3c1c77887b30ca202da125c07706ca3bbc03c8ee71e6a040c15d8ef71de2075418391a2846b1944a9e8ef680ef0d9477781e71e0602fc77d80791dce021c283850d1e0201dc4a381e103d63bfc77980db0be21f5415b82b30bb63c1c77886512766504425e407780f23b9c3308ef7017e3bec03c8ee70a1a3c041b28eef00ce3cd40818307046a107c783858722061e6468a90ff0f064454125864907963c1403b82398f62193203bc3651dde02fc77d80791dce019c08182390ed601dc89a424b80f23b9c79a80672206445487f83651dde02fc1258efa8c9b102474f441f86ca3bbc05f8efb00f23b9c0338f350ca2107c0f38f0302423ba401a808f1dfa0f5624683d4846b079c78181211dd200d406d8235011e14e677e83d58b1610da11ac2351de6031c1b28eef00f23b9c0338f35003e440c88a83d51e0e0aec778869723310f5605f8efb1e6a19449f48248846b0d9477780bf1df601e477380671e6a0adc1598f071de21944046823527650d9677583d50a72079c78182b91de20af4783808d1e6a0ad477981e100f23b9c0338ef703aa1e8441684bd10f61f043cf880701b6021c1b583652a7d14e60f38f0307aa0ae477882bd1e0e023479a82b51de6078403c8ee700ce3bdc0ea87a1105a12f443d87c10f3e201c06d81030066021c775836b0f7a0d960ea85070bb617740fb815506c912f60908ee9017e3bec2b7858b118e3bf21eac3d5017e3bec03c8ee7020600cca9c864307a6207c82f8251060a4eb477b43d587aa01e477384bd0c9a3c1c29c95a68c9b0484774811f023a00cc6ff894a897b0f540f38f0303d60484774811f023a01e47738f35020600cc6ff84bd1d3e3bac0e485391e0e19a42c38259060a345229cc1211dd2047c05f8efb00f200d400f8027005a00cc6ff825104a630c432c8f0521ba36c477944bd80f23b9c28383d503ce3c0c0f58f35020600cc25e86610f3512f60f38f0302423ba401a8087011e000c77e9159091a162c21787890bb610e4420918e87ab079c78181eb02423ba405f8efb00f23b9c79a8103004e00b401980871dfe121c77580dd039203f474f817707aa141c2868f010be2176c2c58efd011e1e6a1eac0bf1df63cd403e41eb804e00b404380df128e03742438efe83cf07ac77780331dee12f41ea81e11de60ad40f3864304a50f5677b8539017e3bec08180791dce12f432687b5104643bc0f58eef03ae14540908ee9023a019c79a8033221e52cc0088ef107aa0ae432182590e860c7a29cc0bf1df6040c03c8ee7097a19343da882321de07ac77781d70a2a019c79a8539221e) (q (ReplayFast.packedGroup 6 0x37477e894708e212541c08f03079e178c87f883b093e4c743ccc05520a919d60318f071dd60af49a68c17267e463477880211dda415404682d11df601ac2328f0501be03ec07e8ef31dfe0a7c144826908e22d52168c4651e0a018c78394871de60b4407e8eff0dce19d477682690f323baa33ac67508ca3c140318f07290e3bcc16880fd1dfe1b9c0638eeb267e3bbc13187998f321ebe41f87f10d651e6633a84651e0a018c78394871de60b4407e8eff0dce078477587992afe1ebc87a94e71dcd19d62328f0500c63c1ca438ef305a203f477f86e703c240e403680770c8619c477782a104c619d43f687f3222a210412281f903f63bb402987b180721e661c3838f0f7a3be233ac0631e0e521c77984651e0a19c4777826305a203f477f86e70f6118560299140862b43ec88a87ed0d650b460318f07290e3bcc24984651e0a40e4775806d010e037414e82bd05763bbc7788ef704c608041688643048a44543f688cb0dce5512168ceeb00c63c1c77b81cb05763bc404694871de6119478282bd1dde098c034829d03c20fbc77f86e711961fb43f4911510f646642378473060e3bf47818ee7071e20aa031c4651e0a40e4036807700c6190c32386451dde3bec9a68ef107de3bfc4a384750dc20b447768053040a00e41bd8387071e3be49658efc85a3119478280630c8a3bec3238eef0c860b44063942304a50b462328f0500c6190c3228efb07de3bfc3708475128e191c777934d1de20aac81c8eeb010e0fa41f98ef91e02179425192c3107e122c3f891931de609a412fc28905a1018e0318eff0f663bec23f83fb1df20df41e7882121760c5477780fd00da021c9f58ef304be3bc49b790fa84bf43b4159825e862b18544ad87b31df611fc0318eff07f63be41be83cf104603f403590391dd6021c9a68ef1055646343d081e1062a3bca30ac7b31df611fc23280631dfe0fec77c837d079e43fc03586bf20723bac0368077010e19e43cc8053040a00e430a867528ae1d1c77388a91a2607247798ef11dee0784a5947998d7e11943d986791df611fc78280631dfe0fec77c837d079e43fc07e806b1dd601b40438eed18b61e64ab488f31de612b40f086e304d224948c687cf854a440a3ccc4651e0a018c77f83fb24f603f481c808728420c568c982b504bf12b416f406384be3c043d98efb08ca3c146d88ef30dc2251c77583ff1df2144c18a90ff1e0620ec03187bc84bf1f3c4ad87b31df6119478286e1128e11fc03590391dd64c1c41d884121fe0f3c1e983810a0e14242868efd1e063b9c3cc848d04be1e823e7c7b31df611947828db11de603ec370894708fe1afc81c8eeb010e19e48c987cf1df20ffc7809307107643fc1e783d307021424a308efc8f9f1ecc77d86bf08ca19e47829039010e36c477980fb23261b844a38eeb0a260c5487f8f03107612343dec9eb1df91ece3d983dd0f66119478284851dfe1b8477584911e06178c3de8dcf07e617e23dec6bf0f6611942428eff1dd6124478185e30f7a54843ab81c318ae0d5c59f47bd9b3217da3d9c4651e0a1ecc3de8ef304c609a477791191dd91ef63d9903900da021c07d90ed23263bc49b78eee8f6740e404387b31dde1ef477980fb23251ef67758ef703960dac1f78eff08ea119478286e305821afc77f8705124a248c78b47b388ca3c1481c825f1dd61ecc78181cd1dee1f3c77981e10dc61ef446547cf8f663c0c77581cd090240e412f806d010e03ec8768ef127da251caa247b39dd646342328f052072097c77587b31de6078437186b30f7b01a481c806d00ee1fb43f4911524fa09149e88efd03f23bb41c7805300711ece81c825f00da021c07d90ed1de243ec77b87d3100a216c3d9830703d63b9a3d9d0fb0fa620143e7882700ee021c3e883671dd20cc4856856f0b163bf423d93f111911ec677586b391963bda34cc2a108e219249fd883b21fe44548fd44658d661ec47798fdf080e3bfc4a38eeb0d323b9ca048471039205e428684650022426a232c17908c91ec681c87b30f623c1a3d9c4071dfe3bac04394870f3e3beca0a8efc8f63100477c84071dfe3bac1fa8efb062a505478180631df91a669f28eeb231a147c34c8ef308021ecc3d88f030a6e018a3d9ceeb29be3bf23d8c6991de640e4043879f1e0e0fd42008ef9062a3baa3cfc48f056e537228fc0770a3d1e667758087039a071c7818ee9091a536c2c585da8d331a64359c3f51df51a6634c84011df11aae77580770bc61794a2f8f028d3311c47ef8eeb128e01dc1be86ab22963c0c2f186988d570df477584711fbe251c78085e50d3301ac7758077010e05a40b38507060a3bdc1e6836b103e43fc3e38805220607d4934808b03525312232c1c90a1a1192289c471238d143e7758471091e125477e8f03282a178c9fd8f0484733bec77782a100d6251c2368077010e1acc783848f092a3bf4781808f07024ec4511879f10f6440c32490bb0efe43fc78283cd2a06142418282391e010cd6783848f1dfa12547818381011e07e4035894708da08dc102820d1dda3bc414f828927621a643cf9103110e1b9c3f290ff04f60f341e786ab0a26143c8ce83351ded1e5e77986e703c2124c2458f071dfa094c102820d1dda3bc4134910c8ee71d947818473128e4d1c77680410ee6124c2458f071dfa) (ReplayFast.packedGroup 6 0x7ac7828efb031208d478383f91df20df40318e9f07f23be402184031e0211fc1e788230f12507a0c4c36d1df6053c0438eff072a3bf40c48ef1012a43b48c98eef00de3b9c0318e9f0cc24de488b41899df6053c0318e9f1dfe0e5477e9185104242ec0c48eef054e4ecc232911704970c149c08ee6831309cc77d814f00c63a7c77f83951dfa461440d882706da07ac782808700e20ad4848824b23264bb4783809305561aa44638ee9222e06244e943959dfe0e54227450f860a0c1ca16444f86da021c04b91931dde3bec238894700c63a7c032844f1e0e0adc06e89331ded119623880631d3e251c0328ef727560c1ca5991152765113e23880631d3e251c0a7806500ee021c1578eeb1dee072c3768ef1279652cc87f9115079e231400483052a1245621cac36d010e025c8c98eef1dfe3bec0f58f0500c63a7c37b8f07055e0e5412e8eed089e4754840444f83d63c1437b8f071dfe1bec6ff875900c63a7c2328ef125823c0c2388947029e07ac782844f1df20df492e9399262a2354775446585660b6a1b6c36d1df50e560318e9f128e22621c2c6631dd50db60f5814f01b63c1490682df1e0e018c74f86fd1dfe251c36f846d00ca01dc04383951dde0db47768ef51dd63bdc1c281cb1a2654248788ef0872b018c74f846d055e3bac77b81cb222e3bf42468f0321ea20fc43786cc86db45b49a342d18dee21420a7c14f1dde07ac78280631d3e021c1b686f70dfa3c1c77f82af0ca23bec03983e71df2010c1ca90ed05a10e56248848b1e063bf4047821086db053c77781eb1e0a018c74f920d05be3c1c14e82b30ca23bec1f38ef900860b460f58f0500c63a7c1f683f11dfe3c044a384752796507a108c3e71df20fc478080631d3e4ec4108414f83d63c1415a814f229e3bfa0a7c64303d63c149a68ef1010e0b4478382ab056a4e840a78efb00c63a7c236894725823c0c977848d1dfa0e0435480631d3e4d1c7768041056a094c0fc9493269a01946ff92ed06da523c7738ef528a241e447a8ee886db2dc45ac86a5176d0b4615a93a1019e524c03890b683d7018c74f8077010e40e40f5864305a20e5477786cf268e0db47768041029e3bec3228f0700fe123c24a877f1dfa3c0c40c88f11dea1454a319502829f0ad40318e9f0ee6053a1cac1eb2072021c32386491e0e3bec18ac2b7233d07ae0318e9f03d601c47778265062a2482123c2470082430a18ac1eb00c63a7c0388eef04ca01bc9cb8ee70d0201dc0438ef70ca6075433e827daa123baa0f5d03900c63a7c03b80871bfe07ac132826b05a23bbc7768ef5232622a4102831308da0c349cb838b1df20f7477d925d0d2e3baa0f5c3151e0e1a040318e9f010e11942878eef0cf20abc1ca90ed1de209f487d8ef70fa6436c402885b0efe45840f58ee7262a075418395af0a7d143e232831520721a04043919308da0f7477d92830a1e3bfc24184872ade3bf478180631d3e023c9d893970edd143e0318e9f207201dc6ff89470a1e3bb445482050e8e0e2c77c85130086145e41187892801119681c80631d3e021c2328eef0d9e0ad49a38eed06da143c77d88b10ee63bfa287c0631d3e01042368077010e1df403f8efd0efe123440c8f0307a65684a32950288cb0c5478380631d3e021c157839521da3bc413e90fb1dee1f4c86d880510b61dfc2328efb08fe1da2232c0631d3e458403f804303d63be41f29314872b0abc81c80631d3e021c06d846d06da1da477d88b10922122c77f8f031dfa4ec4866436d80c609f218ad03900c63a7c04380b1056e3bfc06e894708da124c24784951df63bf47819185011e43fc36c82d10efa0104776934726663bba168c0631d3e09941358eef268e3bb2031c6750c860db403187b31de5018e1b686750c860b4477d80631e0e1194782903900da01dc04383151dfe12241fd80dd1df20af415d837d1dde3bc477b840504c643ec78087d72a92208c77391ff07a10c561b686750c860b4477d80631e0e1194782903900da021c23886e7062a0af406e848f0a1e3bf441d83810a2d0db633a864305a23bec0318f0708ca3c1481c8eeb00da01dc6ff80c701f603f47798eff08e21a64777866f06da09a47768ef500a64d64102830d231a00e4334838b06f60e5477c83cf1dfa43fca1f436d88ca3c1407d8ef301fa3bfc37382d11df611c4775836d1dce1aac3d793fa86db19d407e8eff01f63bcc06f864305a23bec2328f051dd64ff40e4847100d60db440c887b00220f3a1b6c6e70fd20db416a469985a23bec2328f0501fa3bfc23880fb1de6037c06480c70cea190c81c8eeb2b3a0a843e886988ceb0b4477d84651e0a40e477586751dde19243de80c70192037c07d80fd2b3a3bcc77f8699054211c43e8c6ab281e288a3dec2d11df6119478286751dde19240318f0720723bac03680870f7a0c5477980b1056e1e7c77f80dd1dfa11c424a83811e060f3c82690f4862b3bbc16880631e0e1194782903900da021c131831501ba122411c8efe862b1194782826305a23bec32480631e0e3bac15d83151de11ef61688efb08ca3c1433a8eef0c92018c783903900da01dc04387b31de61b9c1318eff09120fec06e8ef905763bc477b840521f63c043eb954910463b9c8ff947e8f670b4477d80631e0e40e4775806d010e02c415b879f1dfe))) (q (ReplayFast.packedGroup 6 0x25410781eb1df601cc0a781891dde0a840318e9f04c2078403280870496440c0478efd0916037415d8f070516190c4b7428b83d63bec0c48eef07ce256c3238f0484bf083c0a781891dde0a840318e9f03c2019404691030497018c74f814f03123bbc13082011dfe1e0c11a8ef903d63bec1f285bc846b010ca004201841e07ac77d8073029e062477782a100c63a7c0f08065010e121412582352072037415d8ef1011a093c88187830401093e0f58efb1dee07640e88f0321ce3ba2125cf0703d63bec107814f03123bbc15080631d3e0fb41f585bd1e0a227c37186470d9908e603b808702ce0c3c77a420f829e062477782a100c63a7c13081e1041e107c0f58efb04723c0c23995ac847307ac77d83e50a463be4ad680631d3e010c05d81eb1df6053c0c48eef04c211bca008efd0efe14e45a8420f83d63bec03980631d3e053c0c48eef04c201dc043816702d20c1429b8f0308e6120423c8eff1e0e3bf411a90f305763bc48cc90db0efe0806932959883d701dc04381eb017608020f5c1eb1dfe018c74f814f03c2062477782a104c208443b44201840247fc10742118ca20842107c20100de08e423b820f1df908e60f58eff029e062477782a100c63a7c13081e1032219cc108c649046a3c1a107c1eb1dfe021c87981eb1dfe053c0c48eef0542018c74f826103c2226478382350576192477890fb0fae436c411877f07a200240f6420183d63bfc0a781891dde0a840318e9f04c2078477382010c86083c783876908fa01e2107c0631d3e053c0c48eef054209840f0889884033b9c0a781891dde0a840318e9f04c2078403282011e0e194423f867312b643ac872887b000e05546d342019dce07ac77f814f03123bbc0318e9f04c208d4324895b131a44e403cc0791e0507ae1e4814f03123bbc15080631d3e09840f080871eea08e42388f0703d63bc404a82bb01ba01bc7738661119a019443d9103130e478c3bf9115000e45840aa824283d73bdc0c48eef0402023423880631d3e053c150826103c2019403b808703d6440c8f191150a0e143c12141eb88e2018c74f814f03123bbc150826100ee021c0ea8ee703d6090c3eb90db0efe07b400481690a0e48ca0f5c1d5049506260c482bd1e0e053c1578eff0dca11d415c8ef1011a3bdc14e80cd00e207840318e9f00ee021c0f58eed040a08441078efb04be3c0c3b2864307be093c0b78ee703aa4d9212fc0631d3e019403b81d92b6621ec01d88370f61083e23a81e100c63a7c12f8643291a083c102807100c63a7c03b803b008600e477c83af0461097e6d88f0504be0a2a108c0631d3e053c0c4829d05723bc41578eff011a09b478282111df60aac19a421180c63a7c33282110eca3c0a19acef900c63a7c0a78ef504da3c140f08189053a0af478382b91de23bdc0f58eed055e3bfc1e4837d081a0cd4a4683130ebd0cd60318e9f00ca01dc0438dff0c861964452836521fe1e6c77342af83123bdc15c8ef1057a3c1c14e814f03c2018c74f81eb1dda0abc1368f051dea0fb420183f91df63c0477c942707950abe15c8ef1011a3bdc15e8f07053a07840318e9f055e1b8c78283ed07f23bec77c847f00864cec4c342af853a0af478382b91de23bdc157835d072a1fa419a4395904a1b2a1aec2bd1e0e3bdc0318e9f08fe3bec1f683e31e0a3be493287870fe20cd2157c0631d3e07843548efd088e3be4021807f0efe1e1c40c87f1055e0cd64658eea855f1b8c36186c11e0a0fb48e38efa83d70234032804104ce0a240fe807f0efe1e1c3ee87f104f644b40f582cf06ba1b0c43d42ab80c63a7c1338eed040a4bf2107d46f130d0626038814f03c2018c74f8065010e062477f90f31dfa023c1558efb041e11dc1c0826d04ce08d47768ef51e0e4cfc9ac8311054a190c77b8ee703aa4402155c1891dfe01c404384850555083e0c48eff00e2021c1078f03090e0aae81c80dc841f11dc04781891dfe01c40a781e100c63a7c10782351e0e0a949d8876f130e190c020933f1dd9083e0a780631d3e021c81c80dd09123c1c32282a5276244fa0c4c071029e0b040318e9f010e0624782903904da037410787971df636c47838335092a123c12c8f031dfa0c149d894650a2a534c47880050a2d083e782820f07ba3bea107c64300c63a7c0a786e71b623c1c24a848f1e063bf48c290ff107643d47754189829e018c74f81891df611c410786430cbe3c1c15286e504be0a2c1338eed0b621b32145c0631d3e55aca00425f8dca11c40318e9f03c21dfc3c4881910820a2a107c1891df6053c16080631d3e021c99f8eed0082099ca0087870fe250dc1298335274107ae14f825e831319941078665010e124c9d0414f80c63a7c77981eb1e0a06241558eff029e3bbc15a86650ee5053e1558eff1de606240398087072a053c23a846f1e0e3bf415b809701b9053e9d582af1de20a9c04680631d3e3bd41558eff128e3bcc0a78065220644544a893b2889f3bdc1839504872b0abc77882a700c63a7c1558eff128e3bcc0c4814f00ca036c23684910916124c7818efd1e0e4ec4354808d0f42202436486df05bd0abe0318e9f05563bfc4a38ef3031201cc032808721da1bb4248848b09261b7c7818efd1e0e3bac77b808f055e072c8ba436d80864d4a155cef303d63c141f68189829e) (q (ReplayFast.packedGroup 6 0xfc4780921b0bca2a22007c00502b23bec05d807d1dce053c06f80c9018e03040318e9f060a003c777818908ea11bc7838efd071e3bac0bb90c72b3a3c1432e83e707c23be4283952b22ad062603e8ee7029e018c74f8eff01fe3bac4558ef2801f0c140ac8efb017601f4773814f01be018c74f800f1dda02fc77f80ff1dd63bcc0bb826721ee0c643f8820d07da3c140c48eaf1e0d06260a780bf1dfe03fc7798eeb0dc61aca05fc1591df6018c74f847308ea3c0c78386710ec9003e0a780c702b23bec9e48f05017e081403e80631d3e094c0078ef30ce23c1c23a86e32b5e3bfc98a84bf149d056603e8ee700c611c423f847d1dfe01e603c8f06817f08140a780c700c63a7c129800f1de609b478293c90cbe291477d400f829e031c04380ff26023bfc78384710ce23bea002c07d1dce053c06f80631d3e019477b81d51dd605dc0078eef060e0012007c00f1de602fc77b807780c63a7c4548eed0082053c03e8ee71dd605dc07f8eff03aa037c0328d131de252cc3c19518801f053c06f80631d3e019403e8ee71dee07540079103222a21ec3bf80771dde0c1c3df4077817e018c74f807700823bb4102814f018e094203bc0bf00fa3b9c77b81d500c63a7c032814f01be003c43d877f018e4d640c48eec801f02fc77b807d1dce053c063808d0006003c77881591dda081c0c880770efe436c0f093591ddd078618382428323053c06380631d3e09841288eee80ef053c06f80631d3e01dc043827d00f5056605f807d1dce3bdc0318e9f04ce05647778307121d0566acd80bf9dee02fc0ac8eee8313018c74f8267029e037c03f415982b20034001830500fa3b9c0ea814f01be018c74f8eeb02ee4d248ac4159860a01f477381d5029e037c06380631d3e019443d91030efe1f0487f90ef032205640c48ef31df208d493282671e0a3bb49e4933f1df6190c289419180fa3b9c0ea814f01be018c74f806500ee021c77f80ff1dd63bcc8b4836b19fa3ba4a6c9110831301f477381d500c63a7c0a780df0186030403b8dff02b23bcc77a830d06260624776804104ce261a0c4c2050715056603183851d3d02fe182807d1dce3bdc0ea814f01be018c74f8065017e001633e915f04ca3bb4782815910f634543bf800522b105660a7807d1dce037c0318e9f011a00347788159205a417c77c878522ad02fe03e8ee700c6569a03ec14f01be018c74f806500ee021c28f85071dd6062440c820100fa54240c186971e023bbc2958ef71df6072c156948a80fb078477782010312053c05f8eeb01be018c74f806500fa09747768ef703960ab443d808d1de24cac0c8836903d508060a780bf01fe3bfc28f847108e6539c77d419183c23bbc0318e9f00fa3bd412e8eed04ca3c140a780bf1dd603fc77f80df018e021c8168ef905ba455c36f86f70f123c1c420930103224f54780407d83c23bbc03e830503121ffc775820106623bdc0e582ad06cd08060f08eef0312436c03e830523323bc405f932b1dda51b477b41eb83c23bbc03e830503121ffc77583311dee072c1b041e1888a01f605f851f029e018c74f807d1dde199c3a281e080fb053c05f8eeb0a3e01f477d85371e06073407f8eff08e614ac78085e500c63a7ca39818901be01940f583df175e34bc4ad823b10f507ae0a780bf1dd603fc77f851f00fa3bec2958f010bca14dca398f030312141c06f80631d3e019432186571dfa079c11e824116f101f60c48819029e02fc77580ff1dfe147c28380df00c63a7c03b847125d623c41e98f071dfa190c3248f0522623bc4153807d039a19aa0f0c1891032053c05f851f0a0e031c0318e9f1bfe199c45486431dda4ef4890853303f23bec82583d28313053c05f851f00c63a7c6ff81891dde199c3a281e11e021484853912103124be20f0c51f029e018c74f80bf03123bbc33387450efe3bac06f80c3018201dc6ff81830c9a455c7768ef91152081418b838a831320dc3bf814f017e3bac07f8eff0a3e141c06f80631d3e0624132825d1e0a3bb477a81911e02060c8ab8ef9205a3bc41f382a71df611c49d5807c8323053c05f8eeb01fe3bfc28f80df019201dc0438dff0a561484296852706ca3bec1058f0308e24bf42f1849f1df210e494f94f88313053c05f8eeb01fe3bfc28f850701be018c74f81eb1e0214ac2938efb1e0611c40e69379031102fe28f80631d3e3bcc0f08eef04c2064477d852b1e0202fc3bf814f01be018c74f8eeb03d7060c8b040bf8a3e064477d85371e0614ac78080631d3e3bcc0f08eef04c2053c06f85bd107602fc77f84730bbe127c251858727f64c743728ef91e0a3bf478382350cba12f205fc8690a3e064477d85371e0614ac7808507029e031c77581cd0bc202fc2dd41919de6078477782a100c63a7c130851f0a0e06443bf881921b607ac1088245002e0f420f5c0630202053a0c8c077010e059c0318e9f1de6078477782610a3e141c0a780df0186030403b8dff0e92064478185310a4e3c04326807f1dda010c11c820b07163be20c8c2a100c63a7c130847d276206260a780df00c63a7c03281910422062477f41e180ee021c22281668313478c0019400829f093c1008eff041e053c0c48eef0542018c74f826103c201dc04381eb1df2010c11a89870efe003c86d8243060a113a0f5c25f1de2) (ReplayFast.packedGroup 6 0x83a579c06b08fe4402575c4ed083d20060e88d5f066e20043dc818e95bf0cdc69e4ab38996354a1d4c4ed00960ea2557c1a91e1d2a5639584e389ca138c01c4a35847a28d2545c54d0aae2e6a544cbc716ba0b2c5c44a7f80a629360609054949311d437284a2948b13dc82c44efa5da13bc3af42b9908a0ae251ec733247128e62478430945303ccaa54a23901249c4924491f812a247a50fc08b2305280e23780f103ce45924fcd45d064927d64fa8aef0d0a2baa4fac6870d262d224e9c35506a62bca4ded01d13263f6a4d1c251147a04d4540499f965a0d24580498d88ea46ca4c3d289000925be0dd93d3034d259e046829f220525665bc8b7d0aae2dda4a8d2010086368a4a5c48f2789251e3a192a0926747443928d349263126c37749278e661a343a649258d42504a096c0e702591cee303873a9247048c9b3492182f23a8a488c0350046052a15fd48d057d23ce47987c4921f1514625854291fb033457b48f3a1de1ec2096c43d0259235626a92e6825b11bc3e6412b91aa280c096812b198d235655e8a3f026a2a0a466cf4110e63de2464cdd10ab236aa463c4b50e0d23166a283451ae522f615682a91f8d22ae2e795c29153529c1a383551655227e1a682008f67071c3d9431385f20c4a28fc1c70a3d0486021812083c30ab40f0489981e24c1a34fc69f251521be34f928690a30724888483f811a45f2417c0eb21111f4e01987d28887186c22141098c3604221ccc56b073120b606b8b84904b098499a482188ee503240ec43b2ab120262389200900f1774145479f812e1e7a402c0ff2481200e04891948fff1ae487447f381c23dea3f7c0cb24e91fae01e909e82eb05d449847e58a12249a3f1c567258d1f863a08b94834f076c0d3445981f211623eac06d1379173626e85cc8fa7007c58240838306020a3e8c175189914662d085188f9f1754a9a47bf85ee55f211dc58b04751ef602e909c8f67038c8f347b1839e411a3d7c4790876178c78889f521f11e6e2d085fa8f2f0a3482b477d8b7221a43e0477b828204fc5f547738742155c8f741e98aba41bc0f4476fa9861d423b4c5ff0c16575a3b2c253268e184c31d46e385b21b3e35b86a513f11b3636893c28d57174c914420184021aaa2f4c1ef0ab217a2365c24d042d080667c82010b8633742e38cd1099616b45ee8349192255dc0c2857910c622ec8178a7e8d674c643a646638992424c2bc81232acd17ce2d185f482a7054c0a890d4840317cc2a482010b3e168c2cb8cc3162a337453f812d2126211445c856919f240bc66842018402125c2fb45f38d9617cc24b82018d660802179c55505e5080667b87610ec60f8467c87310d7e080433146cb8b4617e4599876307c21b2692b83768d671acc364856919a229fc2b58cc319f212ec3fc8b15025a1dec95146c999f212ec35985f30b3e168c2cb8cc3162a33749ce8cf30e6652fc53f46c38b42548a359c5c90b96267c4d1908323b51aae5ee834906ae324400c8b1482cf30f40b345d18ba230d2354c74306391a661dc89968d2f169427e43a38a86043c1d1467d8d16543233ac6b70c7519ce7cc8f7d02ee3b32338cfc7066e3f32337c2cd1ff1009620e80250d5919ae1a68a528ccf1afc9284665868e3022331c8fd0dd1198623884a08cb301241d28ebd013d195e05e86768c9b149c61945bd868e2e0a2ddc471151516c60e481f28b0f1bcc3ac453f82fe372229cc17f23b9147e0be89668a2f1c9c17c82f727165012287cfcb1b1513c61dc9128897b0d5c1a88c1288cb28e4232812d026a29f2232cab702563302227c46b0b3610dc23144458abe215442c88190f8a0f3405d80b503e5107e23e85e10a120f34468855e87c31cfc3b043dd84d6187c04093ff07510f46241842e8243048446f43cb82fe372486091dc872b041c3d2438b88f24c421c2c1bf00ae06f20e0c05d00b207021b3c11103450d9602b80a886c3012407181ad261606321aec49b0dd10cd68b5875886330c647f18fc504ba3b9218ccec31da209ac7d64313a7ae4bb408b934d06490a6630786a105310ae638584f0855f0f7c9f0428b8516335c39a87372436346415587351a820d1c66442aba7ae4bb417a8c33054f41dc931428b8e6a1ccc39b8d291b8236b413ec5c70e21097e01a802302850946128812d02622c5a128cb3b02563312127cc6b18ba126c616423d9b4208f42ad855d1b19092e241844d086509165268ade80ef01dc7908f1305123c7211ecda1047a36d2120c4af20a108f66d085591b29083e1078ad7157a152c565423b83ba52e211cc1dd2159084617a8d06841f083cae58ab2841f155c557420199e61a2467b41eb876e31f20c8c3bb0a021c944cb41898f4e04ea0acc34f187d053e085914c817f0d2464540bd8e4e1c7c18e40b788e6076443d408781ee01640559043220d01f607787ce80f315cc6be407780ee3f9c1488fb480ef0a5c1468fae80c703c490e400f80b6314a002c005261a3bac00280bd029e03040318e9f010e3bdc15195631de63bfc3318076800b0014031800f029e040403c8efd02b23bec06380b680f301f4773806308f611e403c400f801e00140ac8efb017601f4773814f01be032406380c100c63a7c04380ff26023bfc7758f0708de02fc0bb8efd1dde0e3c77b867d060e5674782865d07c2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4f621d6c3ad13851efe2aa854d1569195e3a382b70cad0eb65da89e71b6e1cd44ea85a320722b6c677902f13ca22e46d288610ad617cc2fd85ad095e36041d68dc322aa375a1d6c56b0f7e0eb469949e78e8e275481c8695173a1cd46d789e72542292c2b58ba5172642945b942b985720cf24f3c5a304fe17d42e583b08f7f15ac39784d713ce1efc0a08714952b0bd49eb8c33064927a61268d0c93ab27544f48cee8bfb40e439785a709aa56a443283bd075a04fc38485fc93d30d4c63149e78e5e135c3df911f077a0edc1d687d3007127961a390a51a8e50746e149d593aa1a545bf834716e527865bf8345170d275600c89c2939f043c19049c786aa2dca4e1cb7306aa2d1434a8ae889bf137c47349bf8b4e48b24dec355040126c6195901891ab05c48b748c78d72231a2b2c56511a92686265922a92e70bd47d547db8fb652524b5c7430e224f0c91892ec92c309d4a5b488f90fa223ca9349578b3e170c2fa45d78bae037247ac8f50ec1247e48f8957087a10ec7914957a00a1104793491f9e52404c21f9006920f172c4838376909f573442786fa923b174c3b1490785b2241a06ac0d50e864f5c38883130b96068a485c7690ebd241e255876912c113362f9827f0b96133206ac5c301a902b607b80ac8037006c48f490180362c5247ec01b1529138e00d84e2847b006c11e47bd80361ef247bc01b11f91dee00d877a8a2f006c28b48e780362fb2287c01b0a1d238600d90f2801f006c00748d9803626fa058c01b0161233e00d90b6910b006c61847cf80364ac23b9c01b29dd1da600d8d8a8b9b006c2e6471580362d6a25bc01b096d1c2600d8c188df7006c84146878036462a269c01b09a5194e00d8d008bfb006cac7458f80364e2a2a9c01b21d9151e00d92788a83006c94244cd803646a2255c01b2101037600d80dc8763006c2554039803600e219ac01b20510c2e3a18711283a57cc3af42fd91262222168c01b0b46170c26687cf096d0ae6619831e851f0e843b987090e16221431041e58ab6079213cc2230d0e42f2118cddd0ebd08be1a3820083fb00cc96b41e5aa9e531a0cfc2fd028503563b087170e421d8c4d094bb033e06742cb858f066a52bc35c894881a7173c2a040d187621a5a04ec047052207f404e912304f1030e126871480f303fc8c94073821e05a2038cc2f02d100ae84a875e80530df41d2401b8036242c00d8353120d009ea528bf506b9006e00d807100560c2c46c832b1f3e238200dc07100560c2c01480d1004e006c0f2832b120205247cf8547215a01cc4b5834b11ee48d40dd407380560c2c0f280710656151c7cf89010bfa255c2ac813113aa0d1c4e390a50e660ae44e788b9299e194a038c37505a101be2a89070805300a4015830b12020792036c25b1bcd00a601581e50052034c061807100de009c00d806d0e92051447393c323aa0c944b9871d0b0e0b7a036c029004e006c0a2832b119e3cf44de402985a252b400d802702920c144f282d1038606a41b480c300de01b400d80292b3e08c448e80ab0d721d647068e2d1bca306c70d402b93ca12ec00d8029051e167c2d087690bda00ac1158ca90e3e1d82015c027051e279425d85a10b3e1da42b485ed0b46165c91a80d122d6006c01583c7005208bc013814501aa10bc039806f11ce24747998f4d1e963d447a78f3b000a3d4c2208078851f2794038806d003600a4147832b04562cdc2a986a50df62474723875892e701c403689c312e63aa412d8eaa92e709741338f56851f12ec039806d0056009c00d8029045626c40a1897313c20a3c207856b11ce567c48e91cd1c1a50c24f0c01b004e050c014822b0d4a1bec48e923d11ce38343ac49738036009c4d88143005208ac4b986a5123a270c58888e6936301c4037802700362c440a489e11361279606980c305be0ddc16849e382ee05c46ef49e18e3a1c5c19249c380e201b47a18ea704c23d1a4dec35511b126c6061801b24be50c4055497380da01cc25d840f051e00ac00d919b25b64732495c599259d24a623883cc924f15bc0c6428f80e601b414749138d8208023b8d0c50f611da6039806d08261a943b8467b839a07ca168c2d1069a0d3c49542e189f22a8a168c9e912e60b844f18913124e22fc445834713860b44a0d89b085a30b444f3867d13c90b8633d82d10ed2034c061807100da244c1708bee8cf70b4406980c3003600a4350891305c208c43b4855380e201b42ba42d185a219ec4f142d18ed201cc03882d11252154c7dc8fa90ca23f022a9c5530d4a27844894929803600a459585538c8624a43b482d100e601c44de42d185a226c42a9897285a327a43b480c300e2244c917823f0d4a0b449ef93e68ed325cc2a983268dd31b0437446098c121da2588c59f252d2bee57d8b1117b12dde929811725e2076cad24aff95fe0d545ef4b718e560ce48104b598c26081431d450f8a1e494248ac55717a123ae4758914831750cc0c54b558ea61bfa5a4c34717f92cfe0dd801921592cee220804906fa144c6cd83a6965b084419d90ac96571a941184a038bc6280a337c6950cdd2c8e23f83d2962b1d242a18ecf0e5208f2582cb8d1b121a446c14b01858e0b3463540a188de10f424f912501412bde0468089011e3c6a579c59f0a0921d61be8af2847b21d4612420f847a) (ReplayFast.packedGroup 6 0x1d8406d89f88187064c1cf80bd1d76535433a811b07761d0c81c868118b2214c5c3805d2ada1ca45f980c28ceb046c1dd868118b619d208dc3bb20721a0428b811b2c050ece1d98da891071d0c45446d991064f82316ca990289030e30787430c6e1d843af86d90bb603140ef84c324c64c5c52740bd817a0e7c061862d20723164858822b0e12081458ac74313f21c42316c39f0e861a04011806100a647143168761244217c4207462d873e15b205ec0c3073e1d0c0c9872d2072183c31687610b8602f462c90b109ce221205ec7430c5a1d842e189171b5e064c30780c3017a1a04010801f00c20a0c31c8b2d0eae07049eb8b5a8c5b030c05e839f0ada18b4522d03910a71d0c3b08c59216208ac384824d13f118b60c9860f073e1d0c340801f00c2014c6d4875f0db21054208933d09860ddc98b80c510a50c4e02c805d0385030e05e80c30d02064c1cf87430e5a40e433a83bf075e1c24189862d115300ac4f280d700e10c4e0c980bd01861a0433a83bf207218ec3e78613075e1c243a193c3062600ac15e8ddd018e0adc82a858116bd19d63a1863d0e4e00ac3af82b7057a0c741bb832e8187064c396860f20720a643408c5b075e221438494130eae02f41cf87431b5e1d8406184e7148a00cc08f81bd05064f5c4548b5e81871d0c81c868111fa16249eb80c2823740e485487430e5a4f0c36a839117121a043b08b150236077c9d184ad170a1b3a05ec193073e19d405e811b8e5a1d0c31886812072145c3958b8921521d8458a811b28b92c5699f8324817b064c35b93c30daa2e2481c90a90d025014393861316562c5405e4b85a9ba103a05ec0bd280919d65c49039032642a435b86810cea1c9c3098b2b129e02f458acb890e861b8c38880dd1517077c19240bd865e02f24f2c74300562e2c3af439fa436064c58a83b920720efc1d7870913ca2e143a186810e222e3c01585370a4e031c545839e971f1d0c928802b17170af41924b15a43627945c281930d021d0c38892510056031c15e8b8b162a0c9429b85272396104258ac6810e521c9c17b82f91b5242c475a8a8b162a148c20a4b8ba4a21d0c01582bd0e2218f4894872715162e2c29b8527081527965c28743032640e43408fcb0fc22e2428b80dd095a1b8c36780fb13ca0efc899872d20721a040b187cf29e614cc290841293cb1a044cb9603082a103c308852b13c92e163a181930e5a40e4340860f215253541ef921b17d251c49f086d9049a163c62d9385149e42c43ab94fd098603e4562913b170a031459f8af497171d0c1924b898dae4f0a5c3c60f0d02316c85885fc970b173c92a4b8386a62bfa589cbdb06920d5c647801916252bf61a9834706aa301400c8afc940328046cf855d15752e0665a8201083a337a5bfc353068e2bfc00c8c0696f3045455140db8d02081485880db04a52dbe06b80c505bd036e06d8a8b246d2db607f82de96bf0cec56d4a8b818e036c26149e79516279a5adcadb11531a544544a4f949e18f22fec72d20721a0431c87570bf92b1699e83768b8b17142fb43c5803e0f1456283b58d020ed439690390c721c9438f85fc969b04fc88f4b2b84a6305cac14b158e5a40e4340820b0faa163c20740bd8c26094c05e4ae9aafe1bfa4fad4b500b22d4423149e5a0721a044f2940500c21c244fa832493cb1adc39389e4958b40e434086410c760f143e74ab79dba3d8c0be8fa087830f0497091d093eb1adc5ac822a93cb184c1928c17268e1c021a1c74325da41dc1a149178e86192a3dfc7bf122e363a4f0c9e11b22155455b49e18ab615345624883a23210421d6c4870dfd064e0c989e5075a40e43408b4d09761d0c38893c32436220c97f85ad0b96170c35f80dd138e27844fa8b6d0d1a555a4f0c6850d262ba45c58bbd174e18049b548c5962a278434688c4962b1a143498b8093eb35cc3468b868e0b00dca5e4193962a4f5c97689e5075a40e45a684bb0e0a27d43fc8193092a1bea382c681097623e4a8a87050eae0b5c16c82831656008401b9055162217dc1e39221081d2d3658a801913eb27944fa8afa968b007c0554b2b8d0254543ab84bb235d27d6342869313ea0d545b74b1593ca2bb656d86930d1a317c6764ae98d0a2e7a0cac59d032a4e4a2e8c4dd0ba12b6e56d834706a62d3256dcb5f06922d2a56ac2f50032085a061c61701850a9e17a8217a7ae4bb4a6882a6818709340619041042d2b2639784d70e55293e88c840e895b12b425f80dc93cf2e3c2a88b9093cb42a41d6477b8ea61c1a2a0c5410bf513fe2d387250ef613fa15cc2f50571271e35c88c701ee10a247cc6b9215517f63de850289df13bc5398555197113be2a6855b14e90eb65da83ad243613ba1d6c4ef075a1a4c34788f9172e17f44e348f9875a1a3c34988f9138f271c57648f9875a1a4c3478a4f17622dcc1a38b8325da50741398ba9178623e44248891292e549a277cbb5075a1a3c2778693207227945cb859f0ad636bc38885cb076217ea4f2c3ad0d261a3c5d08a4f29362dca277c4ef176927563888495278516f624a82b701b913be1d686930d1e2ec45d08b730d261a3c2a887350e9e22e444987471786180427785bc9387270c6d9855515a9270e2ae855115910eb64ea921b075924060b1890086870bd438883250b9630cc0b483430066)) (q (ReplayFast.packedGroup 6 0x56463942f3821205642aa855d05de169c179929307390bce08485a702b215542ae82ef05e634ac2aa839d869a31d2179cd2d1a360e8cad484a91a5d0bbe682921b1a11056617781590a360bca0acc2ef02b20424179839d243600641a28a92873b0564268810885e70bcc177c1090ab6576c0acc1590cd60bca0acc1090aaa1574177843502b2167c94981090aaa10d41a6834f17a505660ac83bb11360e7221ac2ef021215742aa84350b3e4a4c4c244359522169c25e42ef92c234ac084854912c215544c4843503520ca41cc82ee931304242ae85550322327c39b874d117221fc4c285650736428481e498599360d4c60748a98d4a13c23b6ca970aae2a6a21ac34d150d0e761a8950085e329cc2ab8a7885df1cdc0c8834d05de33341768a8485df1cdc0c8874d11722184454834d199a32b44c289890c022a14991903b0e260bc4177839b009a0e749278d330eda136466487bb086a107481a93091f092a469498d60950b1d3445c8601264622bc1cd8b7e92ab227c54f483380ba519a084c10904020d34084908c8cdf0d4c100432d950a0d345354109821225545488c6e82132bd4084832d0cd70d3c335432d82120bce52b835314dd04265c1810903221cdc3a588bf11160cb4179883305ba2b0c33e866f069a1a84ab04953858e311a179c96105e62e0c08481910e6e1d2c45f888b065a0b74a878953170e19f45e68ca305921a847fc4b8785e625845b089538e6e0d4c606949b214a14a4607895318212e161648c0e85e7042419682f312c22b0c41982cd05ba15ac7fb483382121cf2179c10917060cb44b0950f0b4e2b0c17982dd179a4a4c41982c91936125c0aa87f91e6e3dfa179cb830b4e0cb44b0835325260bcc6074b8395e22bd25bfc4c5249d146e1a68b7e82132bd428d8108968f524c506870289a70984269410982122d1ca92834d168d04260c887370e9622e443f9361168e04241a8945a96ff0d445184b4783221cdc3a588b910fe4a749b08abba8823b2c1108bcc94930d445a349a39346094455d45d78bb2175a472c0e111c925864b08af48b8b165c2e24657856a195a147c557051d03ce0798a488f2f03843cb4b3188e62cc2581c0f116052bfe0788afe8b7703a42dd4b798d42307a282c6a50a090abe35082ae82370d2408d44f789ee2de23e9c0350fa50ece30883b282a7019c0a94b5b80d6478a5a9c06521c11ff603287fc87bb01041ee498d854a26325a6c0d71b2d239602488e48ecb00fc6904395856a1d920c0c18107292d2607794ca80c707340314b31839a4722123c25d048d2c0e238920295ff07348d847a583021e9228bc6a50a2d1dceae6877295e3042481e4a9186a62f92084c1090a5112f625e8b30951f2a3c2a6855b15212a3e54785551a7d2bb602f83c691cf44dc26e88e695cf15242fd820e95672acc6a8419195fe0642572c34906a6324a0c8c1910e7a1a54561cb532bd1289e3ab872b153240c2503ca0717a20d246434a0786a62d22179c56b11520bca4fcc01916fe19d24f9c01901b50bee54e834d14f5085617d8214832b03140ca493f855e24fc60f49e19456267451348c7876240cc36d84e6918b1fe41fb85f2915305ac50a84db28e9214e39f92a0909b231c4268af087831aec1e0484d86922c0a3dfc3552a211d3e2ab854d19951bce6ce83768d93334c2aa8a8087630f842e58daf07611ab62cf83a28d1b159c96245058776580a269c2a1140d0f161de805d0a0906763428ac2832342a40ce8b1103220f1457242d1818a320c1bb81dd05a1113e3f0850f018a134a0c8caf5033a2c44854819d10a61cbc34086b712360eec0c8894f0e4e1c7cb0185670ebe0e44364902485a31bcc3b1419d85a21adc0ce872d0f962bfc57a419d85a2113c0ce851b8e5a2bb2227caf5033b0b4439686b715ce40e434082d10d6e253c371872d05b627e4abb87590b5606742c187690ec50b6e35b84b109e20ee434c919b220e184422742d1a15222a4346921b09762d2c16d88c513c22d3481c82d1017a220c3df80bd0e9e22e445b8d6b11262134356834f13e62fc45308c6118821f9c28d46ad953a355c6b18d0b1a9a35d42e0851b82aa181c20e851b0c8a1ab25a6d5571ae5278634289e102110b6e5a5868105b52d2e81c89070ff11a3685488a900321a3257fc0bd2959214e854885291071ccc44143c58d6e40e42d3891b07760f143928b4d0f9d2bb635b89b90a512b9e4dc89f891ff132447f4ae580322bb2450d4f7088e1042429cafb0d0a214a0c8c68112360eec0c886131142580a527d52d198127e6854868d95b61a344294961803214a2432c86506920d1c5e4486597c60d4c63643a38e8a0f7c2b384d507462192453c5d109ba229ca0544d187860d3c26840db81b632341a48bd88a532fec2948ce7179923e602e8038918f0d5c1a58bca855f1d1415748a991522bec3498ae506aa2d2a454c35315f60d5c57346c385da258216dc8f90dae231c25a82db0d861b6c4e348838e6a1cdc68f485395fa2c4a33acbdf0bfb0d2464943b581f2541a1cfc1470009064e57f8b8306ae2c5a08dc35706a62c0a06dc34706a6300a061c10f28b902f60c9839f017a030c33a811b07761d0c3968c592162036c31788830e5217f206dc67518b2046c1dd87430e5a1a0494a8c770c720ed439285a51bb6) (q (ReplayFast.packedGroup 6 0x27549e18711109e0c140f481a906d2410449b86fb1f960b440ee81df23e20ddc107856d0dee3e3c5fb8f97203e3fbc08582a9228d085e0f4819101aa085c35f86d100320a3c176888310ca2b6c3a68afd117e0804589888b0e750bb600c89370656113a10bc077032203540f48216851f01dc0c880d503d227ca10bc019126e25f4854875f24a21d8c38b87310b5a085c4f98adb15fa0804300862517962f245e78bd317aa0bb44624217832a167448e41e9832203549ae81e913aa245c37d41e9832203549ae821726ba1b4448386f30ff107960e285da81ab213403b89d3295a035438885ad27861d0c97693d704e648c439781e5051e0894475945b044607a4520428f8e5e051c35f888f147638320f2c28f0f7e290c5b181e516c91efe3df895f298d0356a5680d51099061e0c38c9281ab251c06a4afd8446447457e428f97ae2f3c1478bd0842f1d8c2e485cb095625f206ac2f5042e035254dc60726d5289e6fb8e7b04ce394a3dfc87f0f7d274e03b8afa8897274c347844a93a72d5c34a8c628f7f4e0c1ab87bf07422c1a4d0d1a1079924564758221044624524bec32b06e525561a984ee91cf0bd4ada92f680ef01dc463c32f168615064be8528863f058c18f44b78b46150425b40a181ce0282462c41d13410a9e2d6945480ef2d0c03b82a7161e0a6449288c500321d5c1d783bb0e8e183c3969371110a1c2427b8a27037a25542c788e71536093419248c5924a1d5c58783af07760a64307872d26ba231444285c7118d0a9e15389d296ef343c88593c293a701dc5a183770e864f0c4ea82b722162e4c35b86a519521b8c54f8ceb16561c9c9a28325254a25ba2d5d0390a1d01de03b83bb161e0a9e2828b21168501de1538b4303221cb44e985490b56183ca7f8b0f0d421d1c9c48b77041e24f415783df13aa275c56284131e1201da2d5c9d3054e2d0c1078b830b56567c590c9d5170e4f0a4e9cb430e5a274c5a18191278627545908b87a2160dda590c9d50e221d0c35b86a519521b8c5908ceb17121c9c5958283064a2e1c29381df2745274e30789d2854f0ddc5a18b95278627544a382b70dba0a9c4264b9596861adc3528ca92a2a41fc976884c972700641a1d21b06852cb62d38141038504fe2d381bf038604fc5964b45968a4ea25c8c347171f0d4c52a4b8b8b464e4a5c3c1471fde3f0c7978f71052229624e9cb77109b274c42646cb85ee1b2a5bbc74705ea4bb49eb82a720ee32945bb926294b7296ca2e831a9707173c388496587fa259247ac72111e90ec62e183b096ff0eec5874b43a95a04225a0cbcf0692321259ccbd50692322205fc0bf17ad2c863719277153d2c7e2ea8768963b2f541ab8b0c961f1a8462d4b0196022c3a4afca2f0ab61efe3df895e945f2c741aa8353145d2c76529835714612c061ab835517ad2ace0ee80dc953f1a94b014a9b80e230cca2e80d90862164a544c1bd038601644aa4a5d94ba2a222accbb314a215645cc46878d0e11aa54bc75f0ec2147433445318e8614c419249cb8cbe272a549c6b70d4a469a548c1910ea12a1e062923a950b2bbc5c6809b16b924762558587123929765808d7b160229724d7cd831b8a10746ec488f911e4d82254c741135e173c25445d78bae1d821d8d35d0ff20ec43794a5f80b20b8a17ec41d05f929761648c1c946f30ec624854b18b905662b5815885fb4e3417e867c93cf28dc52f8555187d253e4f38bb31746152c5cc42db8d6e1a944a782da94930b243594a19905a4ca2466c1c3119a06f2453c4dd29e516462c88dd8895353dc4534259895209624ebd0410ebd14c62988760937b56e40d249898baa30d24c2c9871e891ba63748a5d29110cb61968460919b016c4aa476d81ae1db2439c8cd10e63ac24b2c3f90bf516466a4827518c9138e9bf84e30b2125560e180ab018a42b247ec023006e025c47e84329193259413a89d68ba31a0c57145cd91922b8a216c5d1085a17324a0cee11f4a05dc7c5493f8a660c82127c291049d2336466817d02ee3ce226fccbf09be00e244fd3691ed63da2439c8731d7110b621680dc8eeb3f5c0bd8f7c8c8b19143238649202119167e886451fb91db6141833a8e9f038c86746ef9f523c541488fc680f70b548ae807a8d5b4e3c9b04621807e00f400245eb81d207da2e0c6bb247d15de5c6841d1755146e1d885fa89ff40447ee86492039134627f9572897b1db42ae855b1aa912a615e875e81a713743a080d286bb126c1ae85eb294a1bbc50c82a5039a434221ac4d50d2d0e8e350893e83171324849912f2bf210742bb804b020e074c0c58138873b4a6c3b142318e4608c21a8c74f1972154465e432d96a21032179c5c115650bbe300862112821dd20acc59f26f504260ac895502b204242ad832d05de35641a88b3885df0cb417781090aba0564179839d0aca0e6c2cf86ad252629249cf835116850e764de8b4085e705646b786ad0b3e15946bb929307360bca196c1590212156c85782ef021215740ac8201069a04242a485a709aa13f41cd81591ade1ab49498d7705e74e7c6ba42ef821215540ac889f1ac90566177815906590bbe0ac81090ab60bbc1798d0306a22c72179c2ef021215742aa815905e60e74695835116410e762aa8351163d0bce6828d2b1a110bbe084855d0ab615540ac82ef05e6) (ReplayFast.packedGroup 6 0x3fc7e480c5106612cc7e888a3087222841fc8fcf0fca3f645d991b90f2e2eba5d9c1a9035a3e44088944497633c3c7c848a3914603941468baf9f524a6c7e344b3871e078c7ee84b3147120ce3c0878d01fa3b3407c8f1501fe3f247e98baf1fa20fb41f18bef1f9e10fc93090b301ca0a3430d8fa910663f1a5d7c77f01fa3b3403280f91e2a02247cc80ff1f9211dc5d248259f322e9c1f58824974f072c7e648259fa21e143e3877f0f5a0b3c07e8ecd00ca3e6407c8f1501fe3f2406f882508ee23dc7e98ba70a0e149c7be87b102b63e440818f0f03522eae8d28fcc974f17c411d8fcd1f220dac90f48258efe02245d2448180e63df2167c0fd1d9a019407c8f15007a02247cc80ff1f9203140c1867302fa3f5c7ac80730a56149c47b8ba701be01fc201882483c703f476680f91e2a00f47cc80df03c63f5c2408fd9059e45645d4c67302fa149c0618f58859f2ea47e8847f09023f6407f8fc9054a03f4766806501f23c540448f9901be1dfc167887b038e3e425d4c1e307d63f5a240c1e31fae2ea47e780ff1f9203f4766806501f23c547cc8481039a4eec3c1926508063f6a328cecd1f321fcc339817d1eb201cc283852b0ca23f420f1c0ff1f920a9407e8ecd00ca03e478a803d01123e6406f94170efe078c7ec8481039a21ea0f1c0df01fe03f407c8f151f322ea47e78ecd007a505c0f187810f1a3f2406382cf1f2206b43cb92991f8d0b3e3bf80ff1f9203f4766806501f23c540448f99174a11fc23d8fd11fa612cc9da41e38f0e1fc43c0878d0f063f241528ecd00ca15d47d48dc701ca46e414b8f59087e06a40d682cf1fa63e440f1811127763c3c2408fd8975303fc7e480fd1d9a019407c8f15007a02247cc83e31fa211fc1fb8fd7282e2e9e3bf8ba596923f325d0c0731eb12e7e7868f5897373e64766867302fa43247ac4b97906e1f0407585e503ee0b349ea4b959c2e1d623edc2c904421f6a355c6ab13121bea5c9c4c50b2a15c255cc9a30256119451e8ab897171c248ad4359821235e469b83591a952e16168836096fb33d41a98c6696e703a48ef4b65968604aa592c65f057a4cfa09acb25026a345a4c2cd4f196d17be027845d0bdd25162c589de87170dfc21f838b128a027a425c84b13092d8e363842489431b842504651a4020f4c80586511f9d2d5e05884950bed2d167e08ffb052e3cb259dc22d1cae2c4e6e98b13177e55ec5f04b1d8ada1032589cbbb177e319257ed51b28ed2be634a8a488c4318848ac48d98e56082c08e88d8872f0e5c218812929512bb6a7b89970d4a1844a7e840e95d301ac047847722052b760e181bf022230aa48ec91d1d96328410f8c14957714ac0b54541aaea2d0c30d822d01aa0cbc2a04aa18122025c2334a6795d2103a52bc22d0e5a1adc3e5801918f518fe35d863e947708845be49fd8ad607aa29ac1910e9914be29a852f04150ed602c83b508ba4fba4fcc441209e144a4fac46f087643e24f9c53725e1279e289881b0f1a49241108b3a939f1eb440c851508fa3b14a1e49218086456460580e91f3507f60fe820a889305ac0b6801f018a4152113c449044d0b1e4e782c714ad1f466278f3112421f440bf8eb292433cc44908ea4858f0b341638a6693a7274c16682c91819274e61c82c71ab5273e16482c71541254e4a98b851acd1db63b69372938f1aec81b4953859a254a4cac06500d63b6a4c3c25f02861c244e7496f81fe428a4b5cadd14d122c6458867e8f3b12543ce48f79fa211f47ec48c9919228b234cc3bf075e1a642c748a98c220c7e3a48709063e00e234cc16305f223dc12942f98e920be20cbc2af049a1a841ef872d032e527c480858e87671a9439684b129aa0ee4454869907663164392871f0f9e1f544fa495f8c0e4a3a374c74b117e1de4374463989ae1cbcab69596847b18e431d8061047925563a3831c927b088c4fe484b800a261c14b8f5a844b0894520822314a50ae690d82b885f30be4693461980e218640b443bd82820ef488f442d828210b2279c84b09e524c63328be106923252332c3530cc9131e263873926e90896112951c85731d0c15c491d8c362aea462cd9b0051112e5b983530895222e25990a28cef19fc1f886768e2b034438a442b8ba610aa12dcfc31fc2096c7fe4883927a0d4c178c2f10ab6157465e4865821e32c21aec8c110f222fc3bc88b910624a441ae484f97162d1485647bf845a035239dc99527351bce40691648db32c741aa8af916391b4601a81a28d97035457a44f3874213ca334c779126119564f383532bc910b602a892a878725541e140bf980202fa018c0310859138e2ce84e28463084c11844d98c2e1b2a068c4d901a112e625c89c6899b1a8436c444f81e2542a1b0c6d50df50bb64fc8192851f25ac9eb42178e862a520f4d35d0999047e0e38360810f338c04340d580ee064406a81e9295a0ddc17693c3056e0b04388819105be1af45b78b9301fe03dc07d91f1042e4ea4543844f023e538c576828f10ed047e0e18b3f037625bc3aa82f9023e19a4931444f8d7e197432a844f03862cfc3aa8be8889f538c576840d0a921d4445f87790dd627e210bd1f127862e0c4a393ef042e15b4107865f1d390bb6a5693c306ee27540f4910a851f148c207421797061f4c9f7871d162907a60c880d5042e)))) (q (q (ReplayFast.packedGroup 6 0x2e400880f501ee3b347e480e5023e3f3c152882f04690a9600880b901ea3e64072811f1f9e03dc7e487870fe20a941fe8bef0ca3232c7e644a18a0e149c2dd8f7c8723141c47842a5802202e407a80e5023e3f3c07b8fc903c63f54373823587fa3f6a08fc0f71f9203d476681e31faa3f4423880df0192031c021925d22b2190c3bf87891082047c36f86e50dba3f7208fc1e31faa206440485071f3203dc7e4847100d6037c4f584a31fa6177411d8f9101162e92072cf9917523b3205cc01103c63f541f285231f9e0fc47ed80b91e2a03d407b8ecd17de3f2493286e70f0e0db44368fd316a2190c0c8869a8173396c064801107e23f6c1f28fcf0a46078c7ea80df088202e47e480fb1f323b3407281571fba047c3ad839082af11d4250411f9f9e078c7ea844101323f6c00880df018a396c921866d27e63f4c231846f093e1774543856f0b12064418e8f911afe3ddc688811f02ae3df2072cf99107620e43c1878d12322e7a05cc1e301320b041f981008023078c7ea8fd90022178c7cc40119fb202e47e880111e2a3e64044806b03c63f5423980df039a03942278063220620dc0b7849f1d9a110407d8fcf1f921b9c2008fda81cb02dc76680fb01c902de05b81e31faa11cc06f816f1076127c21c843d08823f4c7e78389147105be01e807503c63f5406290ff0f061fcca0b867302fa3f5c7ac810f00e6141c40480f385c23f3a05bc06b03c63f5423980df1fba02dc7e480fb1f323b340798fd3070210f424f8a03107620e40b7882716c503ce7ee80b71f9203ec7668f9900d6078c7ea80c501e608d487a883b106e1e0c43487f3166219cc0be8507174108d605b8fc91f32073407d8ecd03c63f5423980df01921b144fc8fcf02de20ec435849f0b7210e42b793c482df031487f878316464c143f985071efa05f45d040f39d9a00f47cc81cd1fba02240f18fd508e6037c062844f00c6440c370877f21fe3f6ca0b8fd707fa194205bc08900d6078c7ea80df054a02dc079401181723f440358fd903c63f5407b8fc91f3200447e9808f02de3f7415286e5089d05be7e983811f3203dc7e480f51d9a01ac0f18fd51fb21afc11a816f1f9d08d6239804313ea10ec9e6883b1072280c42382671026209c14f83a7111e20720b7cfd30702023c7cc81cd01ee3f2403581e31faa11cc06f816f1f8e0a7c4b3844f21fe1b9c1e68fdb0a1208d20b7cfd301ee03d476681e31faa031c0b792990f2f3b342ba94351f5105be0f18fd508e6037c06480c70efe1e2440c8841230a128c32186df0db9004607b8fc903c63f5423980df00221dfc3c48819108205bc24f80f306f610e432dca391fb900467cc81cd01ee3f2403581e31faa11cc06f80c91cb6004424f84a327f603cc21c86df1fb63f7432d8fc712ce1e5c87f816e8cb74e9451c926d0cb623f23cbcf9901ea3b34004837d282e3f3c11ac3fd1fad05be0f18fd501ee3f240798fdd08e6037c24f8439274a128c36f8f99039a03d476680c9018a396c1e688a50a0e14543218f7d24da3f1c41f885b0b7215bc625842f0e5600d43a1816e80233e6407a8ecd00d6078c7ea847301be20ec41b90ff046a018c3cb8a1f002219cc7c883cd10e3141c619423581ee03964768fc88173078c7ea8fd908e621c45028fd3071e02e478a80f501ee3b347e482a5053e075c7ee8fc7107628e43c1845125363f3c2ba823481733f644388a051fa6078c7ea847301721e3c3ca87831082075c7e480fb1f323b343f9891902fa3d6205ccfd910e228147e9838f018202e476680fb1f923e64152829f1fba3f1c51c84391b0e0394786859b1f523d64893820711f102e605c80df1f3228847ac817d03622eae8fa87f2944328147e980b903c63f5423980df12321dfc3c488691082127c21c85450ade16e248ccf99007a01d406289190fe528160f18fd508e6031429d883b10721e0c3c688ed1f9203dc07d8f151f323b3421e8f0d007a1fcc7ac8919a82e19cc7eb852b00e523b61518fcc91470fa4766453b83c63f5406f849f087a10ec78a8fcf01ee14ec7e4487183c63f547ec8473010a3c5407a80f71d9a3f2443893fb03ae3f6c7e983e713ea3f3a438cecd00ca3e640f18fd508e6037c41b8797143e060c3398f911e163f5a0ebc1e31faa037c24f843903ad1e5e032883b106e1e0c031800322b1075e2a281e31faa396c07993fb1fba3f6c32e93a5114e2d42042c1e31faa3f6423980df011202147be806703ae21ec3d0883710e2127c21c8441087a3f3c7e985450ade16dc28583e51fad02160428f988a774fec224c3e71fb50c7e1f38fce816f20dc05b8fcc810b02240f18fd51fb211cc0428507063e018c0328ecd03c60fcc1fa85f908923f6c05e8a20863f078c7ea80df0efe20dc24f84411f9e0f947eb83e91d9a00f49fc40859fb2073404481e31faa11cc06f808510f656fc41b856f093e10e421e8796810b078c0608e5b00ca3b3407d83f507e602147eb85f911da2464502817f1baa0f5c29d85331eb2082c18f8c9c9143019c7be48339eb220965d98fd28f2f15147e942cf8362434c5bd41e381be03e407e8f151d9a00f416791591f322e9c3c287c7059e3e6407c8f1501fe3f2406f81e31eb206c45d544b386d63f320f1c8251fae1e043c6877f10320b3c0f18fdd01fa3b3407c8f151f32) (q (ReplayFast.packedGroup 6 0x12cc7e4400f8352001c7e780091f322e9c39387230e52078c7ea80df018e396c0078ecd0206019449092190f063c5407b811f014a3f245b893b51f8e3f4c2378966801f06a40038fcf0012000c7cc8ba70e4e1c8c0f18fd501be031472d80fb01ea3f2478a8049088231fc00887910f261f1c3f88fcd06d60a8c0fa82d3093201c445087cc800f003c766815f001e3b3407a8f1501f63f240048f99174e078c7ea80df018a179402d81a9035a0b3c7c88fd30022271423780a106620ce40008007110e3f1a02dc05b001e3b3407a8f151f322e9c0f18fd51b921f244208061029a0e1c1c48fd11fa610f4581406183c63f5402d8f99174e37243e1878d0bca003c76680f51e2a03ec7e480df23fa027c0308179887a0e247e9414d81ea3c5400487230e52030472d8047008a3ea47ac81130fa9016e7cc800300121c9c39180c51cb605e40388f7c801f3e6400481e31faa031403a8103029a3df40e4805b1fae17940eb8fd107ce01543c287890f8e21048e081a9054a3f4c1678f1501ee003c2288bef04121b2c52842cf83621202152c1e31faa11bc29d41d78a1a16ea007c0090192003c9e38113023a15bc7ac818f8a3e3e4202dcf99029a3df40e480750206019400481e31faa037c1f28fd108e2063c07b805b1f920a943c189671f8e084c0eb808f01163f4c7c8811d001d075e0eb8fcc854b01d400481e31faa1e5c02a820925f5075e03a8f9907ca3f440c780f71f92078c7ea8471020601945a4877f07fa01520a6c00300120464a2e4103800600243938723018a396c038867280c3002406380c1052e0a347d48fc7041201843298280810715bc0eb401180121c9c3918729018e396c1468102800700240f18fd50a0e00447e7800301063b34605877f0f0a1e2440c87ad0f8e21044048fd10a4614dc7eb8f7d0f623f347c881d5023a05347cc41d79e223f4a0a6c5e5238227d40d48f0f1fa5020e00180111f9e141c0f18fd501be03ec07a80831f923c547cc8fd10112110429185371fae3df42f2806703920b3c4c68f591fba01440a6878f0f2243bc42c87c70f62157c2d88f9109d206a4a50414d80121c8c0f18fd51cb631fc92481a9035a0a347c88fc724620532001c0031f32020c7e885230a6e3f5c0bc8f7c810700447e780f51e2a01240f18fd50882141c404881b104e1e34152400380223f3c0f18fd51d9a020c7e884710ce6149c7eb92b71f9a000c78a40838a4614dc3ba40118a0e078c7ea8011017611c42378fd11fa60f9c1f285371fae3df41f48ecd0eea020c7cc410396e23f1a041cecd03c63f542f280550efe1e143d687c7115a1ec48e08103155e3e4202acecd0fe6458c78a80f717dd00467cc8fcd00223b3407d805506e2020c0afc3ff1fad020e0088ecd01f63f241b582a30396000c78a80890a0e00240f18fd5018a03042f2808302fe05e47ac8f7d0a6e43247e8870900d60dec4d040838112238c3a740118396000c78a80890a0e00240f18fd501be019401e80b91fae17940c18011282e1dfc3c287ad10f61f1c45e835f0f6647049988f9103523df419c92528007078c7ea80df01ea03dc7668fc91f320dac0e580b91fae020c008800303ad02e629184a11fa100462f281832322505a004c1e31faa00447e88471094a3c5405c8fd700123b347cc818301ee3f240af941722c6000c7e681d7830601940e58b49172d057e0f18fd5094a3c5405c8fd700123b347cc81830bca03dc7e480df0f0a1f1c0af8fcc802300447e780b91fae002476684a51e2a3e640c181e31faa03dc7e483e71fb62fbc373882f0f0e1fc4328401181723f5c0048ecd094a3c547cc818303c63f542f280f71f92004408f89210f0a1e243e3884113ea3f4c0eb80bb096617aa252c4a51f311bce2378fd28d37396c3ac44a580123b3401e80b91fae00440f18fd50bca505c0c187810f0a1e243c687c710821ecc7c884a51f9e1bcc21c843d0d351bce0f18fd501be0314786809f093e3d642378824894b002476680b91fae00f4a0b878910821e043c681e31faa179400880c5088231fc4fa8f0d106512065d98f58801302e47eb801103c63f5406f80c501ea3c547cc85e509023f3c2208009035206c40d68f591f222ecc1b38fd30ade11bc3798f10801303d478a81e31faa12047e7844100123f4405c8fd71f32179407d8fc901be31fc3ca8841094a1b9c1fa8fda8903002411ac3e91fa1002607a8f1501723f5c00881e31faa08d47e78009087210f450e8fd28013078c7ea84711f3203d478a80b91fae00440628b03107620e487f88270f1a3c347ac82a500120f34283850d09010a9607a8f151f323c347ac80df018a027c15281a9105306b42b7881d86ce3e4211acf9901ea3c540f18fd501be11040248b03107620e487f88130f1a23ec0148511013e3df42748f59035251aa05cc1e31faa02e47e8806b08e208d478a881d10523f3c2208fcd1f3203ec7e4808903c63f5406f82a3039645fc37384091fb520a61ff881d846a02e47e88011031e3e620dac5071011063e78a8ecd007a078c7ea847101be05bc25080e50f1e1eec3e28829107606d47e7818f093e1ecc21c843d0dcb3e4434dd00f1fa5063e0f18fd501be1774543856f054a10f47e9858b1f2206b40e381f1068a063a152c0df018a3c3404f8821106506d60da9218846b) (ReplayFast.packedGroup 6 0xffc7e78f911eb206ac8a58fd9080a0fcc7ea88f701e2178c02a90cb1e29001e0018ecd00022272001c07502fa060c3398f591fae043c0728fd90006001c2958abb02d230cc4aa80d91f22475c5a88fcf1fa60fac2b987af1fa9001e001807503063f5c0728fd902fa3d64339810f01d23f440048f91000e00c40a384e909f20c247e7804306fa050c12f80571e2a06b41c5865908823f4c21c83d11fa900c60d480d71fb2073408780e900621aa40b540319f9a3e4447b80651cb6141c290852d008e4d0ca944007801201d40c18fd701ca05f47ac8673021e05a40038f150ace32aa003cf9111ee3f447ec81cd01d206b401e810f02d2141c045806500020b847e792010716206c87f80071fa5002603a800302fa3d64339810f03b6059a003c78d220631fc14e88e11fa9000e03a81831fae03947ec81cd02fa3d64339810f01d201940008e5b0e521c8c39380031e2a022401e805b060a0bd417b8fcd05c23f3c0418fd111ee00240038f910126069c92981db18662ac401888e10a0e0a043de8fd50dde288a003cfd9039a03a40d680068013035c14e80712206141c87f9200800f06147e68fd900ca00241408fc7117a001a041c10f1cb614ac0b48c3301963e440d6838b1fa60e3c5a887bd0cee3ea46ee809d1f8d016e0018f1500ea060c7eb80e51fb207340be8f590ce6043c0748b9b1212285455d80d71f22141c7e888f7035a00260798f911f9a00f40448fd900ca00041c592011fa643fca5991031f8e0a8c1588fc91fba161416f40038e4e1c8c03a81831fae03947ec81cd02fa3d64339810f01d2019472d80570006076c7c88009142a2aec02d85670c59016e47b85071f9a035c0d4804704260a0a023cfd11f8e435ca598015289d00260ed8f9101163f3406b805701223f640e6810f060a0bd417b870902ca050c1bd81a909c60a047e388bd066e001c6a085731fa60e3c7e888f7269d001e19b808b0b662002001c05701221c9c39180e50ce6396c5cd807105ea0bdc5c585070a563f349d7837b1fa223dc7c8808b079a43fca5991031f8e0ac46ee8fdc8003030406280090e463e640008f1501ea3b3400381a9000605f45cd8f5900ae261a001c0011e2a03d476680f71f92000c7ec8f9903c63f5406f805b008e3f1a02dc065039a178c239808d053e20fc4b3844f0f8e1e0c0fb82cd22c5011e0008f1501ea3b3403280f71f92000c7ec8f99039a078c7ea85e308e6002439387230e52037c0638e5b16e23e447e6808b06d63e32003c0011e2a03dc7e480f51d9a000c7ec8f99039a078c7ea85e308e6037c00387c50f921f1c3c18841107e4fec7e38fdb008e248484291591f9e3ea401d9468808f00240008f1501ea3b3407b8fc903c63f540018fd908e63e640e680070f8e20fc7e38213018a031c5cd82f50501001e0008f1501ee3f240018fd91f32078c7ea84b315fd00060018fd91f32078c7ea85e308e6037c044805b093e20e441b883d0f1a1f1c0038aff013e0004023803d00c63ea476690671f920b0c051400781063d647cc8007018a06a40d6881c80b7078c7ea844100b63f3a041c1e31faa000c7ec8f990bc611cc06f8045036201547e7805b0fbe027a02dc00703c63f540648439087a4f147e940078ade001c02d8f9101063c54042c1ad1f31020e00180090ade016c1848f91000e06a47cc81ab1eb2044c969405b800e06a40f18fd500063f642398009018a04740d08fcd06720bd40ec8fc700b63c5407a80f71d9a3f247cc883f0bc60dac3e38b9b0bd5016e004800703523f3408e80c503420ce445e8fc700063f640ec81e31faa11cc06f805b1f9203ec7cc8ecd0bc6019404294b302de3f4202dc009000e06a408e80c503420ce47e3808d1f9a22f40018fd903b20b0414680831d9a3e640d8805b1eb1020e0f18fd500063f6423980090e4e1c8c39480df1cb601d4032803d2b0a04b43e685751fa6110446c8fce800f3e640038fcc80ab11043ef8c7e800f000c7ec81cd03c63f542f180071e2a002406f80c500aa07cc57f836b1f9203ec766867311be04640b48fd70a5602dc7e8405580063f640e681e31faa178c239877c802321a42dc400f80d63f42003c1e31faa000c7ec847301be03d407b8ecd1f923e6403285e3039a001c7e6836b05462bfc3e08869143e16dc4388f90800f078c7ea80031fb23e642f180f51d9a037c7be86730b621f143e08783139e248402a831f1fa1000e0f18fd51f322e9c0038fcf00063b34081892100861e043c6800f18fe0042007c11f1e2a3e640418f9103563d6402b80090226003c0a14083800e3f3c0f1800302063b34490877f101a003c0048fd5018a04740d18f0f0105047e0038fcf03c6000c0818ecd12421dfc406800f1f3200247ea80c5035a0b3c7c88fd3023a068c050c56f1e21000e0078f990012031407a8f15000606b40d88f911eb2271402dc051033d000e0f18fd501ea3c540038fcf18fe1e443e380fb1f92003c00480031f322e9c393872301be031472d8fcd06e20dac59781f100e2296c7be81551635003e0038fcf1f322e9c0f18fd501be06a40078f9100b603ec07a8fc91e2a4d5c024844118fe428c3c887c71f9a0dc41b582a313b207d483a85e508e23f5c030c3f31fa1016e0d480071f9e3e645d381e31faa3b340818043243200464a18f1501ee))) (q (ReplayFast.packedGroup 6 0xfb42038fd71fa23b34286804311e2208c3c494171f3102767be8fd302de3f3c7ed81191fae027402b805100ba3c54766811f9f522cdc30f90b2823305bc7e780b9000610141f58ecd1fa211dc08f810311e2254478a881f17de2cdc82f8119220d047e014811e842b121c021903900ce000c00080e9039240048ab877f0f6e21ec14e8fcd01ba0d6c0ee93091f21027604e850703c700a4107409d9efa3f4c0b78fcf0172000c04e83ef1fa223c440d881f0f1a417c3d88f9103c606a40db8f991e2a0124071942e83c7000c05c83ef1fa223c440f905f0f623e4401494a0813b3df47e9816f1f9e00a40018ecd0086078c109877f0f5a1ec404e42139d9a000c04087f317de2cdc8838f1483c705bc7e78043000606a44728f15036e3e647c88771282d05be05c800307ee0fec1f18fd71d9a3f440b78f7d0a1a111c7e9810311e23c5440f845920be04660db811882df00a495240b99faa02e47eb816f03c507d621e8f1482b720643d683cd002a056a0f1c00323c1075e0788003007a1fcc3c087850f1a1f1c04f93130f6610e437240a1892208ec0ee8fd30142176a0d0cecd000600043c181a081733f54000815f0172044a0bfc001087211041b28f148173000c0bf8fcf18161e143e38f9901e200a40d492191e2a06dc7c881c703e6178c7ec80b90ad905fe7cc817f01063df20bfc3e51fa20ffc766802902fd06863f991611e2a2fbc043cb3708be021a0bfc5bb023f141c2b641138052051a072cae91f020a7436290951fb90276a508f90805300a47eb80e51faa027408981a11f9e34cc0bf8fd10186047a0bfc00307ea3b346058789108205bc4fa8fd316a2151432e84391fba11d487c411f805206847e7809d1fae03947ea84e9000605fc7e883f51d9a047c605417f83423f3c0148fd701ca3f542748003101205fc40f41a1822602740148fd701ca3f5400183e71fa23e642f280c31581067e00187f30f0a1e243e38841033e14247ec8f990bca1ecc5818f91087a25147e9419f80061fcc08fc17f0f09044e04e80291fae03947ea84e90006141c0898fd1023e067c44d411f81ca00a404e81131fa248142838fd71faa13a4001800106ca3c5408f8fcf033f10047668dbb02ff20440b7855e823f202402484411189044e9028fd509d2000c00083f507ce3b347e78d331136010c605854506ca1e047e9891f0fea047a04ecfdb00523f5c0728fd50006044c0bf83bb013a05bc5688ad70d1e15044e140c38a1214347ec80c31ef9053621e814c813b00a4072811302fe0eec7ed8fd71faa000c04e88771f3217945688ad30d0a2b5a04ec02901ca044c04e817e833b2aa45568685155505fe7eb8fd500063f3c699840b0a8a3f4c21d8aa702df17947cc41139fb600a47eb80e51faa000c72d85a5240a0edc1e08fcf082a044c7d490671f921b9c7cc920923b1044e30f821512d500a60728fd509d2000427c84f51f9e159c08984390052057e8bc8ecc825b1a142e840298006396c076804318161e043c487f5108200a41d283ab1fa20dec1bf83f11fa63f6c04b8b5102ae187c7ee8fa9248a19b43de4113822613e47e780e51faa000c0008567154a11049c88f14822713e47e780e51faa13a4001812d1fa20df40af816b1d9a010c0898c0a82d700048bc415f89f23f3c00084411e2a015c1b28f99035206dc7c8815f20aa3b320afc1c701e2141c00180431816250c3bf87850f6e1f1c0f985e31fb2030c7be8345261104b627c8fcf07e23f6c096843b029b53dc7e9412d800606445564113a7ee1e02072c113025a3f4c0af814d1a663f5c7e780e5000605ac0b78f15087e2a9c2a88aac82df039402b92d882d72b1c55f415f9f9e0dfc27480030a0e56a40dc8f15009210fc1d2880f102e20643c488f10fe63f440aac3ef1d9905360898fcf025a3f4c1bf80e509d2000c20284031d9a3f6c1ee8fa91fa6000c72d8191155a2b8421f841d1e2a0ed4567412d81ca53f40968fd7080a3b3400184e902263f3c07280010906100c7ed83eb1fa20df41ee8fa900ba130c57691e8825b039408985491a66217a08ed45d1fb1044e22380e500020f8c7e88fd307020fe47ed84f91fae13ec27480030322044c261848709123f647ee850925ea23442b041139cb6044c378875882273f6c33c864501e706445be40e581ca04747e881131f9e0fbc76680f31f31047e1bf83a4823b03947eb84e900063e641db8fcf0d2e34cc1be84d5083e3f6425385db038a07740ef831b1f223df4085850d02b61ed442e8b430ac104663d88f908227115c91f41039b9a1fca072c43909d213e47e784051d9a03947cc40f5833a2b2a079cfd7087213a402194170f021fd41d2837f29ea3f4a072c0e90086000c1f591591fa21e043fa802881bf0a3414b8fc714ae3ea206bc1470286045427e40b78ad6051a051c1d11f99027600087988107043c170405b94021732003c0e7255e027a001cf990002000c76680071efa05c48bc8f58808f000482a400988821962003c0031d9a00040038fdb0812011a003c00700063b3402d8009080a3f5202dc0031d9a0004023cfd702fe22747ac400981e230cc28381db1e160ffc3268fd11f9e3f6447b88090bc643fc41d93fb21ea127c7e486e108763f743cf8fd2800f000c7668001000e3d640bf80091fad00c60008009a422) (q (ReplayFast.packedGroup 6 0x3f3c01485dd00061434900881f20be20443d885631f221b2c0889478810b02ac7eb8047000602147e880b71faa116478a80b91fa6030c766809d0205030e05b8054817302ac05b8fd507f63b3402384591e2a02147e8805f1fae000c3f9877f0f0a1eb43e38811017213a40a5810f02223df47c8850d0f6102e60558fd7008e00a42ee80031f06157c7be8509021e053c7ec40b7810a3f440238003000202dc41d878301863f4c05c8f150fe6057a05cc45106c902de0428fd1017203d40558fd708e2125c02f804700521774001816b1d9a03b405b80d1093e3c547e984390fe60f1c3c284130f8e204431a86cb0ac614247ec8945023103d6023891081a300a42ee80ed016e07d424f40c381563f5c87f809d11e102e67e880ab08e2011c01485dd000202e401a838901a23f4c93b8f1501ce10f40b7849f1d9a20ec06190ff072102e62748fd1008e000c00080b901863b3407a883b0f061fcc78a83b706c903d607680ab1fae11c401485dd016e127c78a8439033d030e2748fd101563f5c23880290bba000c061855f08020eec42a8fdb103203d41e940b989d23f440558fd708e2125c01485dd0006141c2af885510b2206441d88f11fa617e42df848d13be4f1c21c8f1501ce127a042c8a3010a0f8c7ea408581723c54042816f087205320b7c0030fe61e2442087850f8e038402380290bba127c239846f1fb23f4c0a7cf0f023304647c840b9808e000c22c8fd507d23b3407680b710761e0c84291611f52441c1f38bee810b011c01485dd0002021478a836508b2021c7ea40b7808e11647ea800106ca00a42ee80ed02a9021e001800107d20f9c7668fdb01da055441d878322c2021c4c54085821e3df40888f91005217741f483e707c63b347ed8fd5010a02e2055c029008e02da024c04700521774001817f181645cc87c40478052177400181a900923c5402b81b71f323e440e3814f1f9e02ac7ea80f103e61f143c18c0b008e3b32055c029095e012478a8057000202aa0a7c0491e2a0e340a7415b87f63b320a7c0491e2a3e640db8f91038e022c0d480290bba000c7ea80f103e61f143e487831082056c7e8806b08e2477c0a78ecd22c642140aa84a3058a3ea452f8fc8829f3f540ad8fd108e23e6401485dd000606a4078800107fe053c7eb415b9146012478a8f99036e3e440e380290bba000c0d48fd501e207cc3e287830002396c8428fa908be1f2a0aac43908a21bcc24f412181c2000c3f981d70f0a3f643e3867a80933e640248ecd005203840d485dd00061fcc3c287c7174e07ca05cc1cf007a038400181130fe610e421e877f0f123f4c3db8841205615bc9e2894b08da3f7437084a280933e640908fd5005201247e780b900020ffc7eb81a90bba000c1f48fd108e2053e0a2889d1ef905160e485b10a1a056c3e041218092037e1fd8fce8173039c02ac3fb1fa9012602480e31f3101260d480290bba01247eb80df1efa02e420283f31faa3f442388054817306a42ee80031d9a3e6405c85b081bf01247eb8029035217740018001021e452c7ec889d1d9a3e640e68baa81731f143c187f28093000405c8f7d0092037c08fcf910052177400187f30f0a1f1c08cc7b31f31012605c8f7d035200047cc80490872110421f8fd51fa6227476681211fb2162c42f40498092000c000811301bf227476640b9809206a401485dd000602e4286850b1fa23f6406f8f990b621f0c3c6809f087210fc9da8fd281bf3e441ba80490352000c06f809f0f161edca3d930881bf01240d4800308823f541f78ecd1f3222cc1a79000817300a41ba80490352000c06f881f0f2202e463f809f1fa23f5421c843f1fa615142b781191f22073c0a7411983524ed47ec8f990242055206fc1a90052177400187c70b623e6205cc37d0092177400188fb079a23c47ea80bb08fe3f4c7ee8f990b6247f43e1878d100a027c7e48439051a25247e340299cb602e4014822701bd044e3f980e12429037e08981a9017200a424180030002130c08c8f15023e101c37e8ecd1f92037c459411f9f323f6c05c80290906000426181191e2a044c0d4816f1f9e000c08f8fd106fa05147eb84051d9a1fcc459877f10324bd47ee86f901be3f220a2c16f1f9e02e401481130906000408c811f0a92104444e81e31d8e1d042a1411f83520fac1f785451fae3b342ce81211fb24ed40df4119850202e204ec507018500a60b78fcf017200a40008fd3013a043c44e8ecd02323f5c2018fdb0372051402b805d023e3c520dcc16f1f9e000404e889d1d9a010c7e98003035206e478a87f301c210fc90a41b9813a04647eb810f22963f647e980b907d63f4423b84031fb6000444e8ecd02de3f3c00181b9036e3e647c8859301d215cc92e8a470c8a1a2c5f786f91599046605c81191e2a0a0602b845d03721a6a08cc1191fb60004014809d113a05bc7668fcf1fa60dfc00188e501c210fc0d494030c3e3ea402e90528233000404e889d1d9a05bc7e78fd306fe02e400183ed1fa211dc08c8f150fe610fc081877f0a0e14244068fd90846121c0ef944682333f4c05c83ed1fa211dc0b78fcf0002027444e8ecd008601940478091023206a40db8f991f2203a4a0b8121038e1dfc7ec887b090e077c12fc29d01b9046602b802920a602767e9816f1f9e02e47be809d0806) (ReplayFast.packedGroup 6 0x3f5407380291eb2011404c80030c42047c459401587fe00267ea8fcf18fe1e3c3d390ff0006486476680291eb201140a58fd7001213ac00a813900c231fc3c7881321fe1e2c220808900d6057c1be88090a260e9c3b38739043a1a0c1759108802b00a47ac8105020e3df47c88f0b186606d47e8400998fe1e3c3d380e7008a002400a813a829731fc3c787a701ce13b48ee8015001104f67ea80e700523d64022800302963f5c09e8fcf09da31fc004878f002a062209ec6df1faa00a47ac8045027a3f4c21e846f000d04f60b7814b1fae1b7c7ea80291eb20114001813d1fb2177c2398dbd114504f60b78387114600a47ac804500061fcc08984390a8a251409e416f82961b7c7ea80291eb201147e88471000e10e421e8fd3071204a47ea8fd108e23f5c36f800300023f642ef8dbd0f323b320b5c47100523d640228007087a3f4c21c80e70006179444c883d0f8e07cc3d981cd1f2225147ec415f88e205aa0a5c14b00c21b7c7ea80291eb20114238815f1f9e05ae220800682bf0ffc0a5c6df1faa039c0148f59008a000c76692191f9e1fcc0898789087210f44208fd302960f947e88471094617740af8fd90476403409ecf910ade04f20afd0f51f31053e7668fa900063f242ba8228829b114400093448297141c1f283ff07ee3f447668fd502963df429381219fb23e640148f590362178c090414b800636ec82f80291eb2309c7e6413d80523d640d781070efe1edc051c0a30319047e3c090bf24450476a2694d0822b04542028ecc822b3f4424180291eb20004074811d0efe1e1440c87c7022a06a40d887fb1e290456241800300020fdc7e7811f0986100c7ed931b1fba1be45d38114823f000c2ee85f103e607347ec411d81d200a47ac803f0207000c8ac40df80523d640d5810700063f5c08191dd01be3b3203ec001090600a47ac87bb237e01f47e485530ce101f60148f59020e071c3dd818d0ade000447081191fba000c07781f3023a3f5c03e83eb1fa101f60e3808b00d611fc03e411d8bba41247e780291eb2041c241800301ea47742f087a31fb220642ed90630a0e3f4423f92008233000c15b81159f92030c7e6410380523d640e3853f1faa03a40c08fcf209215bc28f40f5838e00a47ac81071efa03d476680e90eca06043dd8fcf031a15bc82440f580523df47ac810700060fec7e791dd0f461eb485a80d187de3f42061c0ef234902e63f286b123b90276283851518663df2023c04707d2011c7ea8ecd01da00a47ac803f0bba000c00083e707ca45647ed87850f1240e43e38841013a02ac236847523ae03747ee86d303220adc7ed8fc917de1b9c5e340aba072000425193fb0dc23f2418a8fdc813b17742fc808580523d6400181df03ba3df47cc8f91035616c2023c5dd1faa00a47ac80031f9e011c04281c507e63b3460580ed0f0a1f1c04e84731fb207747cc8f91035607ca04ec0031faa3b346058789108217740248fd321f210e42e28544810b011c7e785dd1faa00a47ac800300023e6407883f31d9a302c02487851fa61f1c04b848b16a203741f88fdb010a05b47be81b30b61021632b80bd17de2942024cc0b22e627d2023c0291eb2011c7be81051f9e3f547eb800300923b3460580ed0f021e9485f8355027901267e78fd700523d64276800307ea3f6c0c88abc808f09fc7cc8fcf1fae00a47ac84ed00523d640018c33146606ac7c840298052011c05580851f9e01247be810f013a3f540bf80b928d63b340b780c28173167c2fd409d813a3f440428fcf008e02e41f783ed1d9a010c10940b98f021fd404e8fd1010a3f3c023802900020fbc25784bb07da3b341b28fdb00863c5405c837b071e0f647e9843f1b0a0e9a05cc09d1fa20fb47ed9039005212bc1f780491efa043c0428fcf008e396c05c87290e461c9c3de8fa9166e18f4365861f177502e604e8fd10002011c01484af06ca3c543c287c700923df42ee80031f321ecc7c880b90a6e27cc4aa9220817301247be8029021e076c8b580ab0be9012604e8fd1010a3f3c02380290bba000c00080b902223e440b58ecd008601247ea83ed04261e143e384af06ca3e643d98f14809305ac76680b902223e4404e8fd1010a3f3c0018e5b0092302c23a877f1fba1eb492285070f6102e602380b91f2203447668051028503467cc80851f9e02ac7eb80470052177400180b70f0a1f1c3d991bb1e29030e9698f14817302e47ec80ab1fae142c04e8fd1010a3f3c02380290bba000c7cc85f907de3b3405b87851022157c27481468173021405580470052219c9738146816f010ca0b409d810a02ac7eb804700521774001809d09d2167c27e8115016e3df42868f8310aa20643d689cf11e21ec47ec8bb11fa502de014809d0b3e021405584fd022a15942748fcf06fa3f5c0018f99083e047204ec09d000200a40558085079212bc8bc840c813b02ac7eb80851f9e011c001800106ca3c5404e8fd3087e02dc7be946b1d9a23943f981030efe14244068fd910423e640ef8828816f02747e98001008e0d9478a80ab1fae000c286810302bd0276000804706ca3c541e480ab1fae00a42ee8003016e3df4286809d11ee3e6405c92171f2102e647987b2816f02ac7eb80851f9e011c001946b1d9a1fcc3bf88190fca3f64469811e813b011c0558fd7010a))))) (q (q (q (ReplayFast.packedGroup 6 0x3f72008cfd501e200a47ac8003002206ac0e38107009620ec41e87a70f8e04e41a690b8802300347e9843b0002198451481570dbe016a007c00d1fa6023c0148f5900060f942918fcf00960dfc1f58fd501e211bc21d83f307e23b347ed80491816500c2ee877f0f12187c3db880d10823ea405089eb14523e443488fc9026e041c0e391bf16a61ff413b8fc6801b00a47ac800d1f32004478a81b1000e0fac0088f151f3200a47ac81b1000e003c7e7804b001a000c08a8439080a044c766401180463e640078fcf00523d640018001002a3f54078806101b211b42468fd9008e07342f181f3035206ac92c80a91f223b3400f8c0b03461dfc2b7801080c300547ea8f99001e3f3c00680291eb2018403185070a46149c7e88f7d08e2480403ed06116f5018e0308f99001a00a47ac80631fa215149da856f07e63e4428f8ecc80c70184006802900c63b3492c807d0bda06f42c5897880fb018c766925900c200a411d81bd0b3a10ca031c0151faa11c40078fcf06fa01ac03085ad1f3203c40148f590096105c0018c0b24ba1dfc40c87b710121ce403185dd04763e440458107038e06ac45a818d237e1d9c81184cb05d2182c8434063800600547ea800f1f9e302c3c287c708e201ac0308f9901e2025c0148f590002021406e829d00c64f747c840638116071c0d58b7280c33e6400a8fd501e200a47ac80031fb207342f191b5008f003c7e7800d00061f143c18c0b1d9a01843e08003001e3f3c3e2878318163b3487f8fd91f3200340148809013a273c018c0311ef900567cc800d07d60452007c0291eb2053478a800f000e06c47cc400f87ee003600a8063001a0fa47e7400d808e06a4031838f091600347c8800f1fb2074c0148f59020e01f478a8fd7000647743d187b7031a15bc217844d1faa0f2c7cc404780c601f478a8015009e003c7ec800d1f223f5c0148f5900060004054844d08a231f47ea8fcf0bbe13b404f855f0a0e011c04c8a34813f00a47ac81070006215c85f91dd013306ac7cc406380fa3c5400a804f001e3f647eb80291eb200047e8850900c602a421c844d08a23f547e788091b361442031c00f1fb23f5c7e880291eb200347c8810700fa3c5400181a9017205347e74015801e3f6420b8ecd002a03a47cc400f801e01f478a802388aa114c34d400f801e008c094400f943a3f3c24680291eb200347c8810700fa3c547eb8003000202a40d491dd0f461edc219856f014500360068fd9001e06a4787803507a9003e04c8fd51fae01f478a800d1fb212342c593c71f9e00a47ac8003001e3df408291dd0f46206447d93bf1fa1003e0068fd903ba162c08b81a724260bd461e400d81323f5403e8f151fae105c0148f590006177c0558f99039a027c07881f30f8a1f043e490ef10b221040ba8f7d03b600347e7845121ea10c4245800f023d003607885df000607340f987c910821f1442c87a70f82025c20b80291eb2000429c90f50016003408f825f00c502ae04c8fd500fa3c540d484170eee3b340768014813301f478a80010906113404c81a90ff5026603e8f1501323f6422684831fae3e64218809f8bc200a47ac800306f60e241c78fcf1fa213b428484448133162c125407d9fae00a47ac8003013201147cc80e30362027c0038fd9090601f47c8858b20923f3c27680ab1efa041446a91f70bba10e411d8741121d02ae2c58483023a10ca03ecf99013e3f640148f590362001c7eb8107038e03d40ef807d0f4e14e406f8fcf0f8641243dc892680fb1f1403e409f882e027c0148f591fae000c07181cd0362178400381f307f61f147e790ff0fca034204fcecd01c200567eb8fd300523d64766803f00ca000c04f8fd50bbe11cc8ac8dbd0efe1e143c488191022210424f8439023e02ac00a411f90d2206423985df1fa6000c245848f1fa23f7428486e11646193c49485630d8a1d342da8383143e53b2055cfd7013e3f542ef8ecd08e6000c0148f59007e45643c48841093e10e49e2856f1d9a3f5c7ea80291eb2000c01f91590efe1eb40ba8f7d01ce1e2442088690bbe11cc0558fd10a1216d2055c0ab0891039e0148f5903b6063c7cc409f80523d64766803f0006027c8ac877f1032111c7eb8015802a3f3a04fce5b044d00563f294f71fa100261f18fd0800f001c766800900523d6400a81071f223f540228003022610e421e8fd3071225140904007801204f47ea800108023f6c00386e10dce016e7ee8fc9056e0b7a003cfd5001200a47ac83e91fa211c41ff8fd71f3201140b58179000d0056004813d00523d640228003002a016c76681130fe622cc21c8781217e04ec27480e7013e08cc31a841281cf00a47ac80450006047c02d8ecd22a6044a04fc0990002053c37686ee80b700241f48fd5001200547eb811f00523d6402280031fa2027c21c805b02761eac42e8a1d1fb214242ef855e80b73f5409e8015023e00241c4809f0872100402d8fdb01ce1b8432d40e79faa3f4423880e700523d640228003094620ec8f5883880b713a47eb85dd0936016a04fcfd51fa200547eb80e700523d64022809f0f2a21045818f98823f00547ea80e700523d6402280031fa610f404f878f0f4e04ec004800300523d640228fd51fae3f4c21e81131d9a039c04f8795108211bc24f854b18a208d200ac0151d9a) (q (ReplayFast.packedGroup 6 0x2ca2001c0c7056e2b62000cf99001600247ea85e301e200347e9847900523d6400180151fa200047e7804b06fe10ec024849f1d9a20ec1f9881306c63f5a000c0151fa200240038f1500163f542f181cd00523d6400083e507d23f5c7668023010e003a00ac009000e3c540058fd50bc603c40e6800d1fa6000c000838100623f3c00a8fd70a1224a440f90ff0f8e20ec0318dc8806300347e98381001600247ea85e301e211e4001843b0092127c766883b006243fc49440158012001c78a800b1faa178c07881cd000600041ff83fd03421f1441d806303e5003e0d492768013002c0e6800d1fa600a47ac800300123f3c025800f002a10141f58ecd1fa203a48ac878315d100567eb800d1fa6023c0048fcf001611e40e6800f002a3b340148f5909da0dfc00183ef083e3f42007c00b008a003c0238ecc8063002c0148509013a14540188fd6808f0fbc2028fd10a123f5a007c04501660a740148f5900123f3c025800d1fa6002c23c8003001e45643bf804f1fa2497428489cf1fae3df420188ed008e3f6c7e4903901621912027c0291eb200041f584851fae05d481c8f7d01ba011e0068fd303b626a407340458166011476680291eb200247e7804b001a3f4c0058479000645643bf8785103220449008fd107d63f5c2f09302808b00347e980091f9e0dfc00580291eb2000c1f784051fa22bac7eb400fa0be1e1405980291eb200247e7804b0205002600780451f22024c00481db02b600347e9800b08f207340148f5900060004032803f01d245643bf8785103220340f387c7053a07cc06e8489090a3f747e8838111e23e042d786c7084d002600580291eb2000c7be83fb1d9a00fc07491590efe273c0044045801600347e980291eb215cc28f815a804700fca0b91132381003e0148f59035206c422c8f14801700347e9800b08ee11bc7e88fd5001e0f8c7e7400f9fb2003c0068fd3001611bc7ea847b1fba3f5c0148f5900463b3401f94170f0a1f1c3c087f50efe1f7405d846d000213b41bf83a5087210fc20d84191e2a147c0488f9103ba006c06e80b11f8e04647e481a904f6541c7d44023801a3f4c00584771fa211bc030400b80463f747e681cb001e3f5c7ec800d1fa6023c0148f590002002c766803f01d2505c03e8785117a1f1c00d8045010a077478a85e51f223f540d58181071a3f3a005c0231fba3f340078fd71fb200347e980291eb20004027800b008e22f400d861503ba3ea47c881070356015420383fb1fb63f3c30f837f0a720ea440b87aa80ab00a47ac8fd900463f740008fcd009e002c02388bd003607747c881ab020e077c7be81cb001e3f5c0018fd50bca0f2c0a282351f9d002e0078fd7001a3f4c0148f5900ce002c0358f7d1fa201547ea83e91f9e13b421d805a80ab01ac068404f9fb212540078fd700523d640018e5b01e2038c0778fd51e2a3f24048804f01621be4203845d03ba3f6c8c383fb0bde3ea43208fcf267a187c0f584ed1569011e7ec80231fba12547e681cb001e3f5c0068fd3011e00a47ac80030002440c43d88130f82011478a8091009e011c0d481ab01523e4421c81dd01ba0adc7e4836b03ee17947ea83ef07f63f442888fce808f072c0068fd3011e21ec3e080451e2a440c4098003018637247e48fd5080e0fec7ed80471f9d01160e580291eb2000c0d88007018607c47e483691009008e7e681cb001e3f5c0068fd3011e00a47ac82b100463f3c02a8f15008a038c003815b00fb019403e40559f9a0ac40e5800f1fae00347e9808f00523d6402a8ecd00ca00fc074807da1be505a02ac0231f9e3f34158800f1fae0fa47e8806b00aa072c0068fd3011e000c00080f10bca425c8ef884100c706a40aa927680473f3415881cb001e3f5c0068fd3011e00a47ac84ed002a3b340118067001601ac7be8fd100b610ec030c3ef1fa9016e0068fd306fe00a47ac804b00060e944078815101a1ea4211813b0ade06a40d594d11f21008e0068fd3011e003c7eb8fcd03960ac400a8ecd004603c407180ef1faa3c547e484071fb6011c407881926360342023c00d1fa60dfc0148f5909da012c1d483a50c3e10e452f8fa8804700347e9808f03960ac400a8ecd06fe00a47ac84ed0096440c40983a5087210fc68e8f14802b019407490df016d003e0078fd88023232c5a487e8800f00a47ac81b1000d003e0078fd1001a3f4c0148f59002a008c00885070a4e23c403e8f7c804700a47ac80151f9e012c0068fd3001e3f441c08477000617742f88fd501e210ec024849f1d9a20ec20490ff10263f6c28983a70c86186c09687ff033900560068fd3001e3f441c0847700d600a47ac800300020fdc1ff83fd1faa3b347ed80f1007e45640d0877f0f7620641e786451f9a072ca598fc7003607740ef8f911efa06ac8df8345200100460068fd3001e3f4423b806b011e00a47ac800300023f3c0088487080a3b34074915720721dfc5d3887b053a03740ee81df1f223df40d5821480233f3c0068fd3001e3f441c0847700063f54078843b002210247668c0b24ba1dfc3c487830c86206440688411e221094330856f0dbe1b047ee875b092a079407240119f9e00347e98fd5087603c47e88fdb00223e440ee80150cc220ec41c90ff104e144c78886450ade2f9a00ad03900021b9c3708fc90b7a) (ReplayFast.packedGroup 6 0x80201ec66b14dd00ee1668a42805b0b74116873d007600b41a9803d065e3ec201ec2cb05922d82016c03d2bce00b439e903d00762b0c11682dd065e3efc7d882cd058e24e45e68c131276157438681310ea2188c7de812f024a22e430286030806189c7dd849b20e500f6af3803b158608b416e803d008a0cbc7d88fbd13a6156c1634045807a08b4af3873d207a00ec56182dd065e3ec47de82cd058e2f342aa870d1246254a01ec03b0e7a00b4af3822d0ad615243a888b915860b74aed8569065e3ec41668953058e28245e6403b8e7a247401d82cd158500ee48e834d158640f4022803d007615a44758221125a579c81e873d005a01142a48751117e1de4a6688c31016230443c9485123a0b7424e8567065e089449e8ff903de17a43b786a707e20dbc0ec86431fe60ac443a4045807a247439e903d2bce00b4022803b15860884497804718522ee4399873717b631e457a852909a2486c48a4047a07a00f4022803b008e486c4754047a07a2b0c110803d05ba579c39e80450076126c5e79205127a155c1978ff6808b0d3448e403dabce0b7481e803d2bce00b439e903d0e6a2ee435984750e9a22e428382dd065e08947fc86a708120ff41f886431daa3fc47f98995008218741be83cf1036208c3c494010446088410d892d0ed605442678f7f115e30cc0868f94807b0cbc11285551fed00ee5b3822117a500c65308a7b043e292a016c44b2bcd005600a802d208a16a423492ab0d5500b600a83770b524aac4b78017a44e0b7a00ac6b90762005400c872909ba13941bb8b6f1a1e4d4400b8b152959005e15a80791006151ca2693af0b1a118a00ac341002a41f4052837701fe118c2c58711168624c200ac0150b5210ac4c48d5d0d720ec406e8daf002e56443538bb5005a173c01893c312fa464c195816d24b631e47df4031857a442c2c09055085a15b4107825a805b1d8c388910b12f9005e1a08ada802b5644116400b802a0abc00680090e5a0c1417c80012072005c00580bd21622df4324804500622dd40168f191d423c948cc803d21b600e43bf803b00ba02043f1800502622e62022c015001a1d24103897b050d00b600a8009055e002c05e8b5d00022df43248647060a186c0168edb1da63b8c1ed9199051a1f5c76a888d23da442a016c00b002a000415780bd16fa192432383050c361a7401686df1fda3fa41ed910b1fca0dd452e403d8e92082449f820a8017005c00a8001060a0024770803100163cac0168fea802f002400a800d20720be43a4872d00b21f3c858822b0e12082c1908c210a66104c1c68410801700c40048ee1002a0abc006903900020c1430d820722861a647959009007a1fac09b90b30efe1e047fc901521b61fd415082490486005c1d3843915da53dc936800a806300c40b2801520720be4022851702cd011600a82af00122ddc5f74031802a0c6a016d1cf0fd5005681c872d005a183c0068205074600245f494d516f20f7c2c781ff2ae2103c00a848911ce2b14294402d801a52349a6934706e64bb429440158e920c5c610872b0a661042006c015001a32a430986b729fe00243f08b2b166e16047e5903909560cba00ac4f100ee2d74278807706a62dd2006c4f100ee00345ae835715de486c5ba80190cc9003681c872d001a1d145bc8b0f0532183c15782bd075e005426e800d055e249414c872d0c1e13c403b90390e8a2de415e8b0f075e005439484df049a138483b875716fe0024ac6921b005a00c407f887706761484170832b119a33940958ae315c22ab45d68acf083a3db2018c4e1008a4b6427b832b038604ac018404590ee0b8419580310256006446640319e923d841338eac805b1d142eb4015910a4ef2006c667001200542c0800d141a0af43a49094802b13c403b80091a1e442c18c907729264bb4498400d801a005477282671f89005613682691d9100367ff8ed904d63eda004d039001a00541ff83fb00121e6406380c90656065c36e93c2802b00543208757252613c468e80770c7a00b48bc81c315f900b6309861100ee031c06480fd01f60a0c2188d1d15ba051c095889f109630b2006c015001a00b431e8b0f0e3e184c60b875e805b00348658009002a13c403b83fb077e0ffc3cc80fb20ee00b43ab83790bf629747fa8fb11fca093c78f402d8c76504c5ac88a904a900368658009002a13c403b82af16fa003482a87990c7a19043ab929300a200b46ea8a51178a2f1c5cc8b5d16ea1b040988b4520fe212a016c37505b900365be80c7019203f407d86dd1baa00345c683e929ee247a004c01509e201dc3968a9f195253fc28283e9077e0ffc392871f1d9e00243e78d43021e045c4bb832b219641540dd80fb0256375454985591ec5002600a86b7005a002200ac053149a005402980310dc64152018c015006203ec3674031802a316402987cf280a0fec018920f25b500c600a86b718b2014c53f87cf280a0fec37f4029909e213200ad119055e014c3969055018e032407e80150dba1d043ae822b0a5e1494205401598b2014c82a80c10f9e032406280c722320abc1f483bb0b1e0ffc1048aa30029008e0dd884c802b432c39688a70dba486c9e18b3f065600345be8465048a3d8a007c02d00662402006c0010017264c27f40098c8218ec1df879901821f3a003cb07068e))) (q (ReplayFast.packedGroup 6 0x1b7c30d83c302b21af481f40718caa18041e185490322167c0388b350e9a40ec45c88b710fe0bbc18080ba80e32d0c2a489170e862e241a1884d126e12da01ad28d076500ae01587430e2e50c41958375005900ae01a85a1095e1c7432591af0e4e01c40778bb50d4e039c015832f002e0dda015c0c7005503be01a871d286100d62d084af0c9646bc01a9431176a1a9c30c80e713ca0caa073c22d1f163e947df8f6502e200c201ac0350b921d8201ac5a1095e17dc2d084af0c961d4c55080e701de03c44fe807d097210a41fe803508c103c60638753176a1a9c5ca8e89065e38fc1bb822d29ba395c6fd817d006103be48580dd176a1a9c744832f065635a49e14035a5fe16843a98aa100fa031c06280a50bee10dc4838037006a4aec1978253187a2d92073c4af0f3503960e190cb10e5038e1a680a081c30d4c05040df8d6e1cb44dc40d7817a1d32068cb8f0039032e4998076818700741a98a40801f007c00740bf8c2e27a205dc04f19f502e639f8a96816f11a434340b38e5214c2056c4cd161d02ae30384c6815309cc19d40a38e5a0a3c19540a19602006405f409f970a47c204ec73f07c20bd456a95790b9e2a5204cc711021102465348be1026230ea03ec94700fa021608495e680fb170c3b183770db61be415b8b6c80df244c67d406795fa0064498405b80b62fe202bcd3500ed015600c8a8c809300742b58347003a0d4c0378a54808f2e4400e404592ae17cc13f85cb25b24ea201ec01906ee07a415992ed2959007601d803d0872007201dc03b14f60124541403b80762a04352803b15022a0c03b86b714a63e9c02b8349067629b201dca8314e200ec0338a730402011490d8a7509de509445c884510c2294c1ab834910a6062c53b4045807629c40338a7d243629cc53a84ef008900ee02382f114e229e424d88d7145e06a40c88751290a00ec1ae4047808e0154517401d9506012400e8a7a80df0064517404994a62d0c02482010c362a0c0c893c325da1afc1398031111d01ae19782b880cf011c03b872d0b3e47942b2404794ea1cd403381a9032201ac5218a531492011c3a6406b94ea1cd453888d714f257943a5835d117e00ec334406794ea1cd4538807714620eec0c8805114f2579424d806f0e9629dc46085992ada24ac1a58879028629b415385e680a30eec2cf8bf30ad6017406b40479172218435f8a71243629d402383bb0ad6493c4ab872114ee1d842d691550401011e90d8a7514e229cc2778045293a29f200eca710d760074a6a83b914fa1ccc02380510dd20802028ca71003a535453e8733008e1d2c45c8893108a186c46d88d70b3616942d48a7714e628c42649093225e04cc0938609115e1b7c1008ab9271a108410195d6808f011c2a483b929aa1aecaf285a1095e4144865832c808f481490d82f0803b1a243478a7d29aa29ea002c72d0d6e530400e8a93097617e4002906707fe2a7a002c047003a1a9458884bb0ff2001454980ad0dbe01ac0338051028e04ac75640518dbe011c00e86a5152612ec00287f9162202b403580510dbe011c00e86a5152612ec35b80050ff201ac542826510de0e5400040679dc23e94795806702fa051c7b2406b80ee064409b9067202e3b847f58fa5203603c487a8065011a11cc0e6883710f60aa48014005803a12ec35287f915262c4402380ad0dbe051c195806b000a022457e8077032204dc8338f411d623dcc7b78f5f1ece0194154844e80d729640958077026e4bb408d401d803a01acaf3401d803a241a035c6a52b3e168c57a804700ee007435b805710de17242e5807d0e0e13043b480dd27860afa00ec5c7010a032c01780c1003a16b4115806a810f29a41a98a82810b1adc352951480fb17242e584aa808f12d435283b929aa146402384f080f304d4640406ba9fe1afc3b4936300ee2df451689f114262a6c5054067955a3cfc51f40638e9225c202bc20700ad01865898e4680630894018405b947634c202bc283265a52c202ac5a725250146095839e809f19d4176819100a2013c39689c717020154662805119be132490d95cf19a6218c2a694c880a3064c33a805719d2165c028804f00ee066c83581c10b86138a028c59b009e1aec966404f80a2016c6698055198a1534a1288b9108a013c67489a325d1014602a8cc500b6334c2a68cef284a22e442294fb00a232d2027c05b19a60154662854d19de509445c884529f632d42d08b43095e2a049c38b170ff22f7c2d6804f19be5074572405b80ae486c67440578bba0bb202ac2ed00aa34ac364405580aa337c2b5895680ab015402b8b171a56334c265805b10c622ec548405b996a15bc1008b81206a573c0c340578b3e47c46958cd30996015465a820103221d4445c8861206a45540c285ad272a06fc07c87f880ab064c1cc82ec80a32f7c22185fc809f2114430935b0cc6094201ec03d1501012e02b8111036e050a01eca83007a012c3668a7d0e6608043528a4314f61894529403d807a466a025c03d12fa012a01ec03d14d642a45219493065629f411f8000807b00f4541404b82122a0a01ec8dd215229f439980bd0402181c3a688b9112600f416c87112786294c46786bf12e61abc13a8a6c80930d245364047a5b6419c35b8997204a0e4c5334045a9ae1a2445c88bf108a224c3bc906d13b6) (q (ReplayFast.packedGroup 6 0x423c28040ef8e82570cabb88ab00322d342ec803983462c24006401180720042070c03902a5037e01c8b5a819f00e484b409f807245fa022c0390f41008e011897f2a8e011404f86d901be033c59c409f81c21b648b88b43278602f41b0809f06ee3f2c116856d0a9e1bdc06a8e9d280d038625d8b4b000a038436590a901cf00ac0ac814681c3001411640d3897615a42e385f8808b011469d94e8808b042402292ed05ea1d0c854934d12e101166b68cde804701141a98022808b0114ab28022808b008c02294ad0e5a0304067c34706a62ffa060c08b00a300641474045aaaa08b406a954d06a60d1c36c844317fd008eaa18ce1008a00745b48023100e4d7c90d88b9199221142aa8051161a4e1c0ac8cba80a32da4ac88cd917aa27bc100402397aa008c66c95910db101166708b690d2a32bc00e8045014215743a888bf11821de443c89b7004d01166708b690182007406a82190d2a2644695859f0ad6332428d83c50aaa336c39d8cd917e6014489d94ad042e0112060c01d197632bc6708b690ab652b467086950ea2230443c88bf0ef21d0c9e180270d7e0a2c57c8bd4817f02fc14882971cd902fe721828d1c8902e665881468167166c8de409b8ba61754255409998860d4c667408f8c7e01da046c4871565022e3a182f501dd00360d281a3003e0032044c5a30e421ca46b8808900420e14141833b11e9022607384f524be0b8c1bb405d874232ccafc405380fa152410780d325ca00244844047996e2c6404d8be08073011c02e805313da00e445c8831011204144ff4039819e00e2044c05d00a627b4047808910624b8c430808b249e00e2045c0530116023c26284d70afa284201cc04700a600e4011895c80a701740238039032226740608895043222ec44086cb0ea242842a4803d073602344df8052811b011c4ce88951176033a02ec0470072064407c899d112a22ec44087512142152401e839b086a033c029c03900a60d344c085570141011e023895b017222e4449808f011a01744a680be80bb0174023895b017222e4449803900a6023404c834f147a257204cc099011e02344a68a2a813300e402983690212001438893c3001225cc35f830b1666023c046810280bb011c4ad80b91172224c01c805306d20424047808d144a181ca4b86b4808f02e445c805300ba00e402983690212011c9eb803900a60da408482f525ee1314430808b011e02642d685890afe02ca04cc03900a60da404c40478072014c1b48109008e03f497b832f0072014c1b48109169e20d407040fd8462014c1b4832f01c3022c044808d1f263c640258f9d1eba432c0be8ed2817300e40298369021206443a8803d019e00e400480b8819f00e40c880cd8ea2486c01e40b991de157450b40538072014c06680390172022c047808d0e161cdc0678969017a263c9e187110d7e16b40708200819f00e4399895b0e6a1cdc38580b90116023c04680cf136a26cc1f085ad24a215fc35f819118e226ea067c34700721ccc4ad8053017a1d4406780fd2436027207ec039017a1c2c05c808b011e02344e489d127861c4435f85ad01c331c42bf40cf807a00e205cc0390172033c39b8735115626ca067c03900a614d2066c74d032200e205cc03900a602f45c180af807a1d42029c0cd1172224c07e80af13c2014c44980b9133a033c0704105811e022496840cf80722d0ca0e89048173266c05c83551206167414d95eb0eb1014e45c822d1126218401c808b011e014c4ce8a1101aa4a04aba89fe80a700e4045808f141e4a044fd957500a61b2a057c0cf020a037c39686b70eb255dc16d803900ee02bc1cb8c5915ee0ce4103839d0b061db2082d4991349040e30386b4819f040c1a380ce820724d41a9896c81fb22e4449808d01f257bc956895b0d7e527207cc66f12b90386449899d017d033e1a4892c819b528c4ba40c1a6c24b744ce40bf845e274205cc9cd068e266a059c34d131d01761a6899a807300e44d54053853647c201cc35312c5008e5a180e1017a0d4c9e186bf0402180400787510c4622e44499512801f157400e400d8ee61b4419f400b88de128a004c009019e03349e1800b0dba1a949aa800c80171cb435082af001e002c18680b88013258405f8009153e2c3c590400980461c9c309860f0c5e18ac00487430a1e2cac37189708013008c31586110c1e1c9c05f93c30e222794415852700121042011c0bf0072008402c805300ba1a349e1871117063f2c39680b30a3a53cc17a8211004502ce10c872d001e305c05994f305ea24c417a82e5017a220c3a888b90fee02b400e8ab7061e1f42056c3470606281c09880d0807342c43968be90e861c240568038817f02fc1dc80c100ee579a060c0c10dc6143a060c3bf075e1c2405f87430e5a003435086290e564f0c4ea80b3057a1b7205fc3bf075e1c243a4872d0c6e18d4318823d015b1cac10280b2801f1d2439683df015a1a84a6a800f075e0efc05f800920ba163c43b80c12152130a07ace110eb103c60a380dba1962b72065c35314c501c6a48930e807b01c41e185490caa032c0ac903d01e21b2c01e80da81e305642cf83c501ce2bea065d03f0196512c31b92e715e61c8439484db00ba050c07381090a5203be149834281cf00f4022407180e208041a98a650aaa3112038c65500e2) (ReplayFast.packedGroup 6 0x2ed401c80478e5a2cea01ecdeb02ee38c201dc1fb04ba489492340398e5e0012013cb7d162604ac7aa402596263832006c00d004a1cb411694e5065e009c589402982ee060c0f78e1f1d0e23ac29385f6804f1c5c38e831d02110096396871d05b208b4003850f1626025484588c91c8500360069347056a1cb4397825704a600840198149004a37946f58031062237844f18de2804b1cbc002872d1626021c7238e0d02fa05cc00ac3111c3100368bb9452800b00140038960800b2d0c002807d001e22e4430801524361c449eb85ad030a009400680270af242642648d92804f005490d93d70e2216b403e800f117221840c28025001a0014aa3400d801a1d7c35f8185001e22fc3bc88b910c202f403e8007069e1bac17985791305009601187e70af100560038528800b2d0c0028015000e09f401e8af0802b001c5938b43000e01aa006c7430e7e2d0c0068025176a00a4013807d004a00e43a18b430e7e2df400680150e8215c4398872300762d0c043890d068e212442188912a620ccc69c8cff015257ba01dcd251b7e36e44d38c48804b00e43a18b430e7e2df40068015004e01f43a085710e621c5c0248023004a37646988db9135e0b9cac594b710c6573c2c84025804e00943a18b4300fa1c5c39f800d009212ec01c87410ae200a401d805b13820ccc68884f3009e01e201dc7170e7e01243a18b4316fa0054a98827910fa2c4c5e2931f171900e6012874316861cfc5be800d002a1d04013807d0ae200a439887170e4632044d68cf119c2080401d80bb097601240278cb7083a2f8402386c300720172027c7170f961fe416885c90df5012607386b90f9500ee3a18b43001a33c439f8b7d19021a0c5f087db16e900963a18084801b003401380052b6202ea006c00d2896009a006c02518d2009c03e80250e8215c439f8b7d0e861cc40068c8119c232dc17e8b74801b181c03e800d17f10096013807d0e8215c439f8b7d000a1d0c398872306a63204670806f0402181ca258cb7083a00943618039830a0cf464a4029abb2001caed40278e862d0c03340158bfe181c6ec400d85ce225c457889511124e3433e85768013197c9e14007801a001cac88026800f00e400389370012003403b89b70e5a00542cf802706260224105803a802b002400a80390092032406c80288093003400480050072001c03b89b70e5a00543af921b170e183c0244007801a002400289d52786486c0038b86804f00e442640098072213400a800d00ee00e450c8c59295a1c440048239004e003403b930f06ee297c0dd404998b207f402a82fe80771cb48f885a7066a18dc317850315320bfa01cc375001a1cb4060832a805706fc9d381c2801b52b400680150e86275438893c300564d741bb808b120e35a401c87be805700ac388800d278627543a180bd060a06a400a83690f7e00642d4937106ee35a401c89d70df6161c37b81df03ba39bc7498e251c560aa40858337228d00e62d48b6f002e151c052912b047100ae9e1800d002a47c43df801920821ae4013d3c322e20ddc5b788cf01ee04fa006c84d002a00346d783e12aee077401c400d802a55dc3df8027001a068c1b38033050600ac4164027aaee07740244015802a00ec426401586ee00ec14288e90092026c01387bf002a08b42ce85d316861d0c9e18017221603dc83e84d90386066402f8aa305c21c52024c711168500ee45589b706ea013c195402780921cb403e808f013a1674ac893ef032a18cc0c880190fa64c3c02c816900a6009c072803a80a7023c396809d27de0644024859d00a618cc03e959100b215b44d8409d909a028c1ba408f8e5a02cc03b40498092170403b4049aada012496a8d330c6e47c483d404980920eec4954059970612a2024c4d7011e262402c81912ada1cb42b3804900e6565c3a1832b18aa2502047d56d20f50166ab686330c6a47c483d892a80af015c939890a806b1d0c01a4051989202ac634403595161c42004c0050e5a014449880590d4a001400486b7006a01dc62c8fa71629016635286b716b242a459540578daa0eb49144055a162316427340078c1e023c00382ab109a015439482f7077a08aa02acebb0eae183ca6a874715924bdc26d8a8902822912003c60f011e001c3a38027009f0bd40574027868e2a3c00788b90fee08641a38845015a0344389955f140d001e02a94d5000e2f3c307891b009e3aec3ab803d00ae1d1c00788c110f222fc3bc80bd148a0f14013856b0141001e30780551236013c02b94d51d761d5c01e8747001e230443c88bf0ef202f431c8a45078a01642b580a115aa009c1ab8b2d000d0156a6a869f009e01541a880a10e8e003c4608879117e1de405e8027013a2d02057d57915290156a258005009e003c45f8779017a527435f86eb05821c442d6820100fa22e443083772bb6550c47f9536801f02bc02a8d2b001e015400492050f7d003e004800f0059015690d80bd11061d42007c00f017a0332007c0bd0ea2035c3998055015e27543668fcb01c6157400780d70e66032a071ca1b0df5015602a80af817a02ba02ac0fd00aa02f43a880d70e6642a41a68a4e80ab002405e87510a92035c39884d501f2038c2ae920500aa1b2a071c0e301fb002405e875101fa327c2ae8541153903f605e84bd0ea103e6397820b0e1e)))) (q (q (ReplayFast.packedGroup 6 0x499413687870fe23a444658e3a801750ec00a86df00061dec1f883e700160f5c0138e971d36338c018836d00663a62013c02700160f5ca1d80339156416a013c01500061d4c381877b07ce2c2c02a872d0e5e00cc5928045001220ec3c180051626009a022c003002a1dec1f387530e061b7c396872f164a00145898e51257e392a019c72d045a00ca01dc0150dbe000c01d8e7509a6397a01dc0031616005436f803b09a6398c4f58e648067000c58580090066016c016807f0efe436c7118e4f1cc6459c74740338006002401680150dbe39d472f8e210542134c0bd834f0089002e00180150ef60f9c1f886a316161d4c38180550e5a1cbc019931716a21c14004802d00fe1e244208057129e000c5858009005a01fc3c4884100ae005436f85dd00b2016c0058e9480b7000c585802d00fe1e2442080150dbe00ec4f58e651ca20a5426940599c4605ec0614057802a1b7c74b8e9b13d63a6202ad43b002a000c3a981df0a6e01343bd8703064600ca026d43b0a6e077c00a87550e2e1d4c38d84bf09760fb402b404984c2099c7358b6b1cad0116075807a8083098406f403d800639741308e728077005436f80031cf237a41b68e768067124c22d40318006289a016c02d006237941308e408063099c036402d800637a4722825d1cb100ae00180bf1c0e38041448e04805308340469528804f000c72280eb03da4564720817b1c8e0cac1888e1a803b37bc6f88de51782379a00ac0030e5a0ddc0164009801237bc0268de4801f000c13282631bd1002602180411c95000e59e87550e5e005406d80150006338c0d4868100120b0438b871d003a0cbc1958369003e38b46f28e490396005c0078943046e00fc192803b1c19005e71680170061007e396803916250076004872f003a0014043401d805600a200ac003002a1cbc0a3801d000a04aa00ec0090eaa1cbc6ef8409080e2b9c70a40158e5e051c001868105821cb400f8237002a0074061802716ca2664111800e804f007411b82c10eaa1d4c70580f525760cac1888369001e382402083552001005639781470eaa1d4c00a8e0b01ea05dc19583111c1100563978b6502e605f400a8e30803f007c01c8086803f01d439781470012009c00f856d041e38ec0be8e14804f1c5c38e914919c9007e00187550e5e051c01e85fb07e217dc4b280090e5a1d4c0ef945d005200cc00f9267065e009c15b8495274603dc12080d502560092013c72f028e1cb438c87170ea619fc35382d9014e090406a8026807b000c3aa872d0e321c5c37e84030bea1f440ef80b1295500ee3aa872f18662192015cdeb1c621d543978753007a05f40ed80f5021e02e2014ce310eaa1d4c6f5803d02fa01cc07a40038e5e001400180870eaa1cb4397822d00562c4c00b8de5235a03c456e812b1c19005e716832b0eaa1cbc0be80531c1a076c0b080b880071cb4589801700121d54396872f045a000ca7282d7095a12ac5738b5516ae15b4729401780121d54396872f018e031407d80ff01ee2b9c00b82d919c600a40438b131c5a3794018c05302fa01cc70640298eaa1cb43a980d5016e00a4018844b0eaa1d4c6fd8e3f1d3a05f40bb8b9501063892014ce571c8e02f4195401781f60314004872d065e3a2400b808701861a4c17d4017865e38c4954817d007a01cc95d40038e5a1c6438b8b6f1a1e0b7c0238003176900363968b048013003432185070e5e005c182800900aa058c024805b005214ac29383fd08060114074803b048e01047308e691cbe3994935847d24ba279c0be8e031956383a022c0651c5e38dc7198e3d1c7238d415681d908fa03b4a3f8823008900ee014805b0e5a002400680550a56100c1fe8527009201943218507045a390472a8e4d1c92392c728847d055a0164a3f4029809200a400b800900aa058c0b2830506d2003432185070eaa1c64397875300ba53c415b8ce3007614f402f8e2d1c1a060c6558aa3010e02dc06a405f8a7a1cbc020805f1c5e383c72e8183028e072c0d4894280bf07ec12e8247016a03a487e8e36807738ec7338e911ca603a4156803a80bb0f7c006405b8012003438c860c8093002400687190c1a00341ef805b002e002438b805502ca003438c871b29e2538415b879d2902002438c800d29e20adc00b805502c6059428387550e5e37dc29e8ddf028e2a8c9b880490819016e0048055001a190c283852b0a4e10246fc8de71bc637c46f6847d00d20ab420183d31bea016641180ce80ab002400b800d0e3a498a029c72d0e5e05f40bb8e0900e2386a01ec03d1c3d002600b800d0012014a007c087018609bc0074053802e08dc182802906d2141c1608053062201547498e3f1c4a072c02c8087003a030c0ae800f21de22fc3e287d904e20d5442840598eaa1d4c0bb81711bf641945ca4055802e014c188872d017a021c1168b131c5a386c0bb81711bca41947064053802e3a2405e802b8e5a08b4030401780a600e4396822d162638b45b787550e2e486c455801701ee03bc700802b137a267c0d68e2680a70034351872d045a0cac7448e4703222c4a014c029064e1cb4397822d1c8e013e0028b128053326438b871d00520ad44b84029992e545c65394dd0e5a08b43aa832f25525394718891d005200c2024c7190e2e02c4458400d8e5a0034353800d0e5a) (q (ReplayFast.packedGroup 5 0x1fc3c48841007650ec01585070c9a012c061801f002e3392015c0150e5a003c016800b0e321c5c8cb802b01322e8c5b39533173900ae007802d2876149c061801f00a638b2013c0150042009c38b802a8053005401080272876077438b802900571bd43af4029a28650ec00a80030ea61c0c080801a803b008401383f90eaa1cb4397875300520072013c0932876005400187530e0e1c0425f82bb01190076007802d07360084139801500061cbc3a9868107f21c0c35f8005004d004e010800f1bce002c6f88273002a1c6438b919700061d54396872f0ea6004c6fd801d07360fe438186bf000a009c01680298e0a450c23392f2804f1cb45e294eb1775007600a800b0e321c5c00791971bce37c40098dfb1be61d5439787531bde338c016801d1bfa1bd42308df5000a10ec5c6402199c61c74007802d16bd004e32480f2801f1cbc00a800f097612c439687170026001401390a904b2409c5be8021040a4b640158bf9187630b46328be1146e0b9c1d08050804f004c00a800f097e1c5c8548259005e143a009c7170ebe005400784bf28761c7415e8013012a00a2009d43b001e005425f82bd0dea000c396871d19c60cec0099039017a023458983771c5a389c7228e431c920dac56f4013803e395a007c00b002a1b7c001872d0e5e1d4c3bd87030d462c9460b8b47269a008401b81f9003e37947288e451c9a3ecc7218e4700ca11c414f83111c3639240ea8967013e43fc3c18439078e002472592a710120df4070400b802a000c396872f0ea6002c00783ed0e06004c592804f1bc9004e005800f07e237dc1f68df500061d5438e872f1bc617ec2f2837713ba4ad403189f6801f000c00580150e2e1c7439787530e0e37ec8d383eb009a37dc6f08ded0026379c192800f060e2562009d039002a000c3a980570e0d002e00a86df00061d4c02a800b07d60f8c1f68701004e004c7458e751c4203ac024817b22c21e1c3f888cb1c69004e00a80030ea6002c1f68701006639f4009826b04ca39145b58e588027015400583eb07c60fb40138003006638740bd8e73008602043bf87ad21b6011472c924b00260782022c0450015015e38082bd264a12b2019c043002a002c001875307da1c040758049006601fa024c26d009100ce3c3805500160fac1f183ed004e00cc022c01500061d4c1f68701057a0f8c1f589cb097e50ec2489325274100ce3f880150dbe00cc72e88cb1c5d00ce38e8717064a1fc407580150dbe0a8416a8369006605ec1948e1e80671fc400a86df01d60a8416a83690e3a1c5c1928031119650e470c4031864e39fa013c01500061b7c74b8e7b1d3a) (ReplayFast.packedGroup 4 0x494437a80130a0e0024007800b00061c7403192b5064e2c2c7428e711c5200047408e8308de0a8c0e880408023005400187530e0e12fc2d580058012005400587190e2e003c8cb943b0b5a000c3aa871d0e5e1c6c00884bf097612c43f7833d000a1d7c00b8b7d17261afc3b48595006a008c1bb801906b2257c4c24019802a004438b875f0dea002c38c800f232e1cbc0028b7d1d1a39743248e92802f50ec00a801109761fbc25884bf0e2e1d7c58f89788023005c001801506ee003c36f92df25520cbc0328e851ce239fc0008e3108de09840084017800600543a987032876025c24a80130baa1b5c06e807d00161cbc0808cd51639004e20b943b002a000c3a98703092a1afc3bd8681001e1cb43978005086e1c140168bbb178a2c4c35640098012004c66a943b0b16077404980150e2e1d4c485897911164aca009c013287600242c5848d002a3adc11d4013a87600242c5871700161c6c0098543034e234c00a80d30031004ea1d80090b16105c2d6872f0a92001401180131876024476040138e5e002420b943b0b5a06142c58015004615ec4318881000a021c00587190e2e003c8cb8b7d0a921cb4afb8ec1026254bc6784009a876077400a80030ea600840138703003604040098029003a00240058027081a000c007802d1616))) (q (ReplayFast.packedGroup 2 0x2429e8507024600e4397812b041e0004865925e801300e43968b131ca5001600087550e5e03c401c872d004900060008005001e1c7400480630061002600180011ce6003c72e82a11bda03ac01e80150dbe1cb4397836905aa1fb43c181ed248e00fc72480711c2500060018377287600142e780150022) (q (ReplayFast.packedGroup 1 0x52b2001c00312610016af38003800e231a000c0c10e5a08b401c800100061d543968753000a10141ff84090e0e432c235804716264b240064005800a) (ReplayFast.packedGroup 0 0x180050002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39600 : (runProg 6 (evenMask 217) (s39600,get4 s39600 0) p39600).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4198 := (m.poolC true [21, 28] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4277 := (m.poolC true [25, 42] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4593 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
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
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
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
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  intro h28 h30 h64 h76 h80 h84 h86 h90 h95 h100 h117 h124 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s39600 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3608,(R (R Z7737 u28 28) u95 95),(R u1 Z3 1)⟩,⟨(R u1 Z823 1),(R Z4582 u124 124),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1860 100),(R Z5228 u86 86),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u57 Z2512 57),Z6046,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R Z165 u36 36),Z3778,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R Z1070 u86 86),(R (R Z4796 u76 76) u90 90),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u7 Z1997 7),(R (R Z5325 u90 90) u124 124),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2666,(R Z6542 u28 28),Z2666,Z2666⟩⟩,⟨⟨(R Z386 u80 80),Z4094,(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R u30 Z1293 30),(R (R Z4935 u86 86) u124 124),(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨Z2186,Z5432,Z2186,Z2186⟩,⟨(R Z2926 u128 128),Z6897,(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨Z561,(R Z4275 u90 90),Z561,Z561⟩,⟨(R u1 Z1672 1),(R Z5110 u84 84),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2323,Z5740,Z2323,Z2323⟩,⟨Z3352,(R Z7249 u28 28),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3649,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z877,(R Z4665 u124 124),Z877,Z877⟩,⟨Z1888,(R Z5259 u86 86),Z1888,Z1888⟩,⟨(R (R Z2581 u54 54) u58 58),Z6202,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩⟩,⟨⟨Z270,Z3823,Z270,Z270⟩,⟨(R u7 Z1135 7),(R Z4835 u76 76),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2053 u36 36),(R Z5346 u90 90),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u100 Z2695 100),(R Z6721 u28 28),(R u100 Z2695 100),(R u100 Z2695 100)⟩⟩,⟨⟨Z436,(R Z4170 u84 84),Z436,Z436⟩,⟨Z1391,Z4959,Z1391,Z1391⟩,⟨Z2219,(R Z5477 u117 117),Z2219,Z2219⟩,⟨(R u121 Z2956 121),Z6990,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z646,(R (R Z4299 u90 90) u117 117),Z646,Z646⟩,⟨Z1729,(R Z5162 u84 84),Z1729,Z1729⟩,⟨(R u126 Z2388 126),(R Z5772 u124 124),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3390,(R (R Z7449 u28 28) u80 80),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3696,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z935,(R (R (R Z4751 u76 76) u84 84) u86 86),Z935,Z935⟩,⟨Z1937,(R Z5279 u86 86),Z1937,Z1937⟩,⟨Z2612,Z6350,Z2612,Z2612⟩⟩,⟨⟨(R u71 Z318 71),Z3863,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1182,(R Z4869 u76 76),Z1182,Z1182⟩,⟨Z2076,(R Z5377 u90 90),Z2076,Z2076⟩,⟨Z2826,Z6793,Z2826,Z2826⟩⟩,⟨⟨Z484,(R Z4213 u86 86),Z484,Z484⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5038 u117 117),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2238,Z5551,Z2238,Z2238⟩,⟨(R u127 (R u121 Z3056 121) 127),(R Z7080 u80 80),(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨(R Z703 u94 94),(R Z4364 u124 124),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1755,(R (R Z5185 u84 84) u124 124),Z1755,Z1755⟩,⟨Z2429,Z5818,Z2429,Z2429⟩,⟨Z3469,(R Z7530 u28 28),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3735,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z976,(R (R Z4778 u76 76) u86 86),Z976,Z976⟩,⟨Z1971,(R (R Z5299 u86 86) u117 117),Z1971,Z1971⟩,⟨Z2647,Z6422,Z2647,Z2647⟩⟩,⟨⟨(R u7 Z335 7),(R Z3994 u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1233 u84 84),(R (R (R Z4899 u76 76) u117 117) u124 124),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R u121 Z2125 121),(R (R Z5395 u90 90) u124 124),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2884,(R Z6846 u28 28),Z2884,Z2884⟩⟩,⟨⟨Z531,(R (R Z4246 u86 86) u124 124),Z531,Z531⟩,⟨Z1574,(R (R Z5075 u84 84) u90 90),Z1574,Z1574⟩,⟨(R Z2266 u36 36),Z5618,(R Z2266 u36 36),(R Z2266 u36 36)⟩,⟨(R (R u127 (R (R Z3260 u95 95) u125 125) 127) u128 128),(R Z7118 u28 28),(R (R u127 (R (R Z3260 u95 95) u125 125) 127) u128 128),(R (R u127 (R (R Z3260 u95 95) u125 125) 127) u128 128)⟩⟩,⟨⟨(R (R Z754 u80 80) u95 95),Z4446,(R (R Z754 u80 80) u95 95),(R (R Z754 u80 80) u95 95)⟩,⟨Z1817,(R (R (R Z5206 u86 86) u90 90) u124 124),Z1817,Z1817⟩,⟨Z2461,Z5962,Z2461,Z2461⟩,⟨Z3521,Z7628,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3613,(R Z7746 u28 28),(R u1 Z7 1)⟩,⟨(R u65 Z845 65),(R Z4614 u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u100 Z1864 100),(R (R Z5233 u86 86) u124 124),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u57 Z2521 57),Z6102,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3786,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1077,(R Z4806 u76 76),Z1077,Z1077⟩,⟨(R u71 Z2013 71),(R Z5332 u90 90),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2671,(R Z6562 u28 28),Z2671,Z2671⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z4123 u84 84) u86 86),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R Z1364 u28 28),(R Z4942 u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2194,Z5436,Z2194,Z2194⟩,⟨(R u57 Z2939 57),Z6919,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z615,(R Z4279 u90 90),Z615,Z615⟩,⟨(R u65 Z1692 65),(R (R Z5125 u84 84) u124 124),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2334,(R Z5750 u124 124),Z2334,Z2334⟩,⟨Z3359,(R Z7254 u28 28),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3665,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z885,(R Z4702 u124 124),Z885,Z885⟩,⟨Z1898,(R (R Z5264 u86 86) u117 117),Z1898,Z1898⟩,⟨Z2589,(R Z6254 u28 28),Z2589,Z2589⟩⟩,⟨⟨Z295,Z3829,Z295,Z295⟩,⟨(R u7 Z1143 7),(R Z4853 u76 76),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2058,(R (R Z5350 u90 90) u124 124),Z2058,Z2058⟩,⟨Z2735,Z6735,Z2735,Z2735⟩⟩,⟨⟨Z450,(R (R Z4189 u86 86) u90 90),Z450,Z450⟩,⟨(R (R (R Z1443 u76 76) u90 90) u124 124),Z4968,(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R (R Z1443 u76 76) u90 90) u124 124)⟩,⟨Z2223,Z5483,Z2223,Z2223⟩,⟨(R u121 Z2963 121),(R Z6996 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z652,(R (R Z4306 u90 90) u124 124),Z652,Z652⟩,⟨(R Z1736 u36 36),(R Z5169 u84 84),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u126 Z2394 126),(R Z5781 u124 124),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3417,(R Z7491 u28 28),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3712,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z942,(R (R Z4761 u76 76) u84 84),Z942,Z942⟩,⟨Z1952,(R (R Z5283 u86 86) u124 124),Z1952,Z1952⟩,⟨Z2623,(R Z6366 u95 95),Z2623,Z2623⟩⟩,⟨⟨(R u71 Z322 71),Z3875,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1195,(R Z4873 u76 76),Z1195,Z1195⟩,⟨(R u57 Z2089 57),(R Z5382 u90 90),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2848,Z6805,Z2848,Z2848⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4219 u86 86),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u62 (R u30 Z1509 30) 62),(R Z5049 u124 124),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨Z2242,(R Z5575 u124 124),Z2242,Z2242⟩,⟨(R u121 Z3060 121),(R Z7085 u28 28),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u7 Z710 7),Z4391,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1765,(R (R Z5193 u86 86) u90 90),Z1765,Z1765⟩,⟨(R u127 Z2435 127),Z5838,(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3475,(R Z7578 u28 28),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3750,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z983,(R (R (R Z4782 u76 76) u86 86) u124 124),Z983,Z983⟩,⟨Z1975,(R (R (R Z5308 u86 86) u117 117) u124 124),Z1975,Z1975⟩,⟨Z2652,Z6438,Z2652,Z2652⟩⟩,⟨⟨(R u7 Z339 7),(R Z4012 u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u57 Z1242 57),(R Z4915 u84 84),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2136,(R Z5400 u90 90),Z2136,Z2136⟩,⟨(R (R Z2899 u54 54) u64 64),Z6885,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R Z541 u76 76),(R Z4255 u90 90),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1606,(R (R Z5080 u84 84) u90 90),Z1606,Z1606⟩,⟨(R u100 Z2273 100),(R Z5623 u124 124),(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3318,Z7146,Z3318,Z3318⟩⟩,⟨⟨Z771,(R Z4462 u124 124),Z771,Z771⟩,⟨(R u100 Z1848 100),(R Z5212 u86 86),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R (R Z2477 u46 46) u64 64),Z5986,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3545,(R Z7645 u28 28),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3633,(R Z7753 u28 28),(R u1 Z14 1)⟩,⟨(R u65 Z853 65),(R Z4635 u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u100 Z1868 100),(R Z5239 u86 86),(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R u121 Z2541 121),(R Z6130 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3801,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1082,(R Z4817 u76 76),Z1082,Z1082⟩,⟨(R u71 Z2021 71),(R (R Z5336 u90 90) u117 117),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2679,(R Z6586 u95 95),Z2679,Z2679⟩⟩,⟨⟨(R u65 Z418 65),(R Z4136 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1375,(R Z4946 u90 90),Z1375,Z1375⟩,⟨Z2204,(R Z5462 u124 124),Z2204,Z2204⟩,⟨(R u57 Z2946 57),Z6953,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z625,(R Z4284 u90 90),Z625,Z625⟩,⟨(R u65 Z1700 65),(R Z5150 u84 84),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2344 u125 125),Z5756,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3376,(R Z7322 u28 28),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3672,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z4735 u76 76) u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1920 u117 117),(R Z5269 u86 86),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2596,(R (R Z6310 u28 28) u80 80),Z2596,Z2596⟩⟩,⟨⟨(R u7 Z304 7),Z3837,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1149 7),(R Z4860 u76 76),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u100 Z2068 100),(R Z5366 u90 90),(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6746,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z456,(R Z4194 u86 86),Z456,Z456⟩,⟨Z1447,Z4984,Z1447,Z1447⟩,⟨Z2228,(R Z5497 u124 124),Z2228,Z2228⟩,⟨Z3018,(R Z7038 u80 80),Z3018,Z3018⟩⟩,⟨⟨Z663,Z4318,Z663,Z663⟩,⟨Z1743,(R Z5175 u84 84),Z1743,Z1743⟩,⟨Z2408,Z5796,Z2408,Z2408⟩,⟨Z3427,(R Z7512 u28 28),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3719,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z964 u84 84),(R (R (R Z4766 u76 76) u84 84) u124 124),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1957,(R Z5289 u86 86),Z1957,Z1957⟩,⟨Z2632,Z6382,Z2632,Z2632⟩⟩,⟨⟨(R u71 Z327 71),(R Z3976 u76 76),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1205,(R Z4883 u76 76),Z1205,Z1205⟩,⟨(R u57 Z2100 57),(R (R Z5386 u90 90) u117 117),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u127 Z2856 127),Z6817,(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨Z497,(R Z4226 u86 86),Z497,Z497⟩,⟨(R u62 (R u30 Z1516 30) 62),(R (R Z5062 u84 84) u86 86),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨Z2248,Z5608,Z2248,Z2248⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z7090,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z719 7),(R Z4407 u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1789 u36 36),(R (R Z5198 u86 86) u90 90),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2440,(R Z5850 u124 124),Z2440,Z2440⟩,⟨Z3501,(R Z7590 u28 28),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3757,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z995 u28 28),(R (R Z4788 u76 76) u90 90),(R Z995 u28 28),(R Z995 u28 28)⟩,⟨(R u7 Z1984 7),(R Z5316 u90 90),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2658,(R Z6494 u28 28),Z2658,Z2658⟩⟩,⟨⟨(R u7 Z343 7),(R Z4030 u76 76),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u57 Z1251 57),(R (R Z4921 u86 86) u90 90),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R (R Z2159 u46 46) u58 58),(R (R Z5406 u90 90) u124 124),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z2907,Z6889,Z2907,Z2907⟩⟩,⟨⟨Z547,(R Z4261 u90 90),Z547,Z547⟩,⟨(R (R (R Z1653 u80 80) u94 94) u95 95),(R (R (R Z5084 u84 84) u90 90) u117 117),(R (R (R Z1653 u80 80) u94 94) u95 95),(R (R (R Z1653 u80 80) u94 94) u95 95)⟩,⟨Z2306,(R Z5636 u124 124),Z2306,Z2306⟩,⟨Z3323,Z7168,Z3323,Z3323⟩⟩,⟨⟨Z779,(R Z4548 u124 124),Z779,Z779⟩,⟨(R u100 Z1852 100),(R Z5216 u86 86),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨Z2485,Z6002,Z2485,Z2485⟩,⟨Z3550,(R Z7689 u28 28),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3642,(R Z7764 u28 28),(R u1 Z18 1)⟩,⟨Z864,Z4654,Z864,Z864⟩,⟨Z1873,(R (R Z5243 u86 86) u117 117),Z1873,Z1873⟩,⟨(R Z2556 u117 117),(R Z6174 u80 80),(R Z2556 u117 117),(R Z2556 u117 117)⟩⟩,⟨⟨Z247,Z3808,Z247,Z247⟩,⟨(R u30 Z1090 30),(R Z4829 u76 76),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨Z2038,(R Z5342 u90 90),Z2038,Z2038⟩,⟨(R Z2690 u36 36),Z6658,(R Z2690 u36 36),(R Z2690 u36 36)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4161 u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1387,(R (R Z4950 u90 90) u124 124),Z1387,Z1387⟩,⟨Z2212,Z5473,Z2212,Z2212⟩,⟨(R u121 Z2951 121),(R Z6972 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z632,(R Z4290 u90 90),Z632,Z632⟩,⟨Z1706,(R (R Z5155 u84 84) u124 124),Z1706,Z1706⟩,⟨(R u126 Z2380 126),Z5768,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3384,(R (R Z7413 u28 28) u80 80),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3690,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z921,(R Z4746 u76 76),Z921,Z921⟩,⟨Z1924,(R Z5274 u86 86),Z1924,Z1924⟩,⟨Z2607,(R Z6330 u80 80),Z2607,Z2607⟩⟩,⟨⟨(R u7 Z314 7),Z3859,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1167 71),(R (R Z4864 u76 76) u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2072,(R Z5373 u90 90),Z2072,Z2072⟩,⟨(R u126 Z2812 126),Z6762,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z461,(R Z4201 u86 86),Z461,Z461⟩,⟨Z1490,(R Z5017 u117 117),Z1490,Z1490⟩,⟨Z2234,(R Z5506 u124 124),Z2234,Z2234⟩,⟨(R u57 Z3032 57),Z7051,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z696,(R Z4354 u117 117),Z696,Z696⟩,⟨(R u100 Z1750 100),(R Z5180 u84 84),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R Z2425 u63 63),(R Z5805 u124 124),(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3443,(R Z7524 u28 28),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3727,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z969,(R (R Z4774 u76 76) u86 86),Z969,Z969⟩,⟨Z1963,(R (R Z5294 u86 86) u117 117),Z1963,Z1963⟩,⟨Z2643,Z6406,Z2643,Z2643⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z3986 u76 76) u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1228,(R Z4889 u76 76),Z1228,Z1228⟩,⟨(R u121 Z2117 121),(R Z5391 u90 90),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u127 Z2868 127),Z6838,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨Z514,(R Z4231 u86 86),Z514,Z514⟩,⟨Z1554,(R (R (R Z5069 u84 84) u86 86) u117 117),Z1554,Z1554⟩,⟨Z2255,(R Z5613 u117 117),Z2255,Z2255⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R Z7097 u28 28),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u7 Z725 7),Z4425,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u100 Z1794 100),(R (R Z5202 u86 86) u90 90),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R u127 Z2446 127),(R (R Z5858 u117 117) u124 124),(R u127 Z2446 127),(R u127 Z2446 127)⟩,⟨Z3512,(R Z7594 u28 28),Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z158,Z3762,Z158,Z158⟩,⟨Z1044,(R (R Z4792 u76 76) u90 90),Z1044,Z1044⟩,⟨(R u7 Z1992 7),(R Z5321 u90 90),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2662,Z6514,Z2662,Z2662⟩⟩,⟨⟨(R u71 Z364 71),(R Z4060 u90 90),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u121 Z1277 121),(R Z4929 u86 86),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2177,(R (R (R Z5413 u90 90) u117 117) u124 124),Z2177,Z2177⟩,⟨Z2914,Z6893,Z2914,Z2914⟩⟩,⟨⟨Z553,(R Z4270 u90 90),Z553,Z553⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),(R Z5095 u84 84),(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R Z5648 u117 117) u124 124),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3335,(R Z7200 u80 80),Z3335,Z3335⟩⟩,⟨⟨Z811,Z4566,Z811,Z811⟩,⟨(R u100 Z1856 100),(R (R Z5220 u86 86) u124 124),(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R (R Z2505 u80 80) u128 128),Z6018,(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,⟨Z3568,(R Z7695 u28 28),Z3568,Z3568⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3609,(R (R Z7739 u28 28) u95 95),(R u1 Z4 1)⟩,⟨(R u1 Z828 1),(R Z4584 u124 124),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u100 Z1861 100),(R Z5229 u86 86),(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨(R u57 Z2515 57),Z6050,(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨(R Z166 u36 36),Z3780,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨(R (R Z1072 u86 86) u117 117),(R (R (R Z4797 u76 76) u90 90) u124 124),(R (R Z1072 u86 86) u117 117),(R (R Z1072 u86 86) u117 117)⟩,⟨(R u71 Z2007 71),(R Z5327 u90 90),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2667,(R Z6546 u28 28),Z2667,Z2667⟩⟩,⟨⟨Z387,Z4099,Z387,Z387⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z4938 u90 90),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2187,Z5433,Z2187,Z2187⟩,⟨(R Z2928 u128 128),Z6898,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨Z564,(R Z4276 u90 90),Z564,Z564⟩,⟨(R u1 Z1674 1),(R Z5112 u84 84),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2325,(R Z5741 u124 124),Z2325,Z2325⟩,⟨Z3353,(R Z7250 u28 28),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3651,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z879,(R Z4666 u124 124),Z879,Z879⟩,⟨Z1893,(R Z5260 u86 86),Z1893,Z1893⟩,⟨(R (R Z2582 u54 54) u58 58),Z6210,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩⟩,⟨⟨Z271,Z3824,Z271,Z271⟩,⟨(R u7 Z1137 7),(R (R Z4836 u76 76) u124 124),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2055 u36 36),(R Z5347 u90 90),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u100 Z2698 100),Z6731,(R u100 Z2698 100),(R u100 Z2698 100)⟩⟩,⟨⟨Z440,(R Z4177 u84 84),Z440,Z440⟩,⟨(R Z1392 u95 95),(R Z4962 u117 117),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2220,Z5478,Z2220,Z2220⟩,⟨(R u121 Z2957 121),(R Z6993 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z647,(R (R Z4300 u90 90) u117 117),Z647,Z647⟩,⟨Z1732,(R (R Z5163 u84 84) u124 124),Z1732,Z1732⟩,⟨(R u126 Z2390 126),Z5774,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3412,(R (R Z7450 u28 28) u80 80),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3707,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z938,(R (R (R Z4752 u76 76) u84 84) u90 90),Z938,Z938⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5280 u86 86),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2613,Z6354,Z2613,Z2613⟩⟩,⟨⟨(R u71 Z319 71),Z3864,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1184,(R Z4870 u76 76),Z1184,Z1184⟩,⟨Z2080,(R (R Z5378 u90 90) u117 117),Z2080,Z2080⟩,⟨Z2828,Z6795,Z2828,Z2828⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4214 u86 86),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R (R Z1499 u95 95) u125 125),(R Z5043 u117 117),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,⟨Z2239,Z5556,Z2239,Z2239⟩,⟨(R u127 (R u121 Z3057 121) 127),Z7082,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),Z4370,(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨Z1756,(R (R Z5187 u84 84) u117 117),Z1756,Z1756⟩,⟨(R u127 Z2430 127),Z5825,(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3470,Z7562,Z3470,Z3470⟩⟩⟩,⟨⟨⟨Z87,Z3737,Z87,Z87⟩,⟨Z977,(R (R Z4779 u76 76) u86 86),Z977,Z977⟩,⟨Z1972,(R Z5300 u86 86),Z1972,Z1972⟩,⟨Z2648,Z6426,Z2648,Z2648⟩⟩,⟨⟨(R u7 Z336 7),(R Z3997 u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1234 u84 84) u86 86),(R (R Z4901 u76 76) u124 124),(R (R Z1234 u84 84) u86 86),(R (R Z1234 u84 84) u86 86)⟩,⟨(R u121 Z2126 121),(R Z5397 u90 90),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2885,(R Z6847 u28 28),Z2885,Z2885⟩⟩,⟨⟨Z535,(R (R Z4247 u86 86) u124 124),Z535,Z535⟩,⟨(R Z1577 u63 63),(R (R Z5077 u84 84) u90 90),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R Z2267 u36 36),Z5619,(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨(R (R u127 (R (R Z3261 u95 95) u125 125) 127) u128 128),(R Z7133 u28 28),(R (R u127 (R (R Z3261 u95 95) u125 125) 127) u128 128),(R (R u127 (R (R Z3261 u95 95) u125 125) 127) u128 128)⟩⟩,⟨⟨Z761,Z4450,Z761,Z761⟩,⟨(R u100 Z1845 100),(R Z5208 u86 86),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2463,(R Z5970 u80 80),Z2463,Z2463⟩,⟨Z3522,Z7632,Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3619,(R Z7747 u28 28),(R u1 Z9 1)⟩,⟨(R u65 Z847 65),(R Z4616 u124 124),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u100 Z1865 100),(R Z5236 u86 86),(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨(R u57 Z2522 57),(R Z6110 u80 80),(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3789,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u30 Z1078 30),(R (R Z4809 u76 76) u117 117),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R u71 Z2016 71),(R Z5333 u90 90),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2673,(R Z6570 u95 95),Z2673,Z2673⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4126 u84 84) u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1365 u28 28),(R Z4943 u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2196,Z5437,Z2196,Z2196⟩,⟨(R u57 Z2940 57),Z6925,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z620,(R Z4281 u90 90),Z620,Z620⟩,⟨(R u65 Z1694 65),(R Z5143 u84 84),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2336,Z5753,Z2336,Z2336⟩,⟨Z3372,(R Z7255 u28 28),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3666,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R (R Z911 u84 84) u86 86) u90 90),(R Z4711 u117 117),(R (R (R Z911 u84 84) u86 86) u90 90),(R (R (R Z911 u84 84) u86 86) u90 90)⟩,⟨Z1899,(R Z5265 u86 86),Z1899,Z1899⟩,⟨Z2590,Z6286,Z2590,Z2590⟩⟩,⟨⟨(R Z296 u86 86),Z3830,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R u7 Z1145 7),(R Z4854 u76 76),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u100 Z2061 100),(R Z5363 u90 90),(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨Z2738,Z6737,Z2738,Z2738⟩⟩,⟨⟨Z452,(R (R Z4190 u86 86) u90 90),Z452,Z452⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124),Z4976,(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124)⟩,⟨Z2224,(R Z5484 u117 117),Z2224,Z2224⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z6999 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z653,(R (R Z4307 u90 90) u124 124),Z653,Z653⟩,⟨(R Z1738 u36 36),(R (R Z5170 u84 84) u124 124),(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨Z2396,(R Z5786 u124 124),Z2396,Z2396⟩,⟨Z3420,Z7499,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3713,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z943,(R (R Z4762 u76 76) u84 84),Z943,Z943⟩,⟨Z1953,(R Z5285 u86 86),Z1953,Z1953⟩,⟨Z2625,Z6370,Z2625,Z2625⟩⟩,⟨⟨(R u71 Z324 71),Z3881,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1197,(R (R Z4874 u76 76) u124 124),Z1197,Z1197⟩,⟨(R u57 Z2095 57),(R Z5383 u90 90),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z2849 u63 63),Z6807,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R Z491 u90 90),(R Z4222 u86 86),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u62 (R u30 Z1510 30) 62),(R (R (R Z5057 u84 84) u86 86) u90 90),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨Z2243,(R (R Z5582 u117 117) u124 124),Z2243,Z2243⟩,⟨(R (R Z3092 u58 58) u64 64),Z7087,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z713 7),Z4394,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1779,(R (R Z5194 u86 86) u90 90),Z1779,Z1779⟩,⟨(R u127 Z2437 127),(R Z5839 u117 117),(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3488,Z7586,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3753,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z986,(R (R Z4784 u76 76) u90 90),Z986,Z986⟩,⟨Z1976,(R (R Z5310 u86 86) u124 124),Z1976,Z1976⟩,⟨Z2655,Z6442,Z2655,Z2655⟩⟩,⟨⟨(R u7 Z340 7),(R Z4014 u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u57 Z1244 57),(R Z4916 u84 84),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2145,(R (R Z5401 u90 90) u124 124),Z2145,Z2145⟩,⟨(R (R Z2900 u54 54) u64 64),(R Z6886 u80 80),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R Z543 u76 76),(R Z4258 u90 90),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1614,(R (R Z5081 u84 84) u90 90),Z1614,Z1614⟩,⟨(R u100 Z2279 100),Z5626,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3319,Z7147,Z3319,Z3319⟩⟩,⟨⟨Z773,Z4526,Z773,Z773⟩,⟨(R u100 Z1849 100),(R Z5213 u86 86),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z5990 u28 28),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3546,(R Z7650 u28 28),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3635,(R Z7754 u28 28),(R u1 Z15 1)⟩,⟨(R u65 Z854 65),(R Z4644 u124 124),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u100 Z1869 100),(R Z5240 u86 86),(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨(R u121 Z2542 121),(R Z6134 u95 95),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3803,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u30 Z1084 30),(R Z4819 u76 76),(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨(R u71 Z2022 71),(R Z5337 u90 90),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2681,(R Z6594 u95 95),Z2681,Z2681⟩⟩,⟨⟨(R u65 Z421 65),(R Z4138 u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1376,(R Z4947 u90 90),Z1376,Z1376⟩,⟨Z2206,Z5466,Z2206,Z2206⟩,⟨(R u57 Z2947 57),Z6957,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z628,(R Z4286 u90 90),Z628,Z628⟩,⟨(R u65 Z1701 65),(R Z5151 u84 84),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2345 u125 125),Z5758,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3378,(R Z7333 u28 28),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3675,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z915 u86 86) u90 90),(R Z4741 u76 76),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨(R Z1921 u117 117),(R Z5270 u86 86),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨Z2599,(R (R Z6314 u80 80) u95 95),Z2599,Z2599⟩⟩,⟨⟨(R u7 Z305 7),Z3840,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1158 71),(R Z4861 u76 76),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u100 Z2069 100),(R (R Z5369 u90 90) u117 117),(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6749 u80 80),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z458,(R Z4198 u86 86),Z458,Z458⟩,⟨(R u30 Z1453 30),(R Z4987 u117 117),(R u30 Z1453 30),(R u30 Z1453 30)⟩,⟨Z2230,(R Z5499 u117 117),Z2230,Z2230⟩,⟨(R u57 Z3020 57),Z7039,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u30 Z664 30),Z4335,(R u30 Z664 30),(R u30 Z664 30)⟩,⟨Z1744,(R (R Z5176 u84 84) u124 124),Z1744,Z1744⟩,⟨Z2412,Z5799,Z2412,Z2412⟩,⟨Z3428,Z7517,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3722,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z966 u84 84),(R (R (R Z4768 u76 76) u86 86) u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1959,(R (R Z5290 u86 86) u124 124),Z1959,Z1959⟩,⟨Z2635,Z6386,Z2635,Z2635⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z3982 u76 76) u86 86),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1206,(R Z4884 u76 76),Z1206,Z1206⟩,⟨(R u57 Z2102 57),(R Z5387 u90 90),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z2858,(R Z6819 u28 28),Z2858,Z2858⟩⟩,⟨⟨Z500,(R Z4227 u86 86),Z500,Z500⟩,⟨(R u62 (R u30 Z1518 30) 62),(R (R Z5065 u84 84) u86 86),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2249,Z5609,Z2249,Z2249⟩,⟨(R u126 Z3204 126),Z7092,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 Z720 7),(R Z4408 u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1790 u36 36),(R (R Z5199 u86 86) u90 90),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R u127 Z2441 127),Z5854,(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3503,(R Z7591 u28 28),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3758,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1023,(R (R Z4789 u76 76) u90 90),Z1023,Z1023⟩,⟨(R u7 Z1986 7),(R Z5317 u90 90),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2659,(R Z6498 u95 95),Z2659,Z2659⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4042 u76 76) u124 124),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1256,(R Z4923 u86 86),Z1256,Z1256⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R Z5408 u90 90) u117 117),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z2908,Z6890,Z2908,Z2908⟩⟩,⟨⟨Z548,(R Z4262 u90 90),Z548,Z548⟩,⟨(R (R (R Z1654 u94 94) u95 95) u128 128),(R (R Z5085 u84 84) u90 90),(R (R (R Z1654 u94 94) u95 95) u128 128),(R (R (R Z1654 u94 94) u95 95) u128 128)⟩,⟨Z2310,Z5638,Z2310,Z2310⟩,⟨Z3326,Z7170,Z3326,Z3326⟩⟩,⟨⟨Z780,Z4554,Z780,Z780⟩,⟨(R u100 Z1853 100),(R Z5217 u86 86),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R Z2501 u128 128),Z6006,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3551,(R Z7690 u28 28),Z3551,Z3551⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3644,(R Z7766 u28 28),(R u65 Z19 65)⟩,⟨Z868,Z4656,Z868,Z868⟩,⟨Z1874,(R Z5244 u86 86),Z1874,Z1874⟩,⟨Z2560,Z6178,Z2560,Z2560⟩⟩,⟨⟨Z267,Z3809,Z267,Z267⟩,⟨(R Z1099 u54 54),(R Z4831 u76 76),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨Z2044,(R Z5343 u90 90),Z2044,Z2044⟩,⟨(R Z2691 u36 36),Z6674,(R Z2691 u36 36),(R Z2691 u36 36)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4162 u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1388 u95 95),Z4953,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2213,Z5474,Z2213,Z2213⟩,⟨(R u121 Z2952 121),Z6976,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z635,(R Z4291 u90 90),Z635,Z635⟩,⟨Z1712,(R Z5158 u84 84),Z1712,Z1712⟩,⟨(R u126 Z2382 126),Z5769,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3385,(R Z7418 u80 80),Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z35,Z3691,Z35,Z35⟩,⟨Z922,(R (R Z4747 u76 76) u117 117),Z922,Z922⟩,⟨Z1925,(R (R Z5275 u86 86) u124 124),Z1925,Z1925⟩,⟨Z2608,(R Z6334 u80 80),Z2608,Z2608⟩⟩,⟨⟨(R u7 Z315 7),Z3860,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1171 71),(R Z4865 u76 76),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u100 Z2073 100),(R Z5374 u90 90),(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R u126 Z2815 126),(R (R Z6783 u28 28) u80 80),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z462,(R Z4203 u86 86),Z462,Z462⟩,⟨(R (R (R Z1495 u94 94) u95 95) u125 125),Z5018,(R (R (R Z1495 u94 94) u95 95) u125 125),(R (R (R Z1495 u94 94) u95 95) u125 125)⟩,⟨Z2235,Z5513,Z2235,Z2235⟩,⟨(R u57 Z3033 57),Z7054,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R Z4355 u117 117),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R u100 Z1752 100),(R (R Z5181 u84 84) u124 124),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R Z2426 u63 63),Z5808,(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3445,(R Z7526 u28 28),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3729,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z971,(R (R Z4775 u76 76) u86 86),Z971,Z971⟩,⟨Z1965,(R Z5295 u86 86),Z1965,Z1965⟩,⟨Z2644,(R Z6410 u28 28),Z2644,Z2644⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z3987 u76 76) u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1229 u84 84) u86 86),(R Z4891 u76 76),(R (R Z1229 u84 84) u86 86),(R (R Z1229 u84 84) u86 86)⟩,⟨(R u121 Z2119 121),(R Z5392 u90 90),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u127 Z2869 127),(R Z6841 u28 28),(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨Z515,(R Z4235 u86 86),Z515,Z515⟩,⟨Z1555,(R (R Z5070 u84 84) u86 86),Z1555,Z1555⟩,⟨Z2258,Z5614,Z2258,Z2258⟩,⟨(R u127 Z3254 127),Z7107,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u71 Z742 71),Z4434,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u100 Z1796 100),(R (R Z5203 u86 86) u90 90),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2449,(R Z5860 u124 124),Z2449,Z2449⟩,⟨Z3515,(R Z7595 u28 28),Z3515,Z3515⟩⟩⟩,⟨⟨⟨Z162,Z3763,Z162,Z162⟩,⟨Z1046,(R (R Z4793 u76 76) u90 90),Z1046,Z1046⟩,⟨(R u7 Z1993 7),(R Z5322 u90 90),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2663,Z6518,Z2663,Z2663⟩⟩,⟨⟨(R u71 Z366 71),Z4070,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 Z1279 121),(R Z4931 u86 86),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2180,(R (R Z5415 u90 90) u124 124),Z2180,Z2180⟩,⟨Z2917,Z6894,Z2917,Z2917⟩⟩,⟨⟨Z555,(R Z4271 u90 90),Z555,Z555⟩,⟨Z1659,(R (R Z5098 u84 84) u117 117),Z1659,Z1659⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5650 u124 124),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3337,(R Z7205 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R u1 Z814 1),Z4567,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 Z1857 100),(R Z5222 u86 86),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R (R Z2506 u80 80) u128 128),Z6022,(R (R Z2506 u80 80) u128 128),(R (R Z2506 u80 80) u128 128)⟩,⟨Z3572,(R Z7696 u28 28),Z3572,Z3572⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3610,(R Z7742 u28 28),(R u1 Z5 1)⟩,⟨(R u65 Z840 65),Z4593,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u100 Z1862 100),(R Z5230 u86 86),(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R u57 Z2516 57),Z6054,(R u57 Z2516 57),(R u57 Z2516 57)⟩⟩,⟨⟨(R u100 Z180 100),Z3782,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R (R Z1073 u86 86) u117 117),(R Z4800 u76 76),(R (R Z1073 u86 86) u117 117),(R (R Z1073 u86 86) u117 117)⟩,⟨(R u71 Z2010 71),(R Z5329 u90 90),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2668,(R Z6550 u28 28),Z2668,Z2668⟩⟩,⟨⟨(R u1 Z389 1),(R Z4107 u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1341,(R Z4939 u90 90),Z1341,Z1341⟩,⟨Z2188,Z5434,Z2188,Z2188⟩,⟨(R Z2929 u128 128),Z6899,(R Z2929 u128 128),(R Z2929 u128 128)⟩⟩,⟨⟨Z599,(R Z4277 u90 90),Z599,Z599⟩,⟨(R u1 Z1675 1),(R Z5119 u84 84),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2330,Z5744,Z2330,Z2330⟩,⟨Z3355,(R Z7251 u28 28),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3661,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z882,(R Z4679 u117 117),Z882,Z882⟩,⟨Z1894,(R Z5261 u86 86),Z1894,Z1894⟩,⟨(R (R Z2585 u54 54) u58 58),Z6226,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨Z288,Z3825,Z288,Z288⟩,⟨(R u7 Z1139 7),(R Z4850 u76 76),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2056 u36 36),(R (R Z5348 u90 90) u117 117),(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨(R u100 Z2704 100),(R Z6733 u80 80),(R u100 Z2704 100),(R u100 Z2704 100)⟩⟩,⟨⟨Z443,(R Z4179 u84 84),Z443,Z443⟩,⟨(R Z1393 u95 95),(R Z4964 u124 124),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2221,(R Z5479 u124 124),Z2221,Z2221⟩,⟨(R u121 Z2961 121),(R Z6994 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z649,(R Z4303 u90 90),Z649,Z649⟩,⟨(R Z1734 u36 36),(R Z5166 u84 84),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u126 Z2391 126),Z5776,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3413,(R (R Z7451 u28 28) u80 80),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3708,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z940,(R (R Z4759 u76 76) u84 84),Z940,Z940⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R Z5281 u86 86) u117 117),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2619,Z6358,Z2619,Z2619⟩⟩,⟨⟨(R u71 Z320 71),Z3866,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1189,(R Z4871 u76 76),Z1189,Z1189⟩,⟨Z2083,(R Z5379 u90 90),Z2083,Z2083⟩,⟨Z2832,(R Z6796 u28 28),Z2832,Z2832⟩⟩,⟨⟨(R Z488 u76 76),(R Z4215 u86 86),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u62 (R u30 Z1504 30) 62),Z5044,(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨Z2240,Z5572,Z2240,Z2240⟩,⟨(R u121 Z3058 121),Z7083,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z705,Z4382,Z705,Z705⟩,⟨Z1758,(R (R (R Z5188 u84 84) u117 117) u124 124),Z1758,Z1758⟩,⟨Z2431,(R Z5826 u124 124),Z2431,Z2431⟩,⟨Z3471,Z7566,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3738,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z980,(R (R (R Z4780 u76 76) u86 86) u117 117),Z980,Z980⟩,⟨Z1973,(R (R Z5301 u86 86) u124 124),Z1973,Z1973⟩,⟨Z2649,Z6430,Z2649,Z2649⟩⟩,⟨⟨(R u7 Z337 7),(R Z3998 u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1235,(R (R Z4904 u84 84) u86 86),Z1235,Z1235⟩,⟨(R u121 Z2128 121),(R Z5398 u90 90),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2888,Z6883,Z2888,Z2888⟩⟩,⟨⟨Z538,(R (R Z4248 u86 86) u124 124),Z538,Z538⟩,⟨(R Z1578 u63 63),(R (R Z5078 u84 84) u90 90),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2269,(R Z5621 u117 117),Z2269,Z2269⟩,⟨(R u127 (R (R Z3263 u95 95) u125 125) 127),(R Z7135 u28 28),(R u127 (R (R Z3263 u95 95) u125 125) 127),(R u127 (R (R Z3263 u95 95) u125 125) 127)⟩⟩,⟨⟨Z765,(R Z4454 u117 117),Z765,Z765⟩,⟨(R u100 Z1846 100),(R Z5209 u86 86),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2472,Z5974,Z2472,Z2472⟩,⟨Z3524,(R Z7633 u28 28),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3620,(R Z7751 u28 28),(R u1 Z12 1)⟩,⟨(R u65 Z849 65),Z4622,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u100 Z1866 100),(R Z5237 u86 86),(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R u57 Z2525 57),Z6114,(R u57 Z2525 57),(R u57 Z2525 57)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3799,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1079,(R Z4813 u76 76),Z1079,Z1079⟩,⟨(R u71 Z2018 71),(R Z5334 u90 90),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2675,(R Z6574 u95 95),Z2675,Z2675⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4127 u84 84) u90 90),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1369,(R Z4944 u90 90),Z1369,Z1369⟩,⟨Z2198,(R Z5439 u117 117),Z2198,Z2198⟩,⟨(R u57 Z2941 57),Z6931,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z621,(R Z4282 u90 90),Z621,Z621⟩,⟨(R u65 Z1695 65),(R (R Z5146 u84 84) u124 124),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2339,Z5754,Z2339,Z2339⟩,⟨Z3373,(R Z7256 u28 28),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3670,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R (R Z912 u84 84) u86 86) u90 90),(R (R Z4716 u117 117) u124 124),(R (R (R Z912 u84 84) u86 86) u90 90),(R (R (R Z912 u84 84) u86 86) u90 90)⟩,⟨Z1908,(R (R Z5266 u86 86) u124 124),Z1908,Z1908⟩,⟨Z2592,(R Z6294 u80 80),Z2592,Z2592⟩⟩,⟨⟨(R Z297 u86 86),Z3833,(R Z297 u86 86),(R Z297 u86 86)⟩,⟨(R u7 Z1146 7),(R (R Z4857 u76 76) u124 124),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u100 Z2062 100),(R Z5364 u90 90),(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6738 u28 28),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z453,(R (R Z4191 u86 86) u90 90),Z453,Z453⟩,⟨(R (R (R Z1445 u76 76) u84 84) u124 124),(R Z4977 u124 124),(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R (R Z1445 u76 76) u84 84) u124 124)⟩,⟨Z2225,Z5488,Z2225,Z2225⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7000 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z654,(R (R Z4308 u90 90) u124 124),Z654,Z654⟩,⟨(R u100 Z1740 100),(R Z5172 u84 84),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2401,Z5791,Z2401,Z2401⟩,⟨Z3422,Z7500,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3716,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z958,(R (R Z4763 u76 76) u84 84),Z958,Z958⟩,⟨Z1954,(R Z5286 u86 86),Z1954,Z1954⟩,⟨Z2629,Z6374,Z2629,Z2629⟩⟩,⟨⟨(R u71 Z325 71),(R Z3903 u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1200,(R Z4880 u76 76),Z1200,Z1200⟩,⟨(R u57 Z2097 57),(R Z5384 u90 90),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R Z2850 u63 63),(R Z6808 u28 28),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4223 u86 86),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R u62 (R u30 Z1513 30) 62),(R (R Z5059 u84 84) u86 86),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨Z2245,Z5602,Z2245,Z2245⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z7088,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z714 7),Z4399,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1787 u36 36),(R (R Z5195 u86 86) u90 90),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2438,Z5840,Z2438,Z2438⟩,⟨Z3498,(R (R Z7588 u28 28) u95 95),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3754,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z989,(R (R Z4785 u76 76) u90 90),Z989,Z989⟩,⟨Z1977,(R Z5313 u90 90),Z1977,Z1977⟩,⟨Z2656,Z6450,Z2656,Z2656⟩⟩,⟨⟨(R u7 Z341 7),(R Z4021 u76 76),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u57 Z1248 57),(R Z4918 u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2151,(R Z5403 u90 90),Z2151,Z2151⟩,⟨(R (R Z2902 u54 54) u64 64),Z6887,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R Z544 u76 76),(R Z4259 u90 90),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R u30 Z1620 30),(R (R Z5082 u84 84) u90 90),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨(R (R Z2291 u76 76) u124 124),Z5629,(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨Z3321,Z7158,Z3321,Z3321⟩⟩,⟨⟨Z776,(R Z4539 u117 117),Z776,Z776⟩,⟨(R u100 Z1850 100),(R Z5214 u86 86),(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨Z2481,(R Z5994 u95 95),Z2481,Z2481⟩,⟨Z3547,(R Z7651 u28 28),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3637,(R Z7757 u28 28),(R u1 Z16 1)⟩,⟨(R u65 Z856 65),Z4650,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u100 Z1870 100),(R Z5241 u86 86),(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨(R u121 Z2547 121),Z6154,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3805,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u30 Z1087 30),(R Z4821 u76 76),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R u71 Z2023 71),(R (R Z5338 u90 90) u124 124),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2684,Z6610,Z2684,Z2684⟩⟩,⟨⟨(R u65 Z422 65),(R Z4150 u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1377,(R (R Z4948 u90 90) u117 117),Z1377,Z1377⟩,⟨Z2207,(R Z5469 u117 117),Z2207,Z2207⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6961 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z629,(R Z4287 u90 90),Z629,Z629⟩,⟨(R u65 Z1703 65),(R Z5152 u84 84),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2346 u125 125),(R Z5759 u124 124),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3380,(R Z7343 u28 28),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3677,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R (R Z916 u84 84) u86 86) u90 90),(R Z4744 u76 76),(R (R (R Z916 u84 84) u86 86) u90 90),(R (R (R Z916 u84 84) u86 86) u90 90)⟩,⟨(R Z1922 u117 117),(R Z5271 u86 86),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z2602,(R Z6318 u80 80),Z2602,Z2602⟩⟩,⟨⟨(R u7 Z306 7),Z3854,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1161 71),(R Z4862 u76 76),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2070,(R Z5370 u90 90),Z2070,Z2070⟩,⟨(R Z2745 u61 61),(R Z6754 u28 28),(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨Z459,(R Z4199 u86 86),Z459,Z459⟩,⟨Z1458,Z5015,Z1458,Z1458⟩,⟨Z2232,(R Z5503 u117 117),Z2232,Z2232⟩,⟨(R u57 Z3021 57),(R Z7043 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u30 Z666 30),Z4339,(R u30 Z666 30),(R u30 Z666 30)⟩,⟨Z1746,(R Z5178 u84 84),Z1746,Z1746⟩,⟨(R Z2422 u63 63),(R Z5800 u124 124),(R Z2422 u63 63),(R Z2422 u63 63)⟩,⟨Z3430,Z7520,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3725,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z967 u84 84),(R (R Z4770 u76 76) u86 86),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1960,(R Z5292 u86 86),Z1960,Z1960⟩,⟨Z2640,Z6390,Z2640,Z2640⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z3983 u76 76) u86 86),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1207,(R Z4886 u76 76),Z1207,Z1207⟩,⟨(R u121 Z2112 121),(R (R Z5388 u90 90) u124 124),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u127 Z2859 127),(R Z6829 u28 28),(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨Z503,(R Z4228 u86 86),Z503,Z503⟩,⟨(R u62 (R u30 Z1519 30) 62),(R (R Z5066 u84 84) u86 86),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨Z2252,Z5610,Z2252,Z2252⟩,⟨(R u126 Z3205 126),Z7094,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u7 Z722 7),(R Z4414 u124 124),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1791,(R (R Z5200 u86 86) u90 90),Z1791,Z1791⟩,⟨(R u127 Z2443 127),(R Z5855 u124 124),(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3505,(R Z7592 u28 28),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z141,Z3759,Z141,Z141⟩,⟨Z1032,(R (R Z4790 u76 76) u90 90),Z1032,Z1032⟩,⟨(R u7 Z1987 7),(R Z5318 u90 90),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2660,Z6502,Z2660,Z2660⟩⟩,⟨⟨(R u71 Z361 71),(R Z4055 u86 86),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 Z1274 121),(R Z4924 u86 86),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2166,(R (R Z5410 u90 90) u124 124),Z2166,Z2166⟩,⟨Z2910,(R Z6891 u28 28),Z2910,Z2910⟩⟩,⟨⟨Z550,(R Z4263 u90 90),Z550,Z550⟩,⟨(R (R (R (R Z1655 u80 80) u94 94) u95 95) u128 128),(R (R (R Z5086 u84 84) u90 90) u124 124),(R (R (R (R Z1655 u80 80) u94 94) u95 95) u128 128),(R (R (R (R Z1655 u80 80) u94 94) u95 95) u128 128)⟩,⟨Z2313,(R Z5639 u117 117),Z2313,Z2313⟩,⟨Z3327,(R (R Z7192 u28 28) u80 80),Z3327,Z3327⟩⟩,⟨⟨Z782,Z4562,Z782,Z782⟩,⟨(R u100 Z1854 100),(R (R Z5218 u86 86) u117 117),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R (R Z2503 u80 80) u128 128),Z6010,(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,⟨Z3559,(R Z7692 u28 28),Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3645,(R Z7768 u28 28),(R u65 Z20 65)⟩,⟨Z873,(R Z4658 u117 117),Z873,Z873⟩,⟨Z1879,(R (R Z5245 u86 86) u124 124),Z1879,Z1879⟩,⟨Z2570,Z6190,Z2570,Z2570⟩⟩,⟨⟨Z268,Z3818,Z268,Z268⟩,⟨Z1129,(R Z4832 u76 76),Z1129,Z1129⟩,⟨Z2050,(R Z5344 u90 90),Z2050,Z2050⟩,⟨(R Z2692 u36 36),Z6694,(R Z2692 u36 36),(R Z2692 u36 36)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4166 u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1389 u95 95),Z4956,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2216,Z5475,Z2216,Z2216⟩,⟨(R u121 Z2953 121),Z6980,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z641,(R Z4295 u90 90),Z641,Z641⟩,⟨Z1718,(R Z5159 u84 84),Z1718,Z1718⟩,⟨(R u126 Z2384 126),(R Z5770 u117 117),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3386,(R (R Z7424 u28 28) u80 80),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3692,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z924,(R Z4748 u76 76),Z924,Z924⟩,⟨Z1928,(R Z5277 u86 86),Z1928,Z1928⟩,⟨Z2610,(R Z6338 u80 80),Z2610,Z2610⟩⟩,⟨⟨(R u7 Z316 7),Z3861,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1174 71),(R (R Z4866 u76 76) u124 124),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u100 Z2074 100),(R Z5375 u90 90),(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R (R Z2821 u86 86) u117 117),(R Z6789 u80 80),(R (R Z2821 u86 86) u117 117),(R (R Z2821 u86 86) u117 117)⟩⟩,⟨⟨Z464,(R Z4209 u86 86),Z464,Z464⟩,⟨(R (R (R Z1496 u94 94) u95 95) u125 125),(R Z5019 u124 124),(R (R (R Z1496 u94 94) u95 95) u125 125),(R (R (R Z1496 u94 94) u95 95) u125 125)⟩,⟨Z2236,(R Z5519 u124 124),Z2236,Z2236⟩,⟨(R u57 Z3034 57),(R (R Z7072 u28 28) u80 80),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R Z4356 u117 117),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨(R u100 Z1753 100),(R (R Z5183 u84 84) u117 117),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R Z2427 u63 63),(R Z5809 u124 124),(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3446,(R Z7527 u28 28),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3732,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z973,(R (R Z4776 u76 76) u86 86),Z973,Z973⟩,⟨Z1966,(R (R Z5296 u86 86) u124 124),Z1966,Z1966⟩,⟨Z2645,(R Z6414 u95 95),Z2645,Z2645⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z3988 u76 76) u90 90),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R Z1230 u84 84) u86 86),(R (R Z4892 u76 76) u124 124),(R (R Z1230 u84 84) u86 86),(R (R Z1230 u84 84) u86 86)⟩,⟨(R u121 Z2121 121),(R (R Z5393 u90 90) u117 117),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R Z2874 u117 117),(R Z6844 u28 28),(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨Z518,(R (R Z4239 u86 86) u117 117),Z518,Z518⟩,⟨Z1556,(R (R (R Z5071 u84 84) u86 86) u124 124),Z1556,Z1556⟩,⟨Z2261,(R Z5615 u124 124),Z2261,Z2261⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),(R Z7108 u28 28),(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u71 Z746 71),Z4438,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u100 Z1797 100),(R (R (R Z5204 u86 86) u90 90) u117 117),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2454,(R Z5866 u124 124),Z2454,Z2454⟩,⟨Z3517,(R Z7596 u28 28),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3775,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1049,(R (R Z4794 u76 76) u90 90),Z1049,Z1049⟩,⟨(R u7 Z1995 7),(R (R Z5323 u90 90) u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2664,Z6526,Z2664,Z2664⟩⟩,⟨⟨(R u71 Z367 71),Z4082,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u121 Z1280 121),(R Z4932 u86 86),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2183,(R Z5427 u117 117),Z2183,Z2183⟩,⟨Z2923,Z6895,Z2923,Z2923⟩⟩,⟨⟨Z557,(R Z4272 u90 90),Z557,Z557⟩,⟨(R u1 Z1663 1),(R (R Z5100 u84 84) u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2320 u46 46) u61 61),Z5717,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3339,(R Z7217 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R u1 Z817 1),Z4568,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 Z1858 100),(R Z5225 u86 86),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨Z2507,Z6026,Z2507,Z2507⟩,⟨Z3579,Z7728,Z3579,Z3579⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3611,(R Z7743 u28 28),(R u1 Z6 1)⟩,⟨(R u65 Z843 65),Z4594,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u100 Z1863 100),(R Z5232 u86 86),(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R u57 Z2518 57),Z6058,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3783,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R (R Z1074 u86 86) u117 117),(R Z4804 u76 76),(R (R Z1074 u86 86) u117 117),(R (R Z1074 u86 86) u117 117)⟩,⟨(R u71 Z2012 71),(R Z5330 u90 90),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2670,(R Z6554 u28 28),Z2670,Z2670⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4122 u84 84) u86 86),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1358,(R Z4941 u90 90),Z1358,Z1358⟩,⟨Z2189,Z5435,Z2189,Z2189⟩,⟨(R Z2930 u128 128),Z6900,(R Z2930 u128 128),(R Z2930 u128 128)⟩⟩,⟨⟨Z609,(R Z4278 u90 90),Z609,Z609⟩,⟨(R u65 Z1689 65),(R Z5121 u84 84),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2332,(R Z5745 u124 124),Z2332,Z2332⟩,⟨Z3357,(R Z7253 u28 28),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3663,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z883,Z4683,Z883,Z883⟩,⟨Z1897,(R Z5263 u86 86),Z1897,Z1897⟩,⟨(R (R Z2586 u54 54) u58 58),Z6238,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨(R Z294 u86 86),Z3827,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u7 Z1141 7),(R Z4852 u76 76),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u100 Z2057 100),(R Z5349 u90 90),(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R (R Z2714 u84 84) u124 124),Z6734,(R (R Z2714 u84 84) u124 124),(R (R Z2714 u84 84) u124 124)⟩⟩,⟨⟨Z447,(R (R Z4182 u84 84) u124 124),Z447,Z447⟩,⟨(R (R (R Z1442 u84 84) u90 90) u124 124),Z4966,(R (R (R Z1442 u84 84) u90 90) u124 124),(R (R (R Z1442 u84 84) u90 90) u124 124)⟩,⟨Z2222,Z5482,Z2222,Z2222⟩,⟨(R u121 Z2962 121),(R Z6995 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z651,(R (R Z4305 u90 90) u124 124),Z651,Z651⟩,⟨(R Z1735 u36 36),(R Z5167 u84 84),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u126 Z2393 126),(R Z5777 u124 124),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3415,Z7490,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3710,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z941,(R (R Z4760 u76 76) u84 84),Z941,Z941⟩,⟨Z1951,(R Z5282 u86 86),Z1951,Z1951⟩,⟨Z2620,(R Z6362 u28 28),Z2620,Z2620⟩⟩,⟨⟨(R u71 Z321 71),Z3868,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1193,(R (R Z4872 u76 76) u117 117),Z1193,Z1193⟩,⟨(R u57 Z2086 57),(R (R Z5380 u90 90) u124 124),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2838,Z6804,Z2838,Z2838⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z4218 u86 86),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R u62 (R u30 Z1507 30) 62),(R Z5047 u117 117),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨Z2241,Z5574,Z2241,Z2241⟩,⟨(R u121 Z3059 121),Z7084,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z707 7),Z4390,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1763,(R (R Z5190 u84 84) u124 124),Z1763,Z1763⟩,⟨(R u127 Z2433 127),(R (R Z5833 u117 117) u124 124),(R u127 Z2433 127),(R u127 Z2433 127)⟩,⟨Z3472,(R Z7568 u28 28),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3739,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z982,(R (R Z4781 u76 76) u86 86),Z982,Z982⟩,⟨Z1974,(R (R Z5305 u86 86) u124 124),Z1974,Z1974⟩,⟨Z2651,Z6434,Z2651,Z2651⟩⟩,⟨⟨(R u7 Z338 7),(R Z4010 u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u57 Z1239 57),(R (R Z4905 u84 84) u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2131,(R (R Z5399 u90 90) u117 117),Z2131,Z2131⟩,⟨Z2897,Z6884,Z2897,Z2897⟩⟩,⟨⟨(R Z540 u76 76),(R Z4254 u90 90),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R Z1579 u63 63),(R (R Z5079 u84 84) u90 90),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u100 Z2270 100),Z5622,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨Z3317,(R Z7143 u95 95),Z3317,Z3317⟩⟩,⟨⟨Z769,Z4458,Z769,Z769⟩,⟨(R u100 Z1847 100),(R Z5211 u86 86),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R (R Z2475 u46 46) u64 64),Z5978,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3534,Z7641,Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3632,(R Z7752 u28 28),(R u1 Z13 1)⟩,⟨(R u65 Z851 65),Z4627,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u100 Z1867 100),(R Z5238 u86 86),(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R u121 Z2535 121),Z6118,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3800,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u30 Z1081 30),(R Z4816 u76 76),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R u71 Z2019 71),(R Z5335 u90 90),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2677,(R Z6578 u95 95),Z2677,Z2677⟩⟩,⟨⟨(R u65 Z415 65),(R Z4131 u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1370,(R Z4945 u90 90),Z1370,Z1370⟩,⟨Z2200,Z5440,Z2200,Z2200⟩,⟨(R u57 Z2945 57),Z6947,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z623,(R Z4283 u90 90),Z623,Z623⟩,⟨(R u65 Z1698 65),(R Z5148 u84 84),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2342 u125 125),Z5755,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3375,Z7288,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3671,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z913 u84 84) u86 86),(R (R Z4734 u76 76) u86 86),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨Z1919,(R Z5268 u86 86),Z1919,Z1919⟩,⟨Z2593,(R Z6298 u80 80),Z2593,Z2593⟩⟩,⟨⟨(R Z298 u86 86),Z3835,(R Z298 u86 86),(R Z298 u86 86)⟩,⟨(R u7 Z1148 7),(R Z4859 u76 76),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u100 Z2067 100),(R Z5365 u90 90),(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6744,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z454,(R (R Z4192 u86 86) u90 90),Z454,Z454⟩,⟨(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124),Z4982,(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124),(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124)⟩,⟨Z2226,Z5489,Z2226,Z2226⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7032,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z657,Z4314,Z657,Z657⟩,⟨(R u100 Z1741 100),(R Z5173 u84 84),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2402,(R Z5794 u124 124),Z2402,Z2402⟩,⟨Z3425,Z7510,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3718,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z961,(R (R Z4765 u76 76) u84 84),Z961,Z961⟩,⟨Z1955,(R (R Z5288 u86 86) u117 117),Z1955,Z1955⟩,⟨Z2630,Z6378,Z2630,Z2630⟩⟩,⟨⟨(R u71 Z326 71),(R Z3974 u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1203,(R (R Z4881 u76 76) u124 124),Z1203,Z1203⟩,⟨(R u57 Z2099 57),(R Z5385 u90 90),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R Z2851 u63 63),Z6816,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z493,(R Z4224 u86 86),Z493,Z493⟩,⟨(R u62 (R u30 Z1515 30) 62),(R (R Z5060 u84 84) u86 86),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨Z2246,(R Z5606 u124 124),Z2246,Z2246⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7089,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z716 7),Z4402,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1788 u36 36),(R (R Z5197 u86 86) u90 90),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u127 Z2439 127),Z5844,(R u127 Z2439 127),(R u127 Z2439 127)⟩,⟨Z3500,(R Z7589 u28 28),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3756,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z992 u28 28),(R (R Z4786 u76 76) u90 90),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u7 Z1981 7),(R Z5314 u90 90),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2657,Z6486,Z2657,Z2657⟩⟩,⟨⟨(R u7 Z342 7),(R Z4027 u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u57 Z1250 57),(R (R Z4919 u84 84) u124 124),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5405 u90 90),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R (R Z2904 u54 54) u64 64),Z6888,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨Z545,(R Z4260 u90 90),Z545,Z545⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R Z5083 u84 84) u90 90),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2295,(R Z5634 u117 117),Z2295,Z2295⟩,⟨Z3322,Z7165,Z3322,Z3322⟩⟩,⟨⟨Z777,(R Z4546 u124 124),Z777,Z777⟩,⟨(R u100 Z1851 100),(R Z5215 u86 86),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2482,Z5998,Z2482,Z2482⟩,⟨Z3548,Z7683,Z3548,Z3548⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3641,(R Z7761 u28 28),(R u1 Z17 1)⟩,⟨Z859,Z4651,Z859,Z859⟩,⟨Z1871,(R Z5242 u86 86),Z1871,Z1871⟩,⟨(R u121 Z2548 121),Z6162,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3806,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1088,(R Z4828 u76 76),Z1088,Z1088⟩,⟨Z2030,(R Z5341 u90 90),Z2030,Z2030⟩,⟨(R Z2689 u36 36),Z6614,(R Z2689 u36 36),(R Z2689 u36 36)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4152 u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1381,(R Z4949 u90 90),Z1381,Z1381⟩,⟨Z2210,(R Z5471 u124 124),Z2210,Z2210⟩,⟨(R u121 Z2949 121),Z6969,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z631,(R Z4288 u90 90),Z631,Z631⟩,⟨(R u65 Z1704 65),(R Z5154 u84 84),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 Z2377 126),(R Z5766 u124 124),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3382,Z7393,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3689,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z917,(R Z4745 u76 76),Z917,Z917⟩,⟨(R Z1923 u117 117),(R (R Z5273 u86 86) u117 117),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z2605,(R Z6322 u80 80),Z2605,Z2605⟩⟩,⟨⟨(R u7 Z309 7),Z3858,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1165 71),(R Z4863 u76 76),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2071,(R (R Z5371 u90 90) u124 124),Z2071,Z2071⟩,⟨(R u126 Z2809 126),Z6760,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z460,(R Z4200 u86 86),Z460,Z460⟩,⟨Z1461,Z5016,Z1461,Z1461⟩,⟨Z2233,(R (R Z5504 u117 117) u124 124),Z2233,Z2233⟩,⟨(R u57 Z3022 57),Z7049,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z683,Z4342,Z683,Z683⟩,⟨(R u100 Z1749 100),(R (R Z5179 u84 84) u117 117),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2423,Z5804,Z2423,Z2423⟩,⟨Z3441,Z7521,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3726,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z968 u84 84),(R (R Z4771 u76 76) u86 86),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1962,(R Z5293 u86 86),Z1962,Z1962⟩,⟨Z2642,Z6394,Z2642,Z2642⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z3985 u76 76) u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1217,(R (R Z4887 u76 76) u124 124),Z1217,Z1217⟩,⟨(R u121 Z2115 121),(R Z5390 u90 90),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u127 Z2860 127),Z6837,(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨Z509,(R Z4230 u86 86),Z509,Z509⟩,⟨(R u62 (R u30 Z1520 30) 62),(R (R Z5067 u84 84) u86 86),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨Z2254,Z5611,Z2254,Z2254⟩,⟨(R u126 Z3207 126),Z7096,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u7 Z723 7),(R Z4416 u124 124),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u100 Z1793 100),(R (R Z5201 u86 86) u90 90),(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨(R u127 Z2444 127),(R Z5857 u117 117),(R u127 Z2444 127),(R u127 Z2444 127)⟩,⟨Z3506,(R Z7593 u28 28),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z155,Z3760,Z155,Z155⟩,⟨Z1034,(R (R Z4791 u76 76) u90 90),Z1034,Z1034⟩,⟨(R u7 Z1990 7),(R Z5319 u90 90),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2661,Z6510,Z2661,Z2661⟩⟩,⟨⟨(R u71 Z363 71),(R Z4058 u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1276 121),(R Z4927 u86 86),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2171,(R (R Z5412 u90 90) u117 117),Z2171,Z2171⟩,⟨Z2911,(R Z6892 u95 95),Z2911,Z2911⟩⟩,⟨⟨Z551,(R Z4264 u90 90),Z551,Z551⟩,⟨(R (R (R (R Z1656 u80 80) u94 94) u95 95) u128 128),(R Z5092 u84 84),(R (R (R (R Z1656 u80 80) u94 94) u95 95) u128 128),(R (R (R (R Z1656 u80 80) u94 94) u95 95) u128 128)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5643 u117 117),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3328,(R Z7198 u80 80),Z3328,Z3328⟩⟩,⟨⟨Z783,Z4564,Z783,Z783⟩,⟨(R u100 Z1855 100),(R Z5219 u86 86),(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R (R Z2504 u80 80) u128 128),Z6014,(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,⟨Z3564,(R Z7693 u28 28),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3647,(R Z7792 u95 95),(R u65 Z21 65)⟩,⟨Z875,Z4662,Z875,Z875⟩,⟨Z1885,(R Z5258 u86 86),Z1885,Z1885⟩,⟨Z2576,(R Z6194 u28 28),Z2576,Z2576⟩⟩,⟨⟨Z269,Z3821,Z269,Z269⟩,⟨(R u7 Z1132 7),(R (R Z4834 u76 76) u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2052 u36 36),(R Z5345 u90 90),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z2693,Z6713,Z2693,Z2693⟩⟩,⟨⟨(R u65 Z431 65),(R Z4167 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1390 u95 95),Z4957,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2217,Z5476,Z2217,Z2217⟩,⟨(R u121 Z2955 121),(R Z6982 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z644,(R (R Z4298 u90 90) u117 117),Z644,Z644⟩,⟨Z1720,(R Z5160 u84 84),Z1720,Z1720⟩,⟨(R u126 Z2386 126),Z5771,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3388,(R (R Z7446 u28 28) u80 80),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3694,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z926,(R (R Z4749 u76 76) u124 124),Z926,Z926⟩,⟨Z1931,(R Z5278 u86 86),Z1931,Z1931⟩,⟨Z2611,(R Z6342 u80 80),Z2611,Z2611⟩⟩,⟨⟨(R u7 Z317 7),Z3862,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1177 u95 95),(R Z4868 u76 76),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R u100 Z2075 100),(R Z5376 u90 90),(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨Z2825,(R Z6791 u80 80),Z2825,Z2825⟩⟩,⟨⟨Z473,(R Z4211 u86 86),Z473,Z473⟩,⟨(R (R (R Z1497 u94 94) u95 95) u125 125),Z5037,(R (R (R Z1497 u94 94) u95 95) u125 125),(R (R (R Z1497 u94 94) u95 95) u125 125)⟩,⟨Z2237,Z5542,Z2237,Z2237⟩,⟨(R u127 (R u121 Z3055 121) 127),(R Z7078 u80 80),(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R Z4362 u124 124),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨(R u100 Z1754 100),(R Z5184 u84 84),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2428,(R (R Z5812 u117 117) u124 124),Z2428,Z2428⟩,⟨Z3447,(R Z7529 u28 28),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3733,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z974,(R (R Z4777 u76 76) u86 86),Z974,Z974⟩,⟨Z1969,(R Z5298 u86 86),Z1969,Z1969⟩,⟨Z2646,Z6418,Z2646,Z2646⟩⟩,⟨⟨Z334,(R Z3990 u76 76),Z334,Z334⟩,⟨(R (R Z1231 u84 84) u86 86),(R (R Z4896 u76 76) u124 124),(R (R Z1231 u84 84) u86 86),(R (R Z1231 u84 84) u86 86)⟩,⟨(R u121 Z2123 121),(R Z5394 u90 90),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2878,(R Z6845 u28 28),Z2878,Z2878⟩⟩,⟨⟨Z519,(R Z4243 u86 86),Z519,Z519⟩,⟨Z1558,(R (R Z5074 u84 84) u90 90),Z1558,Z1558⟩,⟨(R Z2264 u36 36),Z5617,(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨(R (R u127 (R (R Z3259 u95 95) u125 125) 127) u128 128),Z7116,(R (R u127 (R (R Z3259 u95 95) u125 125) 127) u128 128),(R (R u127 (R (R Z3259 u95 95) u125 125) 127) u128 128)⟩⟩,⟨⟨(R u71 Z749 71),Z4442,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u100 Z1799 100),(R (R Z5205 u86 86) u90 90),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2459,Z5958,Z2459,Z2459⟩,⟨Z3519,Z7621,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3776,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1060,(R (R (R Z4795 u76 76) u90 90) u117 117),Z1060,Z1060⟩,⟨(R u7 Z1996 7),(R Z5324 u90 90),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2665,(R (R Z6534 u28 28) u95 95),Z2665,Z2665⟩⟩,⟨⟨(R u71 Z370 71),Z4084,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1282 u90 90),(R Z4934 u86 86),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2185,(R Z5429 u124 124),Z2185,Z2185⟩,⟨(R Z2925 u128 128),Z6896,(R Z2925 u128 128),(R Z2925 u128 128)⟩⟩,⟨⟨Z559,(R Z4274 u90 90),Z559,Z559⟩,⟨(R u1 Z1666 1),(R Z5109 u84 84),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2321 u61 61),(R Z5723 u124 124),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3351,(R Z7238 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u1 Z819 1),(R Z4575 u117 117),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u100 Z1859 100),(R Z5227 u86 86),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u57 Z2509 57),Z6030,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3606,Z7732,Z3606,Z3606⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39600 ok39600)
