import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1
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
private def s29839 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 126452897726475) (lf 57349) (lf 57349)) (node (lf 3288670245) (lf 954865381221548072) (lf 3288670245) (lf 3288670245)) (node (lf 7449731147) (lf 9371972933313251541088) (lf 7449731147) (lf 7449731147)) (node (lf 1974509) (lf 891813892429758502) (lf 1974509) (lf 1974509))) (node (node (lf 9740061023700435124228) (lf 125353654517812) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 91882494582086001678942224) (lf 9371810775139363586092) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 9003002017000365523092) (lf 1103503965503078436) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 2040053)) (node (node (lf 10403094675) (lf 1117009265149542484) (lf 10403094675) (lf 10403094675)) (node (lf 11732417495893935505438) (lf 1117019159478976564) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 121510733439179) (lf 6125057697579801018376) (lf 121510733439179) (lf 121510733439179)) (lf 3162383)) (node (node (lf 1302679) (lf 136347495333912) (lf 1302679) (lf 1302679)) (node (lf 12027736550504384708614) (lf 9150620994035402981440) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15369789635) (lf 828753600833699860) (lf 15369789635) (lf 15369789635)) (lf 3391821))) (node (node (node (lf 1335429) (lf 94567328481320) (lf 1335429) (lf 1335429)) (node (lf 1417261) (lf 1008922871206674472) (lf 1417261) (lf 1417261)) (node (lf 62128917192781) (lf 1103472077786349576) (lf 62128917192781) (lf 62128917192781)) (node (lf 110621361578709332299202606) (lf 972878685991010346) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 81000834017446539126980612) (lf 954865381221548043) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1532083) (lf 1008908577555300404) (lf 1532083) (lf 1532083)) (node (lf 119311441649815) (lf 1103490772168654896) (lf 119311441649815) (lf 119311441649815)) (lf 2089207)) (node (node (lf 1237015) (lf 1144034161180262490) (lf 1237015) (lf 1237015)) (node (lf 140200551866527) (lf 9150539925943575281722) (lf 140200551866527) (lf 140200551866527)) (node (lf 15101305037) (lf 7305703361494888349704) (lf 15101305037) (lf 15101305037)) (lf 3490073)) (node (node (lf 123158188507280) (lf 1117004865827602456) (lf 123158188507280) (lf 123158188507280)) (node (lf 14564237449) (lf 8855473095452583051340) (lf 14564237449) (lf 14564237449)) (node (lf 1099008066820014244) (lf 7305676347593705472022) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3359067))) (node (node (node (lf 4630585349) (lf 131950724382760) (lf 4630585349) (lf 4630585349)) (node (lf 1062946280693907620) (lf 1117015860944044072) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 132506252353681) (lf 1103490769752735756) (lf 132506252353681) (lf 132506252353681)) (node (lf 140203773452495) (lf 936856486981271620) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1695889) (lf 1144016568389681163) (lf 1695889) (lf 1695889)) (node (lf 12819259543) (lf 954875276826345524) (lf 12819259543) (lf 12819259543)) (node (lf 53332287348821) (lf 1103500668712976446) (lf 53332287348821) (lf 53332287348821)) (lf 69826438225983)) (node (node (lf 1261056275853246472) (lf 1144040757645852683) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 14161584323) (lf 8486421113790339317824) (lf 14161584323) (lf 14161584323)) (node (lf 140202833862875) (lf 828743704692031500) (lf 140202833862875) (lf 140202833862875)) (lf 3244331)) (node (node (lf 1351717) (lf 1144034160575987736) (lf 1351717) (lf 1351717)) (node (lf 1679437) (lf 8855473099850629562452) (lf 1679437) (lf 1679437)) (node (lf 1071983720075411622) (lf 7969903249436533407766) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3490145))) (node (node (node (lf 13221798021) (lf 1035922479140667403) (lf 13221798021) (lf 13221798021)) (node (lf 11879702695) (lf 1035922479140732972) (lf 11879702695) (lf 11879702695)) (node (lf 1744981) (lf 1103490770423824406) (lf 1744981) (lf 1744981)) (node (lf 974931) (lf 7674755370644922777670) (lf 974931) (lf 974931))) (node (node (lf 5435957257) (lf 1080969473014235200) (lf 5435957257) (lf 5435957257)) (node (lf 102816351084699) (lf 1117010363385823284) (lf 102816351084699) (lf 102816351084699)) (node (lf 15101272279) (lf 1103512764549021776) (lf 15101272279) (lf 15101272279)) (lf 3326211)) (node (node (lf 1810587) (lf 131948911853592) (lf 1810587) (lf 1810587)) (node (lf 117111747289283) (lf 9371909865326282195008) (lf 117111747289283) (lf 117111747289283)) (node (lf 1843297) (lf 7453250294686092181516) (lf 1843297) (lf 1843297)) (lf 3547567)) (node (node (lf 56628003282983) (lf 864785690750451752) (lf 56628003282983) (lf 56628003282983)) (node (lf 114912724033677) (lf 9150621006130030886998) (lf 114912724033677) (lf 114912724033677)) (node (lf 1621361843396968488) (lf 828753601907441700) (lf 1621361843396968488) (lf 1621361843396968488)) (lf 3391859)))) (node (node (node (node (lf 548869) (lf 9328558104) (lf 548869) (lf 548869)) (node (lf 90067113590792198824411146) (lf 1080966172666970152) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14027448523) (lf 9150621013826612281444) (lf 14027448523) (lf 14027448523)) (node (lf 16175177957) (lf 999900283486847014) (lf 16175177957) (lf 16175177957))) (node (node (lf 1138699) (lf 131948911951883) (lf 1138699) (lf 1138699)) (node (lf 132504104607919) (lf 8855419034664868462636) (lf 132504104607919) (lf 132504104607919)) (node (lf 52232775720983) (lf 1103489671985922086) (lf 52232775720983) (lf 52232775720983)) (lf 8523817079)) (node (node (lf 12013723795) (lf 1026938371845161046) (lf 12013723795) (lf 12013723795)) (node (lf 12953575611) (lf 1144050653250650164) (lf 12953575611) (lf 12953575611)) (node (lf 122610245001371) (lf 7010501413119470108680) (lf 122610245001371) (lf 122610245001371)) (lf 3293455)) (node (node (lf 12819095707) (lf 1035930175722176536) (lf 12819095707) (lf 12819095707)) (node (lf 15503843527) (lf 9372062987713613070400) (lf 15503843527) (lf 15503843527)) (node (lf 15504007331) (lf 8191246162823429537812) (lf 15504007331) (lf 15504007331)) (lf 3244369))) (node (node (node (lf 1335431) (lf 102263641554984) (lf 1335431) (lf 1335431)) (node (lf 26941055082509) (lf 1117009263874179112) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027448525) (lf 1103486371437723656) (lf 14027448525) (lf 14027448525)) (node (lf 16175194319) (lf 7969903260431649685546) (lf 16175194319) (lf 16175194319))) (node (node (lf 13758734477) (lf 1008908580172857402) (lf 13758734477) (lf 13758734477)) (node (lf 12550824083) (lf 1116994970222805044) (lf 12550824083) (lf 12550824083)) (node (lf 118211661586583) (lf 1103503966308384816) (lf 118211661586583) (lf 118211661586583)) (lf 2039929)) (node (node (lf 84023517438318590189256710) (lf 1117015861950873696) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1581121) (lf 9150566947541339553850) (lf 1581121) (lf 1581121)) (node (lf 1810637) (lf 7305766411889671651336) (lf 1810637) (lf 1810637)) (lf 3277083)) (node (node (lf 2886000675) (lf 1035944469373550616) (lf 2886000675) (lf 2886000675)) (node (lf 118760544960648) (lf 8265105231896812109908) (lf 118760544960648) (lf 118760544960648)) (node (lf 6912794663) (lf 7674638250666331865110) (lf 6912794663) (lf 6912794663)) (lf 3490139))) (node (node (node (lf 2483200005) (lf 94567060111404) (lf 2483200005) (lf 2483200005)) (node (lf 1433647) (lf 1144039658134208552) (lf 1433647) (lf 1433647)) (node (lf 6107603027) (lf 1103464382010146836) (lf 6107603027) (lf 6107603027)) (node (lf 7584211025) (lf 999907981276201030) (lf 7584211025) (lf 7584211025))) (node (node (lf 1302663) (lf 963875882702389312) (lf 1302663) (lf 1302663)) (node (lf 855785096216887446) (lf 1144026463994478644) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 53332287348761) (lf 1103503967650562116) (lf 53332287348761) (lf 53332287348761)) (lf 140203773386943)) (node (node (lf 85232590957989897410068490) (lf 1144050653854679160) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 15235342531) (lf 8043735284817523802176) (lf 15235342531) (lf 15235342531)) (node (lf 122610245099727) (lf 7453151215494289850380) (lf 122610245099727) (lf 122610245099727)) (lf 3244337)) (node (node (lf 55528894308389) (lf 1117015860944044056) (lf 55528894308389) (lf 55528894308389)) (node (lf 44535388872717) (lf 8412697199984778100822) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584145509) (lf 8191327228716233981974) (lf 7584145509) (lf 7584145509)) (lf 3457381))) (node (node (node (lf 188423) (lf 102263641554996) (lf 188423) (lf 188423)) (node (lf 12819226795) (lf 7084387488397454164012) (lf 12819226795) (lf 12819226795)) (node (lf 1531270608053633044) (lf 134702523695130) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1666396739890462770) (lf 7969930297422576746566) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 11879456909) (lf 1144019867529101376) (lf 11879456909) (lf 11879456909)) (node (lf 102816283967642) (lf 1080983764853276724) (lf 102816283967642) (lf 102816283967642)) (node (lf 136904298930389) (lf 6124949611188743929864) (lf 136904298930389) (lf 136904298930389)) (lf 3178761)) (node (node (lf 1810581) (lf 864785690750451736) (lf 1810581) (lf 1810581)) (node (lf 13758931077) (lf 9150566950839874437184) (lf 13758931077) (lf 13758931077)) (node (lf 193520556769360) (lf 7969876222341210996748) (lf 193520556769360) (lf 193520556769360)) (lf 3342661)) (node (node (lf 10847144907794660253702) (lf 102258474123304) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 8117504253868195217548) (lf 9372062999808240975958) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040960171) (lf 7305703376888051138596) (lf 16040960171) (lf 16040960171)) (lf 3424633)))) (node (node (node (node (lf 548875) (lf 116557292929048) (lf 548875) (lf 548875)) (node (lf 11745468587) (lf 963875879145439272) (lf 11745468587) (lf 11745468587)) (node (lf 13893198023) (lf 9372063007504822370404) (lf 13893198023) (lf 13893198023)) (node (lf 15906676909) (lf 8191246172719034187814) (lf 15906676909) (lf 15906676909))) (node (node (lf 614411) (lf 136348770959412) (lf 614411) (lf 614411)) (node (lf 132504104607889) (lf 9150611975841031946284) (lf 132504104607889) (lf 132504104607889)) (node (lf 103367511432038939215151174) (lf 134702523826218) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 8523800663)) (node (node (lf 7748434236364146507923) (lf 1117010364661170262) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953575599) (lf 8043645209526441345082) (lf 12953575599) (lf 12953575599)) (node (lf 999920078253801626) (lf 828753600028393480) (lf 999920078253801626) (lf 999920078253801626)) (lf 3227925)) (node (node (lf 14966841503) (lf 1026926274868150296) (lf 14966841503) (lf 14966841503)) (node (lf 14027382981) (lf 8412670172889455689804) (lf 14027382981) (lf 14027382981)) (node (lf 6778560549) (lf 7305649325995941199894) (lf 6778560549) (lf 6778560549)) (lf 3391829))) (node (node (node (lf 1335443) (lf 116557292929064) (lf 1335443) (lf 1335443)) (node (lf 130304007577771) (lf 1080981565829988392) (lf 130304007577771) (lf 130304007577771)) (node (lf 15101206733) (lf 1103496267042521096) (lf 15101206733) (lf 15101206733)) (node (lf 132507192058031) (lf 972878686393663536) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 253963) (lf 1035930175722176523) (lf 253963) (lf 253963)) (node (lf 12416606375) (lf 963875879145439284) (lf 12416606375) (lf 12416606375)) (node (lf 135804116066455) (lf 134703463465030) (lf 135804116066455) (lf 135804116066455)) (lf 1121531563521802424)) (node (node (lf 10671546515) (lf 1035953265466703883) (lf 10671546515) (lf 10671546515)) (node (lf 12953526449) (lf 8855464078357723643962) (lf 12953526449) (lf 12953526449)) (node (lf 69825498701911) (lf 8191327221019652587528) (lf 69825498701911) (lf 69825498701911)) (lf 3162407)) (node (node (lf 11476967587) (lf 981902372551442456) (lf 11476967587) (lf 11476967587)) (node (lf 99739700883462732043010058) (lf 8412724220483030745172) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 131407143526567) (lf 999900282413105174) (lf 131407143526567) (lf 131407143526567)) (lf 3277151))) (node (node (node (lf 10000343173) (lf 837764092583575563) (lf 10000343173) (lf 10000343173)) (node (lf 7449485359) (lf 1117024657037197352) (lf 7449485359) (lf 7449485359)) (node (lf 14295916739) (lf 134702523645972) (lf 14295916739) (lf 14295916739)) (node (lf 132507192107217) (lf 1071971072872398928) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1695903) (lf 1008911876090232843) (lf 1695903) (lf 1695903)) (node (lf 1107989974287171734) (lf 1035944469373550644) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 66526426865689) (lf 1103500669249847366) (lf 66526426865689) (lf 66526426865689)) (lf 140203706269886)) (node (node (lf 12550627475) (lf 105557411561496) (lf 12550627475) (lf 12550627475)) (node (lf 1613893) (lf 8855392024062220468288) (lf 1613893) (lf 1613893)) (node (lf 140202699579599) (lf 8781316788803793485836) (lf 140202699579599) (lf 140202699579599)) (lf 3506485)) (node (node (lf 125905692565637) (lf 1117018059967332376) (lf 125905692565637) (lf 125905692565637)) (node (lf 121510062301387) (lf 8486511197877514797142) (lf 121510062301387) (lf 121510062301387)) (node (lf 7584145449) (lf 7674611231267590848538) (lf 7584145449) (lf 7584145449)) (lf 3162479))) (node (node (node (lf 1237127) (lf 105557411659787) (lf 1237127) (lf 1237127)) (node (lf 16040583343) (lf 7822284272944942678060) (lf 16040583343) (lf 16040583343)) (node (lf 117112149942421) (lf 1103478676735262756) (lf 117112149942421) (lf 117112149942421)) (node (lf 2007219) (lf 8781650087062056714310) (lf 2007219) (lf 2007219))) (node (node (lf 1450129) (lf 1144026463994478603) (lf 1450129) (lf 1450129)) (node (lf 483373) (lf 1035951066443415604) (lf 483373) (lf 483373)) (node (lf 1794139) (lf 6493920521460625080328) (lf 1794139) (lf 1794139)) (lf 3293449)) (node (node (lf 1302559) (lf 102258474123288) (lf 1302559) (lf 1302559)) (node (lf 125908377247941) (lf 8855446067257749012544) (lf 125908377247941) (lf 125908377247941)) (node (lf 15101321425) (lf 8781623033578455236620) (lf 15101321425) (lf 15101321425)) (lf 3260743)) (node (node (lf 1035923583015338118) (lf 119852807651368) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8707854109071898083468) (lf 8486529214475047567450) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16040878251) (lf 7453376408669798318116) (lf 16040878251) (lf 16040878251)) (lf 3187075)))) (node (node (node (node (lf 77978150488493595035746308) (lf 136348502523928) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11745452195) (lf 1080969471201902632) (lf 11745452195) (lf 11745452195)) (node (lf 16040714439) (lf 9372063014101892137072) (lf 16040714439) (lf 16040714439)) (node (lf 62129856897071) (lf 8781623047872106397734) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1663115) (lf 864793387331960843) (lf 1663115) (lf 1663115)) (node (lf 8855301943827497320592) (lf 918836583665713204) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 122610110881991) (lf 1103500667370799146) (lf 122610110881991) (lf 122610110881991)) (lf 16712130775)) (node (node (lf 10182981044251920580612) (lf 1080983766665396314) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 140200686117023) (lf 9371810782835944980538) (lf 140200686117023) (lf 140200686117023)) (node (lf 14832853205) (lf 8191102041038283653128) (lf 14832853205) (lf 14832853205)) (lf 3227927)) (node (node (lf 1581201) (lf 1008918473160097816) (lf 1581201) (lf 1581201)) (node (lf 14027382921) (lf 9150593979034708475980) (lf 14027382921) (lf 14027382921)) (node (lf 1099008066820260036) (lf 828753600967917590) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3424599))) (node (node (node (lf 1089541) (lf 126452897726504) (lf 1089541) (lf 1089541)) (node (lf 97318390243469) (lf 1035947767908483112) (lf 97318390243469) (lf 97318390243469)) (node (lf 132505178579089) (lf 1103472078054785036) (lf 132505178579089) (lf 132505178579089)) (node (lf 16040911055) (lf 7969903263730184568880) (lf 16040911055) (lf 16040911055))) (node (node (lf 1187979) (lf 1116994971229945914) (lf 1187979) (lf 1187979)) (node (lf 12416508055) (lf 1035933474257109044) (lf 12416508055) (lf 12416508055)) (node (lf 9076770979996205891734) (lf 134706147819630) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 2007261)) (node (node (lf 13745439023113) (lf 1080990361923141643) (lf 13745439023113) (lf 13745439023113)) (node (lf 5033730115) (lf 9150666026733141884986) (lf 5033730115) (lf 5033730115)) (node (lf 105784551419033653416149022) (lf 6051198665889813790732) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3309863)) (node (node (lf 12013854883) (lf 1080981565829988376) (lf 12013854883) (lf 12013854883)) (node (lf 14698520779) (lf 9371954912317672259668) (lf 14698520779) (lf 14698520779)) (node (lf 131407143297191) (lf 7674737329858134196246) (lf 131407143297191) (lf 131407143297191)) (lf 3375457))) (node (node (node (lf 11074117765) (lf 954857684640038923) (lf 11074117765) (lf 11074117765)) (node (lf 4228243495) (lf 963864884029063212) (lf 4228243495) (lf 4228243495)) (node (lf 14430134419) (lf 1103503964429336596) (lf 14430134419) (lf 14430134419)) (node (lf 132507124990128) (lf 7674737351848366751806) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 1140957193) (lf 1035933474257109003) (lf 1140957193) (lf 1140957193)) (node (lf 1531963) (lf 1008923970718318644) (lf 1531963) (lf 1531963)) (node (lf 12691900407449987498008) (lf 1103500669518282826) (lf 12691900407449987498008) (lf 12691900407449987498008)) (lf 3195139)) (node (node (lf 120409073868947) (lf 119852807553048) (lf 120409073868947) (lf 120409073868947)) (node (lf 11953940565910645915652) (lf 8412679173491640680512) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 9371954918371161194654) (lf 6272586616372495335436) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3309887)) (node (node (lf 125355399856260) (lf 1144046255204073496) (lf 125355399856260) (lf 125355399856260)) (node (lf 112713566560397) (lf 8855464093750886432854) (lf 112713566560397) (lf 112713566560397)) (node (lf 8120999977) (lf 7453376403172240179226) (lf 8120999977) (lf 8120999977)) (lf 3309935))) (node (node (node (lf 22541666164741) (lf 119855827861556) (lf 22541666164741) (lf 22541666164741)) (node (lf 62125695672361) (lf 8412580083304722071596) (lf 62125695672361) (lf 62125695672361)) (node (lf 121510330671253) (lf 1103490771363348516) (lf 121510330671253) (lf 121510330671253)) (node (lf 1859795) (lf 8781623067663315697738) (lf 1859795) (lf 1859795))) (node (node (lf 1543675923) (lf 1026937272601968724) (lf 1543675923) (lf 1543675923)) (node (lf 1564735) (lf 1080989262411497524) (lf 1564735) (lf 1564735)) (node (lf 1558297154224209946) (lf 8191029983444245594120) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3244301)) (node (node (lf 4228112407) (lf 117653515960344) (lf 4228112407) (lf 4228112407)) (node (lf 56630687883331) (lf 8855464081656258527296) (lf 56630687883331) (lf 56630687883331)) (node (lf 1013431976714764496) (lf 8191029990041315360788) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3195211)) (node (node (lf 26940786663433) (lf 131948911951912) (lf 26940786663433) (lf 26940786663433)) (node (lf 6376005711) (lf 9372063002007264231514) (lf 6376005711) (lf 6376005711)) (node (lf 130857723248810) (lf 8781415882289246978086) (lf 130857723248810) (lf 130857723248810)) (lf 3383707))))) (node (node (node (node (node (lf 90117) (lf 136348502523915) (lf 90117) (lf 90117)) (node (lf 2751766537) (lf 981886979388424232) (lf 2751766537) (lf 2751766537)) (node (lf 6375989319) (lf 9150666047623862812768) (lf 6375989319) (lf 6375989319)) (node (lf 1941733) (lf 909828290939273254) (lf 1941733) (lf 1941733))) (node (node (lf 9740061028098481635332) (lf 126452897726516) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 91882494649641645491159056) (lf 8265096202707324796972) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 9003002018649834291348) (lf 1103512761596231716) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 2007269)) (node (node (lf 12013707411) (lf 1144030862645379156) (lf 12013707411) (lf 12013707411)) (node (lf 96114251527134608856825886) (lf 1144040757645852724) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 121510733373595) (lf 6272631650169745866760) (lf 121510733373595) (lf 121510733373595)) (lf 3211535)) (node (node (lf 1564831) (lf 139646432870424) (lf 1564831) (lf 1564831)) (node (lf 12027736550504854511622) (lf 9371981922920320254016) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 15369789603) (lf 891813891221798932) (lf 15369789603) (lf 15369789603)) (lf 3457357))) (node (node (node (lf 1597573) (lf 9060122664) (lf 1597573) (lf 1597573)) (node (lf 26941055131685) (lf 1026937269984591912) (lf 26941055131685) (lf 26941055131685)) (node (lf 12396644407632502292496) (lf 1103473177297993736) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 13503584176538181550126) (lf 7453376411968333201450) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 11611021453) (lf 963872583899070522) (lf 11611021453) (lf 11611021453)) (node (lf 1466531) (lf 1026922976333217844) (lf 1466531) (lf 1466531)) (node (lf 135804250415255) (lf 1103492971191943216) (lf 135804250415255) (lf 135804250415255)) (lf 16577781975)) (node (node (lf 47830433718291) (lf 1035951068658057312) (lf 47830433718291) (lf 47830433718291)) (node (lf 17114325167) (lf 8486466146488078221370) (lf 17114325167) (lf 17114325167)) (node (lf 1843421) (lf 891813890416492552) (lf 1843421) (lf 1843421)) (lf 3162395)) (node (node (lf 1335331) (lf 963886874261880856) (lf 1335331) (lf 1335331)) (node (lf 14564335753) (lf 9150621000632472748108) (lf 14564335753) (lf 14564335753)) (node (lf 1892455) (lf 7674611229068567592982) (lf 1892455) (lf 1892455)) (lf 3391835))) (node (node (node (lf 1409392645) (lf 136348502523944) (lf 1409392645) (lf 1409392645)) (node (lf 1062946280693907596) (lf 1035953265466703912) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 8855446076609906966672) (lf 1103492968776024076) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 140203773452463) (lf 909835988728627270) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1302667) (lf 918839882200645643) (lf 1302667) (lf 1302667)) (node (lf 12819161239) (lf 963882476215304244) (lf 12819161239) (lf 12819161239)) (node (lf 66526426882133) (lf 1103503967247908926) (lf 66526426882133) (lf 66526426882133)) (lf 1720444884563640414)) (node (node (lf 1269787) (lf 1144040758518464614) (lf 1269787) (lf 1269787)) (node (lf 15235326147) (lf 9150503900445091135552) (lf 15235326147) (lf 15235326147)) (node (lf 140202833862871) (lf 7010429357724455305228) (lf 140202833862871) (lf 140202833862871)) (lf 3309867)) (node (node (lf 29139809902627) (lf 1026943867054456856) (lf 29139809902627) (lf 29139809902627)) (node (lf 44535388921925) (lf 9150621005030519259220) (lf 44535388921925) (lf 44535388921925)) (node (lf 1108012517094375590) (lf 8191264178321450680342) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3514795))) (node (node (node (lf 7231862348606289805445) (lf 1080958476085461003) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12819243183) (lf 1080958476085526572) (lf 12819243183) (lf 12819243183)) (node (lf 48933972254741) (lf 1103496267982045206) (lf 48933972254741) (lf 48933972254741)) (node (lf 811091) (lf 7969903275824812474438) (lf 811091) (lf 811091))) (node (node (lf 5436219409) (lf 1116998269764829248) (lf 5436219409) (lf 5436219409)) (node (lf 104466155454634) (lf 1144031961552699444) (lf 104466155454634) (lf 104466155454634)) (node (lf 136904298930391) (lf 1103503968992739416) (lf 136904298930391) (lf 136904298930391)) (lf 3350935)) (node (node (lf 10403094669) (lf 136347495235608) (lf 10403094669) (lf 10403094669)) (node (lf 125908377182403) (lf 8265123235300205346880) (lf 125908377182403) (lf 125908377182403)) (node (lf 53332690018385) (lf 7969759128750899150860) (lf 53332690018385) (lf 53332690018385)) (lf 3178821)) (node (node (lf 10846892702916925472774) (lf 1026915279751708712) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 130306155323533) (lf 9371981935014948159574) (lf 130306155323533) (lf 130306155323533)) (node (lf 1621361844068073512) (lf 6494019616045590200356) (lf 1621361844068073512) (lf 1621361844068073512)) (lf 3252619)))) (node (node (node (node (lf 155655) (lf 102263641554968) (lf 155655) (lf 155655)) (node (lf 10994466657705893576714) (lf 1116994970222805032) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 14027448519) (lf 9371981942711529554020) (lf 14027448519) (lf 14027448519)) (node (lf 16175177933) (lf 1071957877524906022) (lf 16175177933) (lf 16175177933))) (node (node (lf 106507) (lf 131950724382772) (lf 106507) (lf 106507)) (node (lf 106114751766673) (lf 9150593961442522431532) (lf 106114751766673) (lf 106114751766673)) (node (lf 48934106488855) (lf 1103496269055787046) (lf 48934106488855) (lf 48934106488855)) (lf 8121147495)) (node (node (lf 14161207443) (lf 1035945571099918422) (lf 14161207443) (lf 14161207443)) (node (lf 106115691405487) (lf 7527136375461634375738) (lf 106115691405487) (lf 106115691405487)) (node (lf 120410684874907) (lf 7305649318299359805448) (lf 120410684874907) (lf 120410684874907)) (lf 3326223)) (node (node (lf 14966579355) (lf 1116994970222805016) (lf 14966579355) (lf 14966579355)) (node (lf 15503909063) (lf 7896161338824648720460) (lf 15503909063) (lf 15503909063)) (node (lf 1859779) (lf 8191327227616722354196) (lf 1859779) (lf 1859779)) (lf 3293521))) (node (node (node (lf 1204363) (lf 102263909990440) (lf 1204363) (lf 1204363)) (node (lf 3288702989) (lf 1008923970718318632) (lf 3288702989) (lf 3288702989)) (node (lf 15101206735) (lf 1103489669972656136) (lf 15101206735) (lf 15101206735)) (node (lf 16175194287) (lf 7969930282029413957674) (lf 16175194287) (lf 16175194287))) (node (node (lf 7527046280383705464964) (lf 1026922978682372154) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 29140480991253) (lf 1144016568389681204) (lf 29140480991253) (lf 29140480991253)) (node (lf 135804653068487) (lf 1103512762401538096) (lf 135804653068487) (lf 135804653068487)) (lf 206716307161176)) (node (node (lf 10256777027746147745798) (lf 1117015860944044043) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 175926223028272) (lf 9371927876426256826426) (lf 175926223028272) (lf 175926223028272)) (node (lf 1826911) (lf 7305793433487435923464) (lf 1826911) (lf 1826911)) (lf 3293467)) (node (node (lf 3422871587) (lf 1080980466318344216) (lf 3422871587) (lf 3422871587)) (node (lf 118761216065672) (lf 8412679184486756958292) (lf 118761216065672) (lf 118761216065672)) (node (lf 61029808365639) (lf 7969786155846221561878) (lf 61029808365639) (lf 61029808365639)) (lf 3162463))) (node (node (node (lf 4630683653) (lf 94561490010123) (lf 4630683653) (lf 4630683653)) (node (lf 3288719403) (lf 1080990361923141672) (lf 3288719403) (lf 3288719403)) (node (lf 6107619411) (lf 1103472078591655956) (lf 6107619411) (lf 6107619411)) (node (lf 7584210993) (lf 1071965575314260038) (lf 7584210993) (lf 7584210993))) (node (node (lf 1433735) (lf 981890280943468608) (lf 1433735) (lf 1433735)) (node (lf 1107989974287270054) (lf 963886874261880884) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 66526426882073) (lf 1103512763743715396) (lf 66526426882073) (lf 66526426882073)) (lf 140204243271902)) (node (node (lf 10671579283) (lf 1144050654123114616) (lf 10671579283) (lf 10671579283)) (node (lf 14161633475) (lf 8265096213702441074752) (lf 14161633475) (lf 14161633475)) (node (lf 140202699612375) (lf 7674512144379207122956) (lf 140202699612375) (lf 140202699612375)) (lf 3309873)) (node (node (lf 55528894341157) (lf 1144037459110920216) (lf 55528894341157) (lf 55528894341157)) (node (lf 1495239061920104460) (lf 8486484176279750525014) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 8121016421) (lf 8781623039076013375510) (lf 8121016421) (lf 8121016421)) (lf 3506533))) (node (node (node (lf 319495) (lf 102258474123275) (lf 319495) (lf 319495)) (node (lf 16040452267) (lf 8043618180232095678508) (lf 16040452267) (lf 16040452267)) (node (lf 1531272257522401300) (lf 1103496268250480666) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 2023669) (lf 8781587036667273412678) (lf 2023669) (lf 2023669))) (node (node (lf 14026940557) (lf 1144019867797536832) (lf 14026940557) (lf 14026940557)) (node (lf 855786745484361882) (lf 1117012562409111604) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 16711885013) (lf 7305541231908302716936) (lf 16711885013) (lf 16711885013)) (lf 3211529)) (node (node (lf 1810573) (lf 963864884028997656) (lf 1810573) (lf 1810573)) (node (lf 15369674949) (lf 9371927879724791709760) (lf 15369674949) (lf 15369674949)) (node (lf 15101321437) (lf 7453376395475658784780) (lf 15101321437) (lf 15101321437)) (lf 3162439)) (node (node (lf 10847144907794593103878) (lf 105557411659816) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8707800064226900869260) (lf 8412724223781565628506) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15906660555) (lf 7453277329477995986980) (lf 15906660555) (lf 15906660555)) (lf 3449251)))) (node (node (node (node (lf 286739) (lf 117656804573208) (lf 286739) (lf 286739)) (node (lf 102815948431523) (lf 1008911876090232872) (lf 102815948431523) (lf 102815948431523)) (node (lf 14966972619) (lf 9150666050922397696102) (lf 14966972619) (lf 14966972619)) (node (lf 15906480301) (lf 7674755353052736733222) (lf 15906480301) (lf 15906480301))) (node (node (lf 1155211) (lf 139647037456436) (lf 1155211) (lf 1155211)) (node (lf 864788446912544912) (lf 8855473077860397006892) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 103367511405016791359471638) (lf 1103489672254357546) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 7986798679)) (node (node (lf 1220629) (lf 1144031962157006934) (lf 1220629) (lf 1220629)) (node (lf 12953575583) (lf 8265006138411358617658) (lf 12953575583) (lf 12953575583)) (node (lf 990912328639266970) (lf 7010510420318724866056) (lf 990912328639266970) (lf 990912328639266970)) (lf 3326229)) (node (node (lf 1581215) (lf 1080969471201902616) (lf 1581215) (lf 1581215)) (node (lf 14564253893) (lf 9150539935839179931724) (lf 14564253893) (lf 14564253893)) (node (lf 1603336999258325028) (lf 7674584207470803320854) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3424597))) (node (node (node (lf 1597587) (lf 116557561364520) (lf 1597587) (lf 1597587)) (node (lf 95119232770189) (lf 1117010363385823272) (lf 95119232770189) (lf 95119232770189)) (node (lf 16174948557) (lf 1103500665089097736) (lf 16174948557) (lf 16174948557)) (node (lf 140203907735759) (lf 7453376415266868084784) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 647199) (lf 1035930178205564986) (lf 647199) (lf 647199)) (node (lf 12416606359) (lf 981890277923356724) (lf 12416606359) (lf 12416606359)) (node (lf 9076798002144061571270) (lf 134704134553680) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 1121531563521802424)) (node (node (lf 14429642899) (lf 1080989264223535204) (lf 14429642899) (lf 14429642899)) (node (lf 106115624272048) (lf 9150611983537613340730) (lf 106115624272048) (lf 106115624272048)) (node (lf 69825498701903) (lf 8781650052977196253192) (lf 69825498701903) (lf 69825498701903)) (lf 3211559)) (node (node (lf 12013838499) (lf 1008923970718318616) (lf 12013838499) (lf 12013838499)) (node (lf 12175202411205714526218) (lf 8486511196778003169364) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 127008828350631) (lf 7674701301061115166742) (lf 127008828350631) (lf 127008828350631)) (lf 3293535))) (node (node (node (lf 11074084997) (lf 837764098019508268) (lf 11074084997) (lf 11074084997)) (node (lf 3154468903) (lf 837764092583641132) (lf 3154468903) (lf 3154468903)) (node (lf 14295916691) (lf 1103489670777962516) (lf 14295916691) (lf 14295916691)) (node (lf 132507191877809) (lf 999917876880851032) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1695919) (lf 1026926277217255488) (lf 1695919) (lf 1695919)) (node (lf 1107989973884518550) (lf 1080980466318344244) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 66526963769369) (lf 1103503967784779846) (lf 66526963769369) (lf 66526963769369)) (lf 1148553160883421374)) (node (node (lf 14698111123) (lf 112155286634520) (lf 14698111123) (lf 14698111123)) (node (lf 55531042086981) (lf 9150539929242110165056) (lf 55531042086981) (lf 55531042086981)) (node (lf 140202699579551) (lf 7305586270103599759372) (lf 140202699579551) (lf 140202699579551)) (lf 3211583)) (node (node (lf 94569074278532) (lf 1080990361923141656) (lf 94569074278532) (lf 94569074278532)) (node (lf 130306155323595) (lf 8855446079352376918102) (lf 130306155323595) (lf 130306155323595)) (node (lf 8121016361) (lf 972878684917268506) (lf 8121016361) (lf 8121016361)) (lf 3244399))) (node (node (node (lf 1368199) (lf 105562444922932) (lf 1368199) (lf 1368199)) (node (lf 1450033) (lf 7896071249239915102252) (lf 1450033) (lf 1450033)) (node (lf 121510599237829) (lf 134702523777060) (lf 121510599237829) (lf 121510599237829)) (node (lf 2023651) (lf 7969930299621600002122) (lf 2023651) (lf 2023651))) (node (node (lf 1712273) (lf 963886877550231636) (lf 1712273) (lf 1712273)) (node (lf 532533) (lf 1080987063388209204) (lf 532533) (lf 532533)) (node (lf 52232909840411) (lf 828743704423596040) (lf 52232909840411) (lf 52232909840411)) (lf 3326217)) (node (node (lf 2080595991) (lf 105557411659800) (lf 2080595991) (lf 2080595991)) (node (lf 125908377182341) (lf 9150593972437638709312) (lf 125908377182341) (lf 125908377182341)) (node (lf 15101305049) (lf 828744804740546580) (lf 15101305049) (lf 15101305049)) (lf 3293511)) (node (node (lf 26940786663461) (lf 123151745187880) (lf 26940786663461) (lf 26940786663461)) (node (lf 1695823) (lf 8855464095949909688410) (lf 1695823) (lf 1695823)) (node (lf 16040681643) (lf 7969885242734605287460) (lf 16040681643) (lf 16040681643)) (lf 3219847)))) (node (node (node (node (lf 1106053) (lf 136347495104523) (lf 1106053) (lf 1106053)) (node (lf 12550791339) (lf 1144019866924613672) (lf 12550791339) (lf 12550791339)) (node (lf 16040845519) (lf 1103458883646619656) (lf 16040845519) (lf 16040845519)) (node (lf 13503584177088541540430) (lf 8781650069469870669862) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 1155085) (lf 918836583665713163) (lf 1155085) (lf 1155085)) (node (lf 1080969475564880016) (lf 954865381221548084) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 135804653084887) (lf 134702523875376) (lf 135804653084887) (lf 135804653084887)) (lf 2040055)) (node (node (lf 14295408787) (lf 1117012563415990362) (lf 14295408787) (lf 14295408787)) (node (lf 12819325103) (lf 9150503897146556252218) (lf 12819325103) (lf 12819325103)) (node (lf 14832853197) (lf 8781397851398063046664) (lf 14832853197) (lf 14832853197)) (lf 3277079)) (node (node (lf 1843345) (lf 1026932871938015256) (lf 1843345) (lf 1843345)) (node (lf 14564253833) (lf 8486529206778466173004) (lf 14564253833) (lf 14564253833)) (node (lf 1099008066820260004) (lf 7674593214670058078230) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3178841))) (node (node (node (lf 872488965) (lf 126450682626059) (lf 872488965) (lf 872488965)) (node (lf 130304007577741) (lf 1026943867054456872) (lf 130304007577741) (lf 130304007577741)) (node (lf 16175079633) (lf 1103475376589717516) (lf 16175079633) (lf 16175079633)) (node (lf 16040911023) (lf 8191327243009885143088) (lf 16040911023) (lf 16040911023))) (node (node (lf 1187975) (lf 1116994970222805003) (lf 1187975) (lf 1187975)) (node (lf 16577405095) (lf 1080969471201902644) (lf 16577405095) (lf 16577405095)) (node (lf 9076798002144061472918) (lf 1103489673596534846) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 1941725)) (node (node (lf 48929945346069) (lf 1117019160485757030) (lf 48929945346069) (lf 48929945346069)) (node (lf 5033746499) (lf 9372062984415078187066) (lf 5033746499) (lf 5033746499)) (node (lf 105785658228184424395685918) (lf 6124985642184786214924) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3326247)) (node (node (lf 15235080355) (lf 1117010363385823256) (lf 15235080355) (lf 15235080355)) (node (lf 14698537163) (lf 8486529211176512684116) (lf 14698537163) (lf 14698537163)) (node (lf 135805189808295) (lf 8191246163922941165590) (lf 135805189808295) (lf 135805189808295)) (lf 3408225))) (node (node (node (lf 13221601413) (lf 981879282806915083) (lf 13221601413) (lf 13221601413)) (node (lf 7449468967) (lf 981879282806980652) (lf 7449468967) (lf 7449468967)) (node (lf 14698569923) (lf 1103512760522489876) (lf 14698569923) (lf 14698569923)) (node (lf 1085498367919390896) (lf 7969930293024530235454) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 3288473613) (lf 1035933476740448320) (lf 3288473613) (lf 3288473613)) (node (lf 34638576050203) (lf 1026938369496236084) (lf 34638576050203) (lf 34638576050203)) (node (lf 12691900407449987481624) (lf 1103503968053215306) (lf 12691900407449987481624) (lf 12691900407449987481624)) (lf 3252619)) (node (node (lf 8043618172539877081226) (lf 123151745089560) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 11953940565911115702276) (lf 8486466149786613104704) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 9371954918371161129118) (lf 7453178237092054122508) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3350935)) (node (node (lf 1026915284114751620) (lf 1144050653250650136) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 121509793849485) (lf 9150611998930776129622) (lf 121509793849485) (lf 121509793849485)) (node (lf 8121098281) (lf 7674737332057157451802) (lf 8121098281) (lf 8121098281)) (lf 3342703))) (node (node (node (lf 22541666230281) (lf 119856096297012) (lf 22541666230281) (lf 22541666230281)) (node (lf 62126769446957) (lf 8486367059599694495788) (lf 62126769446957) (lf 62126769446957)) (node (lf 9003002018649834406084) (lf 1103492970386636836) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1859763) (lf 8781623070961850581072) (lf 1859763) (lf 1859763))) (node (node (lf 1812111379) (lf 1035944469373550603) (lf 1812111379) (lf 1812111379)) (node (lf 69823350956091) (lf 1117018059967332404) (lf 69823350956091) (lf 69823350956091)) (node (lf 1558295504352788506) (lf 6051225685288554807304) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3260685)) (node (node (lf 6375596055) (lf 123151745187864) (lf 6375596055) (lf 6375596055)) (node (lf 56630687948871) (lf 9150611986836148224064) (lf 56630687948871) (lf 56630687948871)) (node (lf 6913040483) (lf 6125057704176870785044) (lf 6913040483) (lf 6913040483)) (lf 3244363)) (node (node (lf 3288670247) (lf 136347495333928) (lf 3288670247) (lf 3288670247)) (node (lf 7449747535) (lf 8486529217773582450784) (lf 7449747535) (lf 7449747535)) (node (lf 130857723052202) (lf 828759099599880230) (lf 130857723052202) (lf 130857723052202)) (lf 3408255))))) (node (node (node (node (node (lf 155653) (lf 94560952975371) (lf 155653) (lf 155653)) (node (lf 3288670217) (lf 1026922976333217832) (lf 3288670217) (lf 3288670217)) (node (lf 7449731143) (lf 9372063005305799114848) (lf 7449731143) (lf 7449731143)) (node (lf 1941709) (lf 936849888703545382) (lf 1941709) (lf 1941709))) (node (node (lf 9740061028098951421958) (lf 126450682724363) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 106114751783085) (lf 8265105209906579554348) (lf 106114751783085) (lf 106114751783085)) (node (lf 1761367) (lf 1103478676869480486) (lf 1761367) (lf 1761367)) (lf 2007253)) (node (node (lf 14161191059) (lf 981902375571374166) (lf 14161191059) (lf 14161191059)) (node (lf 11732696719620923834398) (lf 1117024657037197364) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 122610245066955) (lf 6493992579054663139336) (lf 122610245066955) (lf 122610245066955)) (lf 3244303)) (node (node (lf 1826975) (lf 864793387331960856) (lf 1826975) (lf 1826975)) (node (lf 98531217821735768159698950) (lf 9150666030031676768320) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1892579) (lf 972878684514615316) (lf 1892579) (lf 1892579)) (lf 3178833))) (node (node (node (lf 1138823) (lf 3489988619) (lf 1138823) (lf 1138823)) (node (lf 26941055131661) (lf 1035944469373550632) (lf 26941055131661) (lf 26941055131661)) (node (lf 12396716465226540220432) (lf 1103478674856214536) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 16175194343) (lf 7674737340853250474026) (lf 16175194343) (lf 16175194343))) (node (node (lf 11610988677) (lf 981886982408585274) (lf 11610988677) (lf 11610988677)) (node (lf 1466515) (lf 1035930175722176564) (lf 1466515) (lf 1466515)) (node (lf 122609976631495) (lf 1103496269726875696) (lf 122609976631495) (lf 122609976631495)) (lf 2023655)) (node (node (lf 47830836387863) (lf 1035951066443415563) (lf 47830836387863) (lf 47830836387863)) (node (lf 17114325151) (lf 9150548933142830039098) (lf 17114325151) (lf 17114325151)) (node (lf 14832804045) (lf 972878683709308936) (lf 14832804045) (lf 14832804045)) (lf 3195163)) (node (node (lf 2617548835) (lf 1008922871206674456) (lf 2617548835) (lf 2617548835)) (node (lf 118761216065732) (lf 9150666036628746534988) (lf 118761216065732) (lf 118761216065732)) (node (lf 7449927751) (lf 7969759134248457289750) (lf 7449927751) (lf 7449927751)) (lf 3440987))) (node (node (node (lf 2483134469) (lf 136348770959400) (lf 2483134469) (lf 2483134469)) (node (lf 1062944631225090188) (lf 1080989262411497512) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1728595) (lf 1103496267310956556) (lf 1728595) (lf 1728595)) (node (lf 9372026984762097385646) (lf 936857586492899398) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1433739) (lf 954868683179196480) (lf 1433739) (lf 1433739)) (node (lf 16577454247) (lf 1026932871938015284) (lf 16577454247) (lf 16577454247)) (node (lf 48934106603545) (lf 1103490773510832196) (lf 48934106603545) (lf 48934106603545)) (lf 1720444884563509310)) (node (node (lf 10404224882845061103626) (lf 1117024658043895920) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 13624729795) (lf 9371864829330008408128) (lf 13624729795) (lf 13624729795)) (node (lf 140202833862863) (lf 7231790286609372577804) (lf 140202833862863) (lf 140202833862863)) (lf 3178801)) (node (node (lf 29140078370853) (lf 1035951066443415576) (lf 29140078370853) (lf 29140078370853)) (node (lf 44535388921869) (lf 9150666041026793046100) (lf 44535388921869) (lf 44535388921869)) (node (lf 1108016365720617126) (lf 7969930271034297679894) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3375461))) (node (node (node (lf 1105927) (lf 1116987273641295883) (lf 1105927) (lf 1105927)) (node (lf 16040468655) (lf 1116987273641361452) (lf 16040468655) (lf 16040468655)) (node (lf 1531272257522516036) (lf 1103500666028621846) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 811059) (lf 8191264204709729747014) (lf 811059) (lf 811059))) (node (node (lf 9731940489) (lf 1116998268757737483) (lf 9731940489) (lf 9731940489)) (node (lf 104466155454618) (lf 1026940568519524404) (lf 104466155454618) (lf 104466155454618)) (node (lf 16711885015) (lf 1103512765085892696) (lf 16711885015) (lf 16711885015)) (lf 3514795)) (node (node (lf 14832328845) (lf 139646432772120) (lf 14832328845) (lf 14832328845)) (node (lf 14295867589) (lf 8412697187890150195264) (lf 14295867589) (lf 14295867589)) (node (lf 1585320401457315920) (lf 891813890684928012) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3195205)) (node (node (lf 88859811084653856798556166) (lf 1080958476085461032) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 130305886822541) (lf 9150666042126304673878) (lf 130305886822541) (lf 130305886822541)) (node (lf 1621361844068057128) (lf 828759099465662500) (lf 1621361844068057128) (lf 1621361844068057128)) (lf 3375481)))) (node (node (node (node (lf 155659) (lf 102258473893899) (lf 155659) (lf 155659)) (node (lf 10994520702000933650442) (lf 1144016568389681192) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 14966989007) (lf 9150666049822886068324) (lf 14966989007) (lf 14966989007)) (node (lf 16175177901) (lf 7305766428382346068006) (lf 16175177901) (lf 16175177901))) (node (node (lf 221195) (lf 136348502523956) (lf 221195) (lf 221195)) (node (lf 132504104607917) (lf 8486529189186280128556) (lf 132504104607917) (lf 132504104607917)) (node (lf 47834326425623) (lf 1103500667102363686) (lf 47834326425623) (lf 47834326425623)) (lf 8121147479)) (node (node (lf 12013756563) (lf 1035945568885194763) (lf 12013756563) (lf 12013756563)) (node (lf 106115691405471) (lf 7822284280641524072506) (lf 106115691405471) (lf 106115691405471)) (node (lf 999920078253867210) (lf 6272640657369000624136) (lf 999920078253867210) (lf 999920078253867210)) (lf 3178773)) (node (node (lf 12819095703) (lf 981890277923356696) (lf 12819095703) (lf 12819095703)) (node (lf 127008023044291) (lf 8043735291414593568844) (lf 127008023044291) (lf 127008023044291)) (node (lf 1859747) (lf 7674539171474529533974) (lf 1859747) (lf 1859747)) (lf 3342673))) (node (node (node (lf 1335435) (lf 105562176487464) (lf 1335435) (lf 1335435)) (node (lf 97318390292645) (lf 1026938369496236072) (lf 97318390292645) (lf 97318390292645)) (node (lf 16174948559) (lf 1103490769484300296) (lf 16174948559) (lf 16174948559)) (node (lf 140203907735783) (lf 8781623050071129653290) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 253969) (lf 1026922978950807610) (lf 253969) (lf 253969)) (node (lf 1387137825643986964) (lf 918839882200645684) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 122609976533143) (lf 134702926594110) (lf 122609976533143) (lf 122609976533143)) (lf 136905708437720)) (node (node (lf 10256777031044749778950) (lf 1117015862219309152) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 12953575609) (lf 9150593969139103825978) (lf 12953575609) (lf 12953575609)) (node (lf 53332690034775) (lf 7453376393276635529224) (lf 53332690034775) (lf 53332690034775)) (lf 3326235)) (node (node (lf 6644097059) (lf 1117009263874179096) (lf 6644097059) (lf 6644097059)) (node (lf 118761216049288) (lf 8855401042256591503444) (lf 118761216049288) (lf 118761216049288)) (node (lf 61029808136231) (lf 936849887629803542) (lf 61029808136231) (lf 61029808136231)) (lf 3211615))) (node (node (node (lf 4630814725) (lf 94567328546860) (lf 4630814725) (lf 4630814725)) (node (lf 3288719399) (lf 1117019159478976552) (lf 3288719399) (lf 3288719399)) (node (lf 14430150867) (lf 1103473178103300116) (lf 14430150867) (lf 14430150867)) (node (lf 62129856716849) (lf 936859785516154954) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1695879) (lf 981890277923356683) (lf 1695879) (lf 1695879)) (node (lf 1107989974287270038) (lf 1008922871206674484) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 66526963769429) (lf 1103492972668338246) (lf 66526963769429) (lf 66526963769429)) (lf 140204243271870)) (node (node (lf 12550660251) (lf 3489988632) (lf 12550660251) (lf 12550660251)) (node (lf 15235375299) (lf 8412670166292385923136) (lf 15235375299) (lf 15235375299)) (node (lf 122610245099679) (lf 7969660049559096819724) (lf 122610245099679) (lf 122610245099679)) (lf 3391797)) (node (node (lf 88255274378863047984037892) (lf 1035953265466703896) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1495237412451287052) (lf 9150566962934502342742) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 6913040425) (lf 6493992588950267789338) (lf 6913040425) (lf 6913040425)) (lf 3309929))) (node (node (node (lf 581639) (lf 102263909990452) (lf 581639) (lf 581639)) (node (lf 12819226791) (lf 8264979109117012951084) (lf 12819226791) (lf 12819226791)) (node (lf 119311307530437) (lf 1103473179177041956) (lf 119311307530437) (lf 119311307530437)) (node (lf 2007267) (lf 8191327255104513048646) (lf 2007267) (lf 2007267))) (node (node (lf 1187977) (lf 1035940071326973963) (lf 1187977) (lf 1187977)) (node (lf 532539) (lf 1144034160575987764) (lf 532539) (lf 532539)) (node (lf 16711950553) (lf 6051198663690790535176) (lf 16711950553) (lf 16711950553)) (lf 3227913)) (node (node (lf 14832279693) (lf 1008900880973791256) (lf 14832279693) (lf 14832279693)) (node (lf 14295801989) (lf 8412724209487914467392) (lf 14295801989) (lf 14295801989)) (node (lf 123710025179345) (lf 7969885229540465754124) (lf 123710025179345) (lf 123710025179345)) (lf 3211591)) (node (node (lf 15503515811) (lf 116553870114856) (lf 15503515811) (lf 15503515811)) (node (lf 8707854109071898132620) (lf 8486511200076538052698) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15906463915) (lf 891813892295540772) (lf 15906463915) (lf 15906463915)) (lf 3506553)))) (node (node (node (node (lf 548883) (lf 119856096296984) (lf 548883) (lf 548883)) (node (lf 11611234467) (lf 1026926274868150312) (lf 11611234467) (lf 11611234467)) (node (lf 16040714443) (lf 9372026979807314968678) (lf 16040714443) (lf 16040714443)) (node (lf 1957999) (lf 7969930279830390702118) (lf 1957999) (lf 1957999))) (node (node (lf 1269899) (lf 139646432870411) (lf 1269899) (lf 1269899)) (node (lf 1080969475564880044) (lf 9150666019036560490540) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 119311441748167) (lf 1103490771766001706) (lf 119311441748167) (lf 119311441748167)) (lf 17114800375)) (node (node (lf 46732801155093) (lf 1144031961552699403) (lf 46732801155093) (lf 46732801155093)) (node (lf 17114341567) (lf 8855301948771138011194) (lf 17114341567) (lf 17114341567)) (node (lf 999919527894007962) (lf 7305658325498614562824) (lf 999919527894007962) (lf 999919527894007962)) (lf 3162391)) (node (node (lf 1843359) (lf 1116998268757737496) (lf 1843359) (lf 1843359)) (node (lf 13356277897) (lf 8265105227498765598796) (lf 13356277897) (lf 13356277897)) (node (lf 125909316706469) (lf 7969732112650693017622) (lf 125909316706469) (lf 125909316706469)) (lf 3490133))) (node (node (node (lf 1597603) (lf 123154362794024) (lf 1597603) (lf 1597603)) (node (lf 130303739125925) (lf 1144031961552699432) (lf 130303739125925) (lf 130303739125925)) (node (lf 14027432081) (lf 1103503963624030216) (lf 14027432081) (lf 14027432081)) (node (lf 140203907735727) (lf 7969885249331675054128) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 647215) (lf 1080966172666970123) (lf 647215) (lf 647215)) (node (lf 12819308711) (lf 1008911876090232884) (lf 12819308711) (lf 12819308711)) (node (lf 8191327264458147414166) (lf 134704671424600) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 136905573990584)) (node (node (lf 14429708439) (lf 1117018061242564708) (lf 14429708439) (lf 14429708439)) (node (lf 1597507) (lf 9150620990736868098106) (lf 1597507) (lf 1597507)) (node (lf 69825498701855) (lf 5534689831825006821388) (lf 69825498701855) (lf 69825498701855)) (lf 3227943)) (node (node (lf 15235063971) (lf 1026938369496236056) (lf 15235063971) (lf 15235063971)) (node (lf 12175256455500754599946) (lf 8855446078252865290324) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 135805726941383) (lf 7674728322658879438870) (lf 135805726941383) (lf 135805726941383)) (lf 3318163))) (node (node (node (lf 13221568645) (lf 864785690750451723) (lf 13221568645) (lf 13221568645)) (node (lf 4228243499) (lf 864785690750517292) (lf 4228243499) (lf 4228243499)) (node (lf 14698602707) (lf 1103490770289606676) (lf 14698602707) (lf 14698602707)) (node (lf 132507057660081) (lf 1071975470918910040) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 7600842271574581133446) (lf 1026926277485690944) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 16711688377) (lf 1117009263874179124) (lf 16711688377) (lf 16711688377)) (node (lf 12691792317210438565912) (lf 1103512763877933126) (lf 12691792317210438565912) (lf 12691792317210438565912)) (lf 3162371)) (node (node (lf 14698373275) (lf 116553870016536) (lf 14698373275) (lf 14698373275)) (node (lf 11953868503918561476612) (lf 8043744292016778559552) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 9371954918371161194702) (lf 7674521151578461880332) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3244351)) (node (node (lf 125355869642914) (lf 1117019159478976536) (lf 125355869642914) (lf 125355869642914)) (node (lf 114912724082829) (lf 9150593984532266614870) (lf 114912724082829) (lf 114912724082829)) (node (lf 8121098341) (lf 7674701303260138422298) (lf 8121098341) (lf 8121098341)) (lf 3260783))) (node (node (node (lf 1630343) (lf 116557292929076) (lf 1630343) (lf 1630343)) (node (lf 26941189365801) (lf 8043645201829859950636) (lf 26941189365801) (lf 26941189365801)) (node (lf 121510599237781) (lf 1103486373316771876) (lf 121510599237781) (lf 121510599237781)) (node (lf 2023635) (lf 8191291228506517274698) (lf 2023635) (lf 2023635))) (node (node (lf 14027202705) (lf 1008922873824018516) (lf 14027202705) (lf 14027202705)) (node (lf 532525) (lf 1117015860944044084) (lf 532525) (lf 532525)) (node (lf 1558297154224275530) (lf 6124994647185017716744) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3178765)) (node (node (lf 4228112411) (lf 112155286732824) (lf 4228112411) (lf 4228112411)) (node (lf 8412670172895966150788) (lf 9371954901322555981888) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15101305041) (lf 7674521155976508391444) (lf 15101305041) (lf 15101305041)) (lf 3342663)) (node (node (lf 22542605918217) (lf 125351036878888) (lf 22542605918217) (lf 22542605918217)) (node (lf 5436465227) (lf 9150612001129799385178) (lf 5436465227) (lf 5436465227)) (node (lf 15235375275) (lf 7969903257133114802212) (lf 15235375275) (lf 15235375275)) (lf 3416479)))) (node (node (node (node (lf 1138821) (lf 139647037456408) (lf 1138821) (lf 1138821)) (node (lf 12550758563) (lf 1117004865827602472) (lf 12550758563) (lf 12550758563)) (node (lf 1712209) (lf 1103463281693196296) (lf 1712209) (lf 1712209)) (node (lf 13503521126143398363182) (lf 891813892698193962) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 9887652990688889487364) (lf 918836587893719098) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1080969475564863632) (lf 963872580610506804) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 122610110881943) (lf 1103486374122078256) (lf 122610110881943) (lf 122610110881943)) (lf 17114783975)) (node (node (lf 14295408773) (lf 1117012562409111563) (lf 14295408773) (lf 14295408773)) (node (lf 12819325087) (lf 8265096210403906191418) (lf 12819325087) (lf 12819325087)) (node (lf 1810651) (lf 7305676339897124077576) (lf 1810651) (lf 1810651)) (lf 3293463)) (node (node (lf 1843393) (lf 1035940071326973976) (lf 1843393) (lf 1843393)) (node (lf 14564335813) (lf 8855464088253328293964) (lf 14564335813) (lf 14564335813)) (node (lf 1099004218327990436) (lf 7969741119849947774998) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3277145))) (node (node (node (lf 1409359877) (lf 126453166161960) (lf 1409359877) (lf 1409359877)) (node (lf 130303739076749) (lf 1035951066443415592) (lf 130303739076749) (lf 130303739076749)) (node (lf 15101206673) (lf 1103478675124649996) (lf 15101206673) (lf 15101206673)) (node (lf 17114718415) (lf 8781623053369664536624) (lf 17114718415) (lf 17114718415))) (node (node (lf 1302673) (lf 1116994971498381370) (lf 1302673) (lf 1302673)) (node (lf 16577405079) (lf 1116998268757737524) (lf 16577405079) (lf 16577405079)) (node (lf 9076798001593970114710) (lf 1103490773108179006) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 16376496348)) (node (node (lf 48929945346057) (lf 1117019159478976523) (lf 48929945346057) (lf 48929945346057)) (node (lf 13356277955) (lf 7896125303430559924288) (lf 13356277955) (lf 13356277955)) (node (lf 105785658223678075989245982) (lf 6272559594774731063308) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3162411)) (node (node (lf 12013887651) (lf 1144031961552699416) (lf 12013887651) (lf 12013887651)) (node (lf 14698504387) (lf 8855464092651374805076) (lf 14698504387) (lf 14698504387)) (node (lf 1108016365720846534) (lf 8781541974282720559126) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3440993))) (node (node (node (lf 11074183301) (lf 1008900880973791243) (lf 11074183301) (lf 11074183301)) (node (lf 7449600047) (lf 1008900880973856812) (lf 7449600047) (lf 7449600047)) (node (lf 14698569875) (lf 1103478675795738646) (lf 14698569875) (lf 14698569875)) (node (lf 132507124760752) (lf 7453376426261984362564) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 5435957261) (lf 1080969472745799744) (lf 5435957261) (lf 5435957261)) (node (lf 105015911276699) (lf 1035945568885194804) (lf 105015911276699) (lf 105015911276699)) (node (lf 123709622509781) (lf 1103512764146368586) (lf 123709622509781) (lf 123709622509781)) (lf 3260675)) (node (node (lf 1269909) (lf 125351036780568) (lf 1269909) (lf 1269909)) (node (lf 14295802051) (lf 8855401031261475225664) (lf 14295802051) (lf 14295802051)) (node (lf 9371954918370892693662) (lf 6493992581253686394892) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3506497)) (node (node (lf 125355869642884) (lf 94561490010152) (lf 125355869642884) (lf 125355869642884)) (node (lf 130305886871693) (lf 9371972927815693402198) (lf 130305886871693) (lf 130305886871693)) (node (lf 1621361844068073572) (lf 7969930273233320935450) (lf 1621361844068073572) (lf 1621361844068073572)) (lf 3482023))) (node (node (node (lf 79790579942186610048679940) (lf 123154631229492) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 62126769446953) (lf 8855301941074556616748) (lf 62126769446953) (lf 62126769446953)) (node (lf 9003002018649834406036) (lf 1103496268921569316) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 1728691)) (node (node (lf 1812127763) (lf 1117009264881107028) (lf 1812127763) (lf 1812127763)) (node (lf 69823350956063) (lf 1144039658134208564) (lf 69823350956063) (lf 69823350956063)) (node (lf 122610379350227) (lf 6125012661583527231496) (lf 122610379350227) (lf 122610379350227)) (lf 3293453)) (node (node (lf 6375858207) (lf 125351036878872) (lf 6375858207) (lf 6375858207)) (node (lf 12027664488512300269574) (lf 9371972915721065496640) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 15504023779) (lf 6493992585651732906004) (lf 15504023779) (lf 15504023779)) (lf 3342667)) (node (node (lf 2751782921) (lf 139646432870440) (lf 2751782921) (lf 2751782921)) (node (lf 5302214727) (lf 8855464099248444571744) (lf 5302214727) (lf 5302214727)) (node (lf 129757540335786) (lf 855785095410728998) (lf 129757540335786) (lf 129757540335786)) (lf 3441023))))) (node (node (node (node (node (lf 286725) (lf 9060122648) (lf 286725) (lf 286725)) (node (lf 32438613270563) (lf 1035930175722176552) (lf 32438613270563) (lf 32438613270563)) (node (lf 7449862223) (lf 8855473108646722584676) (lf 7449862223) (lf 7449862223)) (node (lf 1941677) (lf 972878685722574886) (lf 1941677) (lf 1941677))) (node (node (lf 79174032212100) (lf 131950455947316) (lf 79174032212100) (lf 79174032212100)) (node (lf 132503030849709) (lf 9150548925446248644652) (lf 132503030849709) (lf 132503030849709)) (node (lf 52232775721031) (lf 134702523793446) (lf 52232775721031) (lf 52232775721031)) (lf 2023543)) (node (node (lf 10403111059) (lf 1008923973335646294) (lf 10403111059) (lf 10403111059)) (node (lf 11732696719070832476190) (lf 1144046255204073524) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 122610245066907) (lf 828752500516749320) (lf 122610245066907) (lf 122610245066907)) (lf 3260687)) (node (node (lf 10671579287) (lf 1008908577555300376) (lf 10671579287) (lf 10671579287)) (node (lf 15503777987) (lf 9372026958916594040896) (lf 15503777987) (lf 15503777987)) (node (lf 15504007363) (lf 999900282278887444) (lf 15504007363) (lf 15504007363)) (lf 3211601))) (node (node (node (lf 1204359) (lf 9328558120) (lf 1204359) (lf 1204359)) (node (lf 24741897609229) (lf 1080980466318344232) (lf 24741897609229) (lf 24741897609229)) (node (lf 12396716473473078771728) (lf 134702523547656) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 17114734831) (lf 7969885246033140170794) (lf 17114734831) (lf 17114734831))) (node (node (lf 13758472325) (lf 981886979388424203) (lf 13758472325) (lf 13758472325)) (node (lf 12550824099) (lf 1080966172666970164) (lf 12550824099) (lf 12550824099)) (node (lf 122609976631447) (lf 1103500667773452336) (lf 122609976631447) (lf 122609976631447)) (lf 2023639)) (node (node (lf 10256524826167014998022) (lf 1080987064931844192) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 9371810785588751483038) (lf 8855419042361449857082) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 1810645) (lf 999900281473581064) (lf 1810645) (lf 1810645)) (lf 3244315)) (node (node (lf 2885984291) (lf 1026937269984591896) (lf 2885984291) (lf 2885984291)) (node (lf 114362498449544) (lf 9372062994310682837068) (lf 114362498449544) (lf 114362498449544)) (node (lf 7449927719) (lf 7305703369191469744150) (lf 7449927719) (lf 7449927719)) (lf 3473755))) (node (node (node (lf 4630618117) (lf 139647305891880) (lf 4630618117) (lf 4630618117)) (node (lf 1062946280693858444) (lf 1117018059967332392) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 5839167571) (lf 1103500665357533196) (lf 5839167571) (lf 5839167571)) (node (lf 1974385) (lf 972886383511928902) (lf 1974385) (lf 1974385))) (node (node (lf 1695883) (lf 963875882433953856) (lf 1695883) (lf 1695883)) (node (lf 16577454231) (lf 1117004865827602484) (lf 16577454231) (lf 16577454231)) (node (lf 66526963769431) (lf 1103500669115629636) (lf 66526963769431) (lf 66526963769431)) (lf 140204310388959)) (node (node (lf 10404368998033136959498) (lf 1117024658312331376) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 14161600707) (lf 7896161332227578953792) (lf 14161600707) (lf 14161600707)) (node (lf 140202833862815) (lf 7305577262904345001996) (lf 140202833862815) (lf 140202833862815)) (lf 3211569)) (node (node (lf 55528357437477) (lf 1080987063388209176) (lf 55528357437477) (lf 55528357437477)) (node (lf 42336231399437) (lf 9372062998708729348180) (lf 42336231399437) (lf 42336231399437)) (node (lf 9076870067985174806694) (lf 8781587010278994346006) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3391845))) (node (node (node (lf 73735) (lf 1144008871808172043) (lf 73735) (lf 73735)) (node (lf 11745452199) (lf 1144008871808237612) (lf 11745452199) (lf 11745452199)) (node (lf 1531272257522515988) (lf 1103478676064174106) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 679987) (lf 8781560015069509140550) (lf 679987) (lf 679987))) (node (node (lf 1187981) (lf 1116998270033264704) (lf 1187981) (lf 1187981)) (node (lf 104466155389082) (lf 1035947767908483124) (lf 104466155389082) (lf 104466155389082)) (node (lf 15101272277) (lf 5460866824533992112136) (lf 15101272277) (lf 15101272277)) (lf 3383707)) (node (node (lf 1220749) (lf 94561490010136) (lf 1220749) (lf 1220749)) (node (lf 15369609413) (lf 8855419045659984740416) (lf 15369609413) (lf 15369609413)) (node (lf 193520556818520) (lf 972878683977744396) (lf 193520556818520) (lf 193520556818520)) (lf 3227973)) (node (node (lf 10847144904496058220550) (lf 1116987273641295912) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 8707854109071898132676) (lf 9372026971011221946454) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16040960203) (lf 7010555471708161441828) (lf 16040960203) (lf 16040960203)) (lf 3408249)))) (node (node (node (node (lf 286731) (lf 105562176487448) (lf 286731) (lf 286731)) (node (lf 102816082665643) (lf 954868679756480552) (lf 102816082665643) (lf 102816082665643)) (node (lf 16040730831) (lf 9372026978707803340900) (lf 16040730831) (lf 16040730831)) (node (lf 15906676941) (lf 7674737338654227218470) (lf 15906676941) (lf 15906676941))) (node (node (lf 352267) (lf 136347495333899) (lf 352267) (lf 352267)) (node (lf 132503030833297) (lf 8855464070661142249516) (lf 132503030833297) (lf 132503030833297)) (node (lf 52232641372183) (lf 1103478677137915946) (lf 52232641372183) (lf 52232641372183)) (lf 8523800679)) (node (node (lf 14161240211) (lf 1117010364392734806) (lf 14161240211) (lf 14161240211)) (node (lf 140200686117051) (lf 7896071256936496496698) (lf 140200686117051) (lf 140200686117051)) (node (lf 999920078253867162) (lf 6494001586253917896712) (lf 999920078253867162) (lf 999920078253867162)) (lf 3195157)) (node (node (lf 14966579351) (lf 1008911876090232856) (lf 14966579351) (lf 14966579351)) (node (lf 8486466157489704943750) (lf 8265096220299510841420) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1876069) (lf 6493992586751244533782) (lf 1876069) (lf 1876069)) (lf 3375445))) (node (node (node (lf 1597579) (lf 105562444922920) (lf 1597579) (lf 1597579)) (node (lf 97318390292621) (lf 1035945568885194792) (lf 97318390292621) (lf 97318390292621)) (node (lf 132506252353743) (lf 1103492968507588616) (lf 132506252353743) (lf 132506252353743)) (node (lf 132507192058063) (lf 891813893100847152) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 647185) (lf 1035930177937129530) (lf 647185) (lf 647185)) (node (lf 12819308723) (lf 954868679756480564) (lf 12819308723) (lf 12819308723)) (node (lf 135804653068439) (lf 134703329247300) (lf 135804653068439) (lf 135804653068439)) (lf 136905708437688)) (node (node (lf 10256777031044682629126) (lf 1144037459715145824) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12953575601) (lf 8486529196882861523002) (lf 12953575601) (lf 12953575601)) (node (lf 69825498701915) (lf 8191246156226359771144) (lf 69825498701915) (lf 69825498701915)) (lf 3227941)) (node (node (lf 11208532131) (lf 1144030862041055256) (lf 11208532131) (lf 11208532131)) (node (lf 1663051) (lf 9150548947436481200212) (lf 1663051) (lf 1663051)) (node (lf 131407143526599) (lf 972878684648833046) (lf 131407143526599) (lf 131407143526599)) (lf 3244383))) (node (node (node (lf 9463472261) (lf 837764097751072812) (lf 9463472261) (lf 9463472261)) (node (lf 4228259887) (lf 1144040757645852712) (lf 4228259887) (lf 4228259887)) (node (lf 14698586323) (lf 1103478675661520916) (lf 14698586323) (lf 14698586323)) (node (lf 7583965233) (lf 972891881070067792) (lf 7583965233) (lf 7583965233))) (node (node (lf 1433759) (lf 981890281211904064) (lf 1433759) (lf 1433759)) (node (lf 1107986675349635222) (lf 1026937269984591924) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 53332287332377) (lf 1103496271203270726) (lf 53332287332377) (lf 53332287332377)) (lf 140204243140798)) (node (node (lf 14698143899) (lf 102258474024984) (lf 14698143899) (lf 14698143899)) (node (lf 8338874188302428700867) (lf 8486457142587358347328) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 140202699612319) (lf 8191020978444014092300) (lf 140202699612319) (lf 140202699612319)) (lf 3473717)) (node (node (lf 125905692565667) (lf 1080989262411497496) (lf 125905692565667) (lf 125905692565667)) (node (lf 114912724082885) (lf 8412724221582542372950) (lf 114912724082885) (lf 114912724082885)) (node (lf 8121098343) (lf 828753601236353050) (lf 8121098343) (lf 8121098343)) (lf 3342697))) (node (node (node (lf 1122439) (lf 105562176487476) (lf 1122439) (lf 1122439)) (node (lf 16040452263) (lf 9150422824656682041388) (lf 16040452263) (lf 16040452263)) (node (lf 119311307530389) (lf 1103475378200330276) (lf 119311307530389) (lf 119311307530389)) (node (lf 2007251) (lf 8781623065464292442182) (lf 2007251) (lf 2007251))) (node (node (lf 11879456905) (lf 1117004867103031372) (lf 11879456905) (lf 11879456905)) (node (lf 483381) (lf 1026943867054456884) (lf 483381) (lf 483381)) (node (lf 1117015867454570708) (lf 6124985639985762959368) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3260681)) (node (node (lf 120956615032972) (lf 1116987273641295896) (lf 120956615032972) (lf 120956615032972)) (node (lf 15369543813) (lf 8486511185782886891584) (lf 15369543813) (lf 15369543813)) (node (lf 15101321433) (lf 7969903243938975268876) (lf 15101321433) (lf 15101321433)) (lf 3227975)) (node (node (lf 15503581351) (lf 117653515960360) (lf 15503581351) (lf 15503581351)) (node (lf 8707854107422429315212) (lf 9150593986731289870426) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040878283) (lf 972878685588357156) (lf 16040878283) (lf 16040878283)) (lf 3539321)))) (node (node (node (node (lf 548899) (lf 126450682494987) (lf 548899) (lf 548899)) (node (lf 12550774955) (lf 1035933474257109032) (lf 12550774955) (lf 12550774955)) (node (lf 14966972615) (lf 9372063008604333998182) (lf 14966972615) (lf 14966972615)) (node (lf 69826572574823) (lf 8191327237512327004198) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1400971) (lf 864793392096739386) (lf 1400971) (lf 1400971)) (node (lf 1080961229026328720) (lf 864793387331960884) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 119311441748119) (lf 1103496269324222506) (lf 119311441748119) (lf 119311441748119)) (lf 16712130791)) (node (node (lf 10182836929063844724740) (lf 1035947767908483083) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 140200686117039) (lf 9150449853951027707962) (lf 140200686117039) (lf 140200686117039)) (node (lf 15101305051) (lf 7453232278088559411208) (lf 15101305051) (lf 15101305051)) (lf 3211543)) (node (node (lf 15101075615) (lf 963882476215304216) (lf 15101075615) (lf 15101075615)) (node (lf 14564335815) (lf 9150548943038434689100) (lf 14564335815) (lf 14564335815)) (node (lf 130307497435301) (lf 6494001593950499291158) (lf 130307497435301) (lf 130307497435301)) (lf 3359063))) (node (node (node (lf 7158066364012550996100) (lf 125353654517800) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 130303739125901) (lf 1026940568519524392) (lf 130303739125901) (lf 130303739125901)) (node (lf 132506252353741) (lf 1103463281961631756) (lf 132506252353741) (lf 132506252353741)) (node (lf 17114718439) (lf 8191246178216592326704) (lf 17114718439) (lf 17114718439))) (node (node (lf 81605370723245044590002182) (lf 1080966174479351866) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12819308695) (lf 1026926274868150324) (lf 12819308695) (lf 12819308695)) (node (lf 9076798002144061571222) (lf 134705074077790) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 2007277)) (node (node (lf 963857191810515078) (lf 1144039659006836836) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 4765294659) (lf 9371981919621785370682) (lf 4765294659) (lf 4765294659)) (node (lf 69825364451415) (lf 5682263784414951669772) (lf 69825364451415) (lf 69825364451415)) (lf 3260711)) (node (node (lf 11476983971) (lf 1035945568885194776) (lf 11476983971) (lf 11476983971)) (node (lf 13893214411) (lf 9150593983432754987092) (lf 13893214411) (lf 13893214411)) (node (lf 135805726941351) (lf 7453376400973216923670) (lf 135805726941351) (lf 135805726941351)) (lf 3342687))) (node (node (node (lf 10000375941) (lf 918828887084204043) (lf 10000375941) (lf 10000375941)) (node (lf 7449468971) (lf 954857684640104492) (lf 7449468971) (lf 7449468971)) (node (lf 14430134467) (lf 1103500665894404116) (lf 14430134467) (lf 14430134467)) (node (lf 132507124990160) (lf 7453376422963449479230) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 1187857) (lf 1035933476472012864) (lf 1187857) (lf 1187857)) (node (lf 16644571321) (lf 1144030862041055284) (lf 16644571321) (lf 16644571321)) (node (lf 12691900403601495457816) (lf 1103496271471706186) (lf 12691900403601495457816) (lf 12691900403601495457816)) (lf 3187075)) (node (node (lf 120409073901723) (lf 117653515862040) (lf 120409073901723) (lf 120409073901723)) (node (lf 11953940561512599404548) (lf 8265105220901695832128) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 8265145767599913156766) (lf 7969669056758351577100) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3277119)) (node (node (lf 1026915284114751620) (lf 1117024657037197336) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 121509793849541) (lf 8486529212276024311894) (lf 121509793849541) (lf 121509793849541)) (node (lf 7584129065) (lf 7969876230037792391194) (lf 7584129065) (lf 7584129065)) (lf 3285391))) (node (node (node (lf 1122313) (lf 117656804573236) (lf 1122313) (lf 1122313)) (node (lf 35737416605737) (lf 8265006130714777223212) (lf 35737416605737) (lf 35737416605737)) (node (lf 119311307415701) (lf 1103489671851704356) (lf 119311307415701) (lf 119311307415701)) (node (lf 2023603) (lf 8191327257303536304202) (lf 2023603) (lf 2023603))) (node (node (lf 1204243) (lf 1026937272333533268) (lf 1204243) (lf 1204243)) (node (lf 434221) (lf 1035953265466703924) (lf 434221) (lf 434221)) (node (lf 1558297154224275482) (lf 828744803935240200) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3195149)) (node (node (lf 6375596059) (lf 116553870114840) (lf 6375596059) (lf 6375596059)) (node (lf 1630279) (lf 8486529200181396406336) (lf 1630279) (lf 1630279)) (node (lf 15101272273) (lf 7969669061156398088212) (lf 15101272273) (lf 15101272273)) (lf 3162443)) (node (node (lf 2751782949) (lf 126450682724392) (lf 2751782949) (lf 2751782949)) (node (lf 5436465223) (lf 9371972930014716657754) (lf 5436465223) (lf 5436465223)) (node (lf 130857723248842) (lf 828755801064947750) (lf 130857723248842) (lf 130857723248842)) (lf 3359103)))) (node (node (node (node (lf 1204357) (lf 94567060045864) (lf 1204357) (lf 1204357)) (node (lf 6862972516324592599178) (lf 963886874261880872) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 53331750412365) (lf 1103464381204840456) (lf 53331750412365) (lf 53331750412365)) (node (lf 13503584177088541343790) (lf 936849888971980842) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 9887797105876965343236) (lf 954865384644313146) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1466419) (lf 981886979388424244) (lf 1466419) (lf 1466419)) (node (lf 135804250415303) (lf 1103489672657010736) (lf 135804250415303) (lf 135804250415303)) (lf 17114783959)) (node (node (lf 116558232961156) (lf 1117012563684425818) (lf 116558232961156) (lf 116558232961156)) (node (lf 17114325179) (lf 8855392020763685584954) (lf 17114325179) (lf 17114325179)) (node (lf 15101305045) (lf 828759097586614280) (lf 15101305045) (lf 15101305045)) (lf 3326231)) (node (node (lf 15101075601) (lf 1080976068271767576) (lf 15101075601) (lf 15101075601)) (node (lf 14027366537) (lf 9150611993433217990732) (lf 14027366537) (lf 14027366537)) (node (lf 9003074083391570215076) (lf 8191102048734865047574) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3342681))) (node (node (node (lf 2483101701) (lf 131948911853579) (lf 2483101701) (lf 2483101701)) (node (lf 792728653582860428) (lf 1080987063388209192) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 16174948497) (lf 134702523580428) (lf 16174948497) (lf 16174948497)) (node (lf 17114718383) (lf 972881985465417790) (lf 17114718383) (lf 17114718383))) (node (node (lf 1433745) (lf 1144016568994218042) (lf 1433745) (lf 1433745)) (node (lf 12819259559) (lf 1144019866924613684) (lf 12819259559) (lf 12819259559)) (node (lf 1777753) (lf 1103496270666399806) (lf 1777753) (lf 1777753)) (lf 2089087)) (node (node (lf 48929945329673) (lf 1117019160754192486) (lf 48929945329673) (lf 48929945329673)) (node (lf 13624713411) (lf 8265060184905422045248) (lf 13624713411) (lf 13624713411)) (node (lf 123710025195735) (lf 6493920523659648335884) (lf 123710025195735) (lf 123710025195735)) (lf 3195179)) (node (node (lf 15235113123) (lf 1008926169741606936) (lf 15235113123) (lf 15235113123)) (node (lf 8043708269824413548682) (lf 9150611997831264501844) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1108016365720846502) (lf 7674755344256643710998) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3473761))) (node (node (node (lf 13221666949) (lf 1026915279751708683) (lf 13221666949) (lf 13221666949)) (node (lf 11879702699) (lf 1026915279751774252) (lf 11879702699) (lf 11879702699)) (node (lf 8043744303020015894674) (lf 134702523662358) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 132506990543024) (lf 7674755369545411149892) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 3288473609) (lf 1080969471201902603) (lf 3288473609) (lf 3288473609)) (node (lf 105015911211163) (lf 1080981565829988404) (lf 105015911211163) (lf 105015911211163)) (node (lf 14564384981) (lf 1103500669920936016) (lf 14564384981) (lf 14564384981)) (lf 3318163)) (node (node (lf 1269901) (lf 126450682626072) (lf 1269901) (lf 1269901)) (node (lf 15369543875) (lf 9150548936441364922432) (lf 15369543875) (lf 15369543875)) (node (lf 9371950412022486253726) (lf 828753600296828940) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3522881)) (node (node (lf 56627600613411) (lf 837764092583575592) (lf 56627600613411) (lf 56627600613411)) (node (lf 130306155323589) (lf 8855473100950141190230) (lf 130306155323589) (lf 130306155323589)) (node (lf 1621357445350457384) (lf 6494001601647080685604) (lf 1621357445350457384) (lf 1621357445350457384)) (lf 3359091))) (node (node (node (lf 9739988966106397196292) (lf 125351036878859) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 91880723694654925561987088) (lf 9150449846254446313516) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 9002984002601856041108) (lf 1103500666968145956) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 1108019663920054450)) (node (node (lf 10134659219) (lf 1117009263874179083) (lf 10134659219) (lf 10134659219)) (node (lf 69823216705567) (lf 1080990361923141684) (lf 69823216705567) (lf 69823216705567)) (node (lf 122610379350219) (lf 7305604282303086018568) (lf 122610379350219) (lf 122610379350219)) (lf 3326221)) (node (node (lf 1302683) (lf 131948911951896) (lf 1302683) (lf 1302683)) (node (lf 12027736546106338197510) (lf 8855473088855513284672) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1876195) (lf 6494001592850987663380) (lf 1876195) (lf 1876195)) (lf 3375437)) (node (node (lf 26940786647049) (lf 864793387331960872) (lf 26940786647049) (lf 26940786647049)) (node (lf 6375989323) (lf 9150612004428334268512) (lf 6375989323) (lf 6375989323)) (node (lf 130857051963562) (lf 882806693175001126) (lf 130857051963562) (lf 130857051963562)) (lf 3506559))))))
set_option maxRecDepth 524288 in
private def p29839 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1676341859c8b3f1a0c2cf44838d0a120a23fc68508fd11ee342847a89031a1424046af8d021aba358c6810d613f0634b8eba9f7f09c479a473d8e7a082a772c071009e3b927dec08d01f605127ddc58b006d3ee61f185748d5b139434c86ac9e9305d40358f489b1315c46c4438f80ea0e3a7dbc55b0aba3ed622a85129ecb181c1214eed8c4e1b423acc7b50eb11cd612c806b02ea3d9439a8eec8eab09640ba82db1dda0c1c39ac7350fc61d523bec75b0ef93ece37a87238fe21c8a7d8c08b01b608a4022809c9f5f00cc1ba4fad812a062c7cf4fab830203527d4c03506e93e9e0d781d88e7f0e2c25c47078e7e083205bc707016d3be6027806f1df13e960298e989f47014c5ce4fa181ea102c06a4f9f81ea3e7620680d4810f00a401080869f3701c409b801f1dc93c2603380b700ce3c227ccc64d08493e5e3608a4e9f2b0ca40d04f93811e3c9a7c8c76b0dd13e3e03380910dbe3dda754c0671d513e3619d83b49e0f3c1c05b4f8b84a63bb27c4c76d0ef31fcc3bc4f87812e097c06a470180ce02dc38087f10dd202040038f669e1b0a3c06a476f8d8214f2382c0b71e1a04a203fc0b70e021c143f887e30dd21dbc03f800906f93e160748f8380e6098406a4f7f82ea02347bf4f818ac2108a7bfc0fd1e4d10d621a80d49efb163c0eb4f7b807602827bcc6ed0e813db606f83fd1ed93aa60fc82831d523bb27bbc3f500ce0cec1bf4f75816e1c043f8878508493dce033800900fd1c2e38580b69ee31b041834f6f8dda1e227b6c2050db7019c36d4f6b8e0202da7b4c0b70e021fc437480809ecf07740f247e18fea1f84334408580ce02127b2c2db06013d8e37687489dd33ba40424f1980ce01fa77bc067008201fa182c171017a033c3608621060a191c194829a8e73019c78c87b50e72078c00980071ded3c6603386f10e3a3c62783cf0703d13d8636083048eaf1f5c3ab4f5f8e321c9a77ec019016e3bf436c47438f6a1d0a7aec071031e127409b4f5982ea02347ac47678fc61d9a7adc1b104851dd63ad87749eb30c040a287590f6a1caa7abc05904663d560d881d28e071c0c05b4eff85b602dc77f81449ea70cc416b4f5184ca195a7a7c2ef16613d3603380d9013a01fc7a5c6ed0df13d2607e812684130b6c1044f4785ae0b327a2c44b0a5a13da7a1c52d18013d0622484649e7f023c1044f3d80de01447724f3b8f1a1d6c37f46fd8e861ed437e46e5889213443724eb19d62159a3d1c7f50f453ce638c87409d4f159c75886aa8fd31fac3f447098e1202da3c8c7f50f211cf639e8ea704fd3cde34885310d891fde3fc87f71dad1c3e38787f30dd53cd620780d49e67106c2ad473f816e3bf439f4f318fe21cf2797c56d09713cb60c880d49e5706a42d681ea9e531f8c39a46ed8fc61bb2793c069016e3c340974f1d81e615dc0d047478e7e1d1c14046f78fe61bda785c7f30e7d3c1e78587348e6301ac78e46e3809e01440b746df8eea02dc371870a8daf1cc439c86d70dbe1ba43b98f069e4b1c1405b46db816e1c0438286d70db61ba43b78f079e0e0202791c0b706fe1c14790c7e30edd3c7e39c87b50ee53c760d481e49e370cec24783849e3301f400281269e2f027413f8f158dee1d1e3f987469e2701440434f1181323c3e20480d48e331f8c38c4f0d8e323c2e3f187049e131c1c75181268e971b7c3a54f0780120dfa38ac7f10e293c1603e8ee9816e3ba437447298fae1ca2779cef30e613c0e0b981269e031fc439847258fe61c923b5c7f10ed53bfe3928efd8fe61c0a77dc32f064d3be607280868e371c6c3eb87369def049c03e8ef58e2a3bce3f886e89de31fcc3874eef8dbe1ce20eec739016e1b7c38441d583aa00840ee4eed8352078a775c27f016e1d14774c7f10e013b9e011803503a53b96076808682b702540ad4ee38d123b8625f86aa9dbf18b43664edd8d0a0d94292847a9db706e40dd867e9db31a0427586ac8dcb119c3ca86ab0dca1fb2373c6e70fed3b5e34486c48e9b1fd43a646e78dce1f943554ed581a61572769c69b0d020b543584ed18d121aaa767cea1006d3b362b384470f7a3b2e3c984669d931594763c7910fea1eea762c44908cd3b0e21c865a8f271fac3c94ec18d2a1b32390c6e50e413afe3c787a18ff21e8275ec0f105253aee34086ac9d7312443c787978ff21e5a75bc2910512035275ac269043d0f9e302851b07720f9a759c5651d631fa43f587bc9d5f111c2324ead861e0b925d0c4ad094a04425cec06f01de021a25dc34509752e6e5cd8b9d0b9217545d14b9d974a172c5d04b9b973e2e742e78b9a9d570a04754c7311d4f1fc43a240018012001400083f709160df40948ea58ee23a8e3eb871a9d4306cc0da867e9d3f1a5434c85549d3b106c06a4d89881a3a6a6bccd8b1af2122c6c44e9b830a155a359c6970d653a660768e9780de021a3d5c7f10f551ad627686b49d2b1a0435a4e938d021a543584e9186620a6a745c2650c8912ee04c8411077d12d625d8675096915d62ba86bc8ab3026419f8e8a8aab156406885549d1f06142b88e8d881a156a745c3cf08120efa744c5290d793a1e0db821e8f8f1fd43e34e858a421af2741c18905993a06215843d01a939fe3fc87f69cfb1a3426586aa97a739f45da84c317a539f626384cd1759114e2288453006d) (q (ReplayFast.packedGroup 6 0x245c84087bb0f2211ac1a883e69d970234048907f08923b2c3d243e7a1720f9c47650b986a210841a98939126242de3049024a10313348408566a16b423c7688940a1671b843c35081a11e2504298890d0a5e245c22a852b0a3a143c0aa908111611fa63dd87bd0f221fa423386610d5542c608e8480a15f160c2c08036a15b10742b250ab87e210742b45095889e1432847d095124a148c8474f0d850e3c32854c4fb122d429e31a86332145429631a80d4a147066c0ca80d4a1430ee428645e78bce1af284fc08d0122145c28f891720fe23ea84ec2170bf1426e146865ea13315fc2cd5095a12a423e846908f0d7a19c444282ef05ee22c44309097842e0b8a847c88505de0bcc8475095a11a0234048808b0a4e1474294909511f6245c476893920fe189c3d387830796107432b5095811a0244293851d0a5223ec48b88ed20fe42443c187a6a1270a3432d50918122022c844508f91620c3c46c508d8c0e2184845c2f71109422621083caa10f3d14842c7a521071fa4355508185de221283fc44909f541f634f86d2a0f701ac3b98f211dde3c9400781e4a0f3024c07380d4a0ef007c0e950758a36144a183c2db060d41ce37b876ca0e30814837c33b20db0dfc835cf91010141a620b817f094a141c0cd85569f3b06140798f9c8fb701a424787db1d4a04ba833c68303b1419602080df040a0202831c5850bed4186020837f20bf3e4478c45498a92115428643ef8c260fba82ec6490b4a187282dc69f0d9941660bc8126a0af037402383c90141400630190008e8f088c0d38746a0ab060419781a08ae715cc35e5053891204ba827c03f01013eee2c68fba9ceb09948274e619cea0fe42018e609ceb39d41fb8e64a0a300cc0818105071e16be2d785b50cfd413e329829aa09b149434286bca097024c0b750498a4e1af2823c2b3057a41161a483470cfd410e3ba837ca083023c12a8efe8e0f023c12a82db0e0d40fe77981e49e933d2438d81e29f9f08ec7e7503d84c603c41978292a0773ca40f150399de6078a78fcf1f03cd40de17b8116a06b105c1c750338ae20682818c03b079240be78c902d9e96027a815c78d084d40a630285fca04f18f436550258afe1662811c6012043189c2fd4fab80e23eaa80fc6550d79407612b8f24a0370b6c12a87231e624064009820ca0330b6c0ba8144a02f0c9c15082e8a02b0a6c3068244861b0c3406a4f9f84c606447cf4e9d83223a72809c645202316142fe500f89be113476e500d866e0df2805c62901a940262428136a00f1d6c39d4fbf831a01c47df5005802e0dfa7fdc41b1ff5400e12685a70c96187274ec2711d3940062bf85fc9e3f3c7c1c14fff8b0a170a7fec6010bf939e673c84071ced3fee3648fe69ff31c8c0a34ff58e221bdc7fa4ff78792027a7fac11705ee02727f9c71b03d51b760948ea30db93fc63e1870b0dd21dd40408fef80120df27f6c6810d793aae12685a70c963aac0f24feb83ca1ccc39d86e10eea1f341ac8381098617827f4c48f025d3f9e13886449fcb118c08c4fe382523d7c0a34fe18f6a187a7efc33d071d3f7624285a3071d08f611e86bc9fb73a840ed4fd981023bcc7c54fd78dda02027b6c0df1ed93f560298e969fa70cdc1bf4fd188160e3a7e7c3e301553f3634f86ca9f97181c1204fc98876197a7e3c2711f8b106406a474784961d1c10541b583a606d42fe4fc38062076a7d0c7151e053e3e07583e101551cf60478223034e1cf27c6c16b0d790d0e1a183410cfd3dfe02c823d07ca02aa7bdc1770f853db632683fb08493dae34f85430d953d9e0288e969e9b1f042b24f1381b601141148f129e570b4409b47539e161d4a168c6a705950b26164867705a13c6e0f48f179e3e0dfa182c40706091cf6125873c9e27022c78b4f0780d63d9a754c06b1e0d1fe60718f988feb02447b647f387fa3e3a3f8c24d1d511b5e03686d68eab01ac3aa4209811e08223f5c0e108451f8e0488f8c8edf101c3b747df84b23dfa3eec06d1e551f6e1ff8f1a8fb3022c7a647d780ea3e823e8c08b1ef51ad634086b48103019c040407d80ce01f2041c06701050516046814483c701ac0f140a181160282105c08f0415051e0468146829302340a4438180da0e021bfc06d06fd0276045809c876702441d9437d80da0df21c2c06d07090e0e036838283cf01ac0f341eb80d607aa0f2c06b03c907a603581e8825f01a4097412980d204a2095c069025504b6034812c824f01a409343b181220ec204fc08b013d0836047820c876b02441da46ad8d021ab23e7c0711e251e663f587988f031fd43c0472f8fc61cba388c7e30e211f0e3f88f6a8dab1fc436a47778fe21f423b0c7f10eed1d7e3b0875e8f831f0c3e047a98f861ea23cac7c30f291e0e3ee87828f931f743e446698ff219a23adc75b0fb51f363ad87ce8f6f1d6c3db479f8eb61e7a3c6c75b0f191da63ad87688f6b1ed43ec47b18f6a1f323cec7d70f611d963eb879c8db31fcc36c46e18fe61d92334c7df0cd1006637080188dbb1b7400c46d98db2006236ac6d500310c0616d817504aa0c027c5c06b1f153c0e07e80691e053ad604b8eb48d671a0435943bf81320efa055c0930155166e341859a83e301cc0f8421f812e087a743c0971d0d11f6342847c826f01c409b45998d0616622d0c6830b41) (ReplayFast.packedGroup 6 0x4596034817b0e11458e1a6867ea2c3142425d515f84a607aa8aec05f06ea11dc1d5515b82f204ba897d12f0c3945661798aa6a2af17bc33f51558c6e1b328a9c13705a545460388137005603528a7c07303e200b406a514d8c5a452e34e86caa293113485e4fd187523f441d651478d420c5436751458306435a8a1c57d0b3145062bf82110bf144fe35384b289eb14bc27a503f8c2602a4121501186be0dbc01b4faf803e3eba436c099012e4042429d03f01011486290886d10a53b7e34e8edea27b026404a851d0a21213634b86ae8a430bc442644378a4210da810c601204144ee049802b003a025408f816ea273182435e51378a520fb221bc60b086d2136177884ca26b024c04b8243047e184488f513389ce11ea898c093012e0a34891486d85ee21b239fc6a30e7d44be3da8708886f0264049843707d944b62678ec4a253026404a8519225144ae22384c508cd44a62278512a24f175c4225125a0ce0912891c60d048541be1fe906ea243091488fc01d005a0762810c099012e408288ec52f09ed446e01d8f191e961f4288cc6990d61445e313865aa22b099c0db81f0a2270984886511180b602aa0dec1bd037e19fa887c52d217144360d781f0a2170ff419d83851f120ed2884c56f0ab9441e078833105254416200833b0b5a0e12881c5ad0705440607e8704a1ff09640be8f24868f12a41a3838ea1fb158c29d50fb81d208bc05550f981e243de0c180d4a1eb03c4879c18501a943c612f90f09efb08847be50f1845a43be0d8821e8fef1fdc3f250ed889213da1f3c45507cd417e82f837ca1d7353409e8d34a1d303cc0738d4aa1cf0fdc8358382a1cb00ec1e2809ea1c713cc1d84f3f844a3cfa6fcc2511bf1432e07d81392195438602e811e9e7f027437e8f3ea1bf05cc07e8144a1bb098c14950db9ede109286ccf4b01393f960258fe4a1af025c13480d4a1ab18142fc470f88c61c3c78c50d381f203f469b470f8e1e0462868c3e30156183422150cf821a056a866c6d90dd51c160348704a19705cc0a28f5f025143260308036a18f1a9433f50c58496069c111820aa18710142d2837e9e2b3c5414050bf8c9a0a0a855c2df1d6908ee11d829d81d202aa14ac29d017e0a52847c1690d79423618482a105c524f649e8941928227ec2eb8afa9283176c2ea89f4927b2c144fc85d915f124e649285310f1e24c673f86c2924b111c2608466922f185c70d4885888e2212486c4c111f714c479b88ed8ace1f043ff488589823cdc23387930ff9218628f847a8f4f1a6c357478188aa143a080d08d020113a62918fec8203040449285231109040627490ab122e423c4a0808d012242a43d287a70f261e0c43088fb089224e43c08931020224f43568ebb121a19cc260859906a211923c0d0ab122e0244046908f128242a43d387831272218447d808b110a14a43c088ec927318043028939212223b2442c1011fda24f2430c101127a1a042938860902f19e42cc44e9a156245c25f8101127a42fc49284e9102e23ec7658115110942fe8478941097e0234048852f215242e63d190b58f76159a855c101127a14743408860a13f113c23d508b8c021af2842c0eb08854206304865e90c3422c430907f8c0e1af2771c0eb015539de297856690771464227847c8203040441d89308f030d4c1e6447f888e1e4423243cb8c060f2a080c60308fe1f9c3d18101124a427c1e5c6830d79040623f87e70f461e040808ee311f639dc83f88ed0122022c85c83caa0ff39dc1a8809108fe1f9c3d1808d02023b8c47d907f122e180c26687ed0f82146c8458861015242aa73bc09108fe1f9c3d1808d02023b8c47d907f122e180c26687e51cfe1e44847894108ca111484088ed0a361a242bf83b90a1a39dc2fb508188fe1f9c3c0809101160f32771d08f1282023404890812152245c28c836b09013b8635384bc91b31a9c166447fa11e25043448ee111b22494080908f12821a2435584cd098e23ec486836b089a11fa46cc101210a3b8c46c90a186d6120a771d08f1dc62502842c51f11b323ec46c90b49cef185429586c29baf113423e48d989a2205a41dc5d9107504060808925110a0bcc0ce88d89ac7085c17448b18afe17da400c6710d79040640088fb099a044c3f481130202200447d84cd11623b2c48b8091011615942958d630fce1e041e588ed0a3642826b4c51d07cd358e8478941100223ec2668ed091633b2c48b908f1282111422a8467121a1e4429888b09003040484789411002113c2269081122e24343d1852f098e22c63dd85649003040484789410d12149c442881709a61aac3f687c105de1594458852b0a5e245c1f3c1550a1d040608084d3102d04061f388fb0d0a423c4a088010112022c0478e771bae245c842852b0a6224346b48519089e143c286805f08ee0cfc080803702c6358c0de81bf217b1a9c33f4d69811a022c26f8d68a10b107484789410d1242f43554dd7a11e2504344808d012214bc84284f89ad335a40b18dd69cef0f9c47d841d06a242fc1d28e772183149c23d4e778ac2423c4a08091089e0d1c22689170aaa0e3c29784111ced42fe1f388fb083a423c4a0868909be205c48685311cfa42f63f28e7f0d86185432489392177180432b50a98a5e13e2840c08d0122111422790a887cf107408984cd1d96))) (q (q (ReplayFast.packedGroup 6 0x2c62934c2f305de2c42933ca9f05da2aca932c2f316a12d961798b6496cf0bcc5b35263822a275a372c1150dc92dae1798b6aa4c30bcc5b4525f85ae31ca92ec0330046047a3e5c7950f95496e34e85c6a4b30d3492bc33f0b3149560df81b10b35494e1b39142a4a30d448a1524f85f2050c172524d8d1e185c361524b889213d2924c4590cfd2f4629b8bd09eeb038c7ba524780460762922c4150cb5490e1458246a483490417782f31619490654d82ed155d48fe06781a095570bb455547f78fee1aaa91cc5311d92249291bc06107e1484e0bf80d4a41b097c14d5205872e17028f1c6950d9d473626389a286d30da41f8517d899a1304570516b81c245f279fc24f1e7d41c61fe9070a08305d4820470782ea1c1a892c6b722493dce0708f72a2d3022c8b550bf81c642fa87fc06b21fd24e63488938a1fb0fe487e50e781c2439a3edc17b0fb50c1e12a8306a0bb101482e4f4984b23d22828c41920a13aae0fd8eaa8ff30fec3fc47f381c21fca3f8c0df0fe145263039204a0ab03c482a5141808a478a899c17722d144263429148a0a705ec82950d181d64342881c40522053fde06e8ff6a1f3098c87c5099830a4422818c0dd2061082612a8208a12310041da4fcf87fa1f8a3b7c17d0edd1f7612b87dc8fb300ec3ec4e878a3e44ca6adc519246d22c61fa921290cf062c90648638a52473242fc607228121760c0813687cf14741f3485b8c12426242cc0eb1f9d1f4606c87d090af180c458482584ce3a1a1e6c825079a1804303886290a316b436b48058a1e19f417447bf88361e0e13580d489f310842b243cd90ce209430392390a561aec046809105de0bdc42883cd0efe1e0c3d087bf09f2216c0aa880510b2113c28985ed2119201642b819d10ba10842b284cf10090f3642f860710ae024404583cd1ab60d4c42c4d5b8122022c42b83cd06a2424442e86bb011a023c273848302ce05746ad85ed1ab1219e4128867247148f617982ef113148e6303885585e60bdc42a4867904a215c0ce885d21221dfc3d0923d0c0e48fc433830f0d9e0bdc91c523f8d76055428785110cfa17b4174486785ee023404888672152216a91ec60705de0bdc428523b8cee0b8a42fc6070c06217a42ec60705ee217291cc69d0d2a04042e78864a46f055490c486385ee218a42bc2f70c0e181442b523585420b2a919c115225548c61c8913e9113137c23d4825904a1804444487f88f619d475d4825904a180c2eb887ea45f0c548b6505f8062007c0ec407f80fe000c008905ea45b19ec2e1522b8afe180c2cd522981be1b5a913c67d059d48961989208a4470cdc1c046d7a0da1b5a910c41b03221b242ad515f8352457a90fc2ef05da25ca349c6930d1a1a4460b521d8d4a15f42de521b8d4e12b416752118076484290cc44f0a1d485e33f83430b13162401b521595f60bbc599521386720f0c1d8521181b2436403e520f809a16441ab520d882614242ad520b8526183414d520981e20684149829b240f148c8ef50c180460cfc8605205842e0902901c26103e148061e4804701ba0fdc19b9201201a1db479086e10f120d542678422a4030f2402380dd098a13241aa90b3084545fe26284c909962eda483cf2106f923d648388f5098e23ca483c4cd0986241a397c5ad22fd073637c872f039947fe337866b09791b9e37386c2a3fb15b48fdc4f10aad47e631285c08b3f074c2cf51f7a36a20628fac1f9108547ce3e0875ca3e319d48f7c67d05a547b60bd848f025147ae17a8280a3d31a9c16951e78a4e375a7d9c04b1f65479603a80730d46170a8f1c2290141478634686aa8e63094c39851df8c1a1af28eec6951d75476e0aa9182a32f1a848cb41ad85de22e20d5c1ad035619a28ecc7711e423a8c792800d0251475e2be859aa3ab19e433984b88b8b1de439945c18b8a19cc2e051d39c3a089471751918d4646428e8c6890d85473e1dc85f6a39b184c05483f0a3970cb40d051ad8d3a46b28e4c33b076144060b99100a0db005c003906ca38f18242cc51c586ae41ce37086ea9dfb41cc04f407980f23bf28e1c69b05aa1aba8e0c1d90c221af2830c33720c146fe17988749ec73d8c14051bd80ea01c422684b8a3771b841aa4cf980ea01c40378d3119f2122c69751b983d61c6c09751b7804e006c08f51b5a3521e9a70dd1b31c22169470d51b38b52169c73851b191d20bcc449493192621ee28d7c0751c913d363628f4d0ffd46b603a80730c5a17128d5c82d05e6208a8d4c2d52345469e403880b85de202a8d2c2ef113d468e06480bb0341468644f8869022a202a8cfc51d0d79467667881fd1afd466e1798806a3330bbc44b519780e601c418f82a105a5465634a86aea32707e40fa8de4a32301d4039918f8afa170a8c6c01b005207628c5c07300e20c541645189822a24927b9c6ef0ee23dcc1be51878be617d42de5185849a3c1a36bc6d703c9460e15082e49f6703740bb84f31fee3ecc8b75181834a45fe12d81e4a183430408f517d88463f5e7eb8788a2f716142ff517981a203040d051778c7245d62c285bca2e70f648b8c33f077d45be07d8146a2db1a84366516b84a2036c7924f3f85b608948b58145000a004c79f516b8e561ca43a186fb0412001c04e516989e605227b8c17d04ba3dc279fc24b1e7d459e0b980fd025d) (ReplayFast.packedGroup 6 0x14c45925193807a3c62497c92f1a0e464c6f04b0d955e0bbc5864b5396a60bec5904b1d959a0bbc58e5395859e4e4e085867ea72302fc05e8326a6bb1a9c9ae4def9c6237bc1118e20a4931a9c924538f8afe17f47aa859aa7130a8c9c4538d80e6032c9b04f8f80b63e3a9c5c2b30cfd347e25184970cfd29b61778a6c925f24bc68f536da6da17e29c4c2a5006d4e1e13781f08dcf1a243734bcd8a622f32497c1ff03e63442490c92f124214b44895385a6c60bcc8cc53838d4e1164152867ea443149c2298037023611f24ffc9ff05da0bcc4f449ff93fe27aa8f4d2210ab615540c791e8a4df49bc56a5137815244da4e0d13f0d4e26fe33e82ca936326c44df8537136526f64e0852d1379347e6fd91931a3d01fe036807e962f017c08f4abd957a0bcc1768aa8957b2c5c55e4b73826a3b825b4cb690a5e2dca935d26b157d4e065888537161d4dfe34d9376a6fb040c082867ea6f7181c7f65379a4ee176c4ff5377854a0b2a9bac1850ab94dce0c18326a4af495c6fd81fd1a3d0fbe29483eea6e30b5c165536f8a3a14329b6c57f0d06181c2fe84150b320cfc9a9919f077d4dae1778828a6d30bbc4575367906a174c4915365905a174c46b48a9915214c4451536390d20bb4437470783521c1a9b0c07101920c9c164535f88ba143a9aec2d725dd2f8e3458be2a6b70bbc59c49ff85de27fa9acc2f31431495e0fd82051a2120162bf8607042e17e49aa925702aa147440282e704e21b240c89016a4af15fc30382170bf217f420a92c724ae0efa9abc68320fd4d5610b908ca6a7181c744430d8d06467a185c30b06194d460a682e6a69f181c9a6c5230d794d2e051828b04854d261ba83a8a68f097c14b5345882e0eaa9a1c4cb13554d065e289d7098a2f9299fc5d913c90f4e1e986bc85570aac234533d875649e474b4be78d121a345f3533b8b96175457f53398452484299bc67508f544b616b82ce94fb44b453e53358d4a16fa999c5d914314cc6224844716a94cbe34d9290a65b1de43c3532b8d2e4a42994c0c10abd429e190814d05c92f3e85386ca9387270c2658bcea64f131c26989b4a64b131c5d54f5981f63d622c4c5870b114c8e0aa82e4a6433ccc2de495b89a2256a76bc5371dad25ae26984c712d5278617982f713c13b5e3f387e50f4639fc76b84f6a1071e4494947f78d121fda3fecf3721061ff298fd26115d5421e2639086a63b137c6eb52978c164a5a98dcf3b08454c66316914d0cb23e7c32b53178ec21bd251ec5cb0bb228f298ac2f715994c4e26884c313654b9e0cc80d4956b02dc3ce8538886b478c21a855694ef29dc55a4fc380ba3f0a93ec4c124f94b469688ae895270bdc549512d85e64b9a53eca7d157524c64988566936314bc29889b09d7f3afc8964a7d85ee29f221acec10836478a214c42908693f1603a8fc4a623055497252ada55a4a9a987c65f1f460e9a986d045071d4c2e02b811ea61301840e950878d1a421a983c0d108854a4e3dd87fb25254c1622b867e8f4b3bc43b647938f4a1e4c7a052938d2214c4949530380b605ba980c2b505c50f9e29583e6a5ff045489652fd8c6610b432b52ab8d464aaa97dc38b07554be62be859ca5ef0e2c93d52f58c12475a955c38b0b853ace75986aaa51305bc07380aaa18f1a0c2be90c6a23b112488e4a7f94fe4aaa5dcd28914ad26be5dc84d3135d295e52b82f5155d4bce2e992a8a5e3104c2ae52ef826e0b22976ca5905ea2ac2975c9eb25d30bd44ee52e794c60bd455d52e5a5ae4b8e0c182e4a5c3176c2e98afea5bf0b941738097054d2a1e4b784c9150d4b7604a809705cd4b6e05c80c303414b660608556854f0a9c1548036a097025482552d782de039c0d052d588361b3289cc683227122262268527111121fe275887ea5a7113444452d185ee2a228a9c3090542454a967c26f0b85494e3079252a59b3a840e94a7785ee0bcc53b44fb828613ea965c2a1063e0b92964c2a1063e0b8a766c4c11d994b1e341860f1d11485e34e9216979314bc5e452c584c21962955d2ab15794b0e0e581c913cd4b0629b852f17a9299e17a8a66a57f0bdc53d52bd8542442295dc537179d4ae633d82e2a56f18248a1524f80c201742404ed7a49e3b5a1a6c60906994ad634082a10d3619fa849c60d21254ace32b920b0cb94ac615082eaa55f1ed43b94a7585e629d2546c2f715194aa655c82f514c14a4e36192930ac929fe1798a7e956b4aa455a4a7f85ee29fa956c2f305ee29d2955c2f514c94aa617a8a5ca54f2acc17a8a5a95034a9c17982f715014a9e53382f5157d4a96335866d0b794a8e2478d4ea5431ec43b9529f8a621b0a7a8cf510cbd4a7615086a5059d142e285867ea5370bcc57d52998d460e2c25952978866195a94ac6950d954a4e20e86150cad4a462768ebaa2c70d2c8b1528f898613345e7434d806a008c1a6528d81ea0a4a945c43b0cad4a261798a7185ee29c2943c41501a9167e150830905c90d361a6833f0b3d49162049244a50b40442cc5283863e4a0635086ce9d9b14c4766527f97fe13045ed527d86a63aba93dc6a30b7949e61d28055075548ee91d86cea4db49b444a4bc98a622f22841c689210549de1778b14a4eb0624193527385da2a7a938caa105da2ad2937c2ef164149b6179926a962f0bbc58b526b85de)) (q (ReplayFast.packedGroup 6 0x32c039807103564d820f0c585124d077e091837910ee244c0ef8835097e3ac476841df8d520334064855d03be13bc22781e086f30de403291b5234601cc03888a3065a225c16948a3911a01cc03882cf112f0a840d641ab85420b3a091c0cd01921574032883500e201bc44b81ab0246228c8fb84c91a49228e358890e824701c403781231026134c692412380e201bc2638d250246394a0d5c897019a03242ae883500ea01cc03888a912121a2447a8ed10fca39fc45185311e6e33e47368e171b9235e412c848d0b5203e40bc8139024e06ac7f948a3921222a447a8ed10fce1e4444b80cd0192157443b892103be20ec4798813022a0bbc23384451145248603a807300e201bc7368e171b9234c46c586e70fee16a4202838301f205e409c87711d4604a247ac8f5121320d44848921099247da490d1b5121d24264548897019a03242ae89092352243a484c83500ea01c429891b519f237246bc8139103122a644b8893122620d406480bb103a13240d082d5129247843f387ed0f221f048c489031076242244bc8971126244c8db88a9124246d44a4492192260334064855d106a0bbc8f088bf0fda356c3e0890983be159a454c8350992207244bc0270036047c0328835112e077c8da890910ee243c039807111520be416982a1100522a645487f69213225c0ef8909019a03242ae8cf9236a20d405d8073124220642648e1703420cc48fa8e3a924301d40388db11ca6122c7244909906a131c3488ea6912f0334064855d089e14640ae850e83c30bbc4514065a36a20d40f0889709a60194407883503c2225c269919a912f078444b8835099220620f0c06503c21a1c8da88cb85e6223244bc6a7121d1a1e8da88e283c301940f086870d4e231a343c06503c21a1c29588350cea14b4465886f05de35a444b41e185e61a1c41a86a70d42078443b46878d5201940648073004e1a1c3fb82f926b91a1e03286a123610dee28e931080cb24241bd883500ca1a1c7534917875e17da484c6a700ca23d647a8834914735a4451437b8d420dea482c5cb121123d626388a989a6204a401c2ef11450dee1bd86a711ea244c454880291eb20d4298837b108622a635381df0a5619d46b4484385de22fa401c2ef11510dee35088350d4e21dc06680c900ea01cc037855d112614c41bd8d2f1c2246bc411833103f238da1bdc8350d4e019443b88930a62131c37386a50b4a220a032c06506f346d444641e18a62224a032c6a10d4e019434d883527ca0334064855d121e23d447e80270036206408f84ef022a362a0efc835124214c4297890482472074298881280cb1a6c032866b00f3180482440658d4e01944a28835019a032c06480730d4a1a8449d855d12924f94322891680cb2514353884327d2243c4018835019a032c064807500de019435286a1127620642ae894927ca191430b81df03c2048c0928e711a660de41bd807b00f14fa641a80cd019201d403980710d4a1a8449d855d27ca367c2d48dbaa7cf0dac8e353e5929214c448753e3899a3a9a25ec69f00ea01c422a84bca37b137c8de44bd8a9612f2866c07500e638042478e08925301cc038867b0ce60b3a491d0cd010120d641a8923236a24a29f0d1c303414d9e15090969247248c9b353df8c1a0a3432c4923a7be248a23fced108fe1f9a9efc07500e647e29eec07500e601c4352923f0cf60b4a491d3dd0d4a248a9eec92300ea01cc7ff509d924e085c95c49278c0e4272491c9230ba2249a9edc60927b30dac8a148f5890a23d447e84c112514f562dc93869ee70fdc7b950bf84a242fa183c175060d4efe34c93d49cc314ac730535f8c024efa1f7c0a907dd450606d91408a7f145c29f51d98a3a4d7a0e7c611039d427e28c909ea18303fc42e434b86964302182c25d06090fae03491d887d30fac35d83e88093012419b859108c60d6278bc5ad1e2e1cba880c08d22014f5e145828501a94f562718ebaa7a71a7432186cca7a345343168edf1f3e19629e7c0f31e69429631990a4a79b0c5c36686cf0666361613290f4862f0c6418b80d49a4b361469281391b5d490e0519242a7974ebc14b53c9812a026428953c782660b3a9e2d38924914f0e33a867702214f0607280aaa6df16041b185989e7f036c79f45498a3a1522982c67b0ce60b32960c7250dd516de2db867ea49706441934549a6de144c2a4818b01a948fe35285c2839f160c0e7859a97df02fc91f4bcd82fe056a22bd2c1179a2fba1a7c457069d2f8e35393048d271a4c5f147938f26492a545c4d3171d294e1768a528a7f14fc3c04a87950e2a2a9dfc6250bf14e460c1939103414ef604a809705d14eee304859a9c43388471882251acd4e9e04c93a6a773064417253b7a71242f27dacfb50a224ed6206855ca76702e40628292a6bf054c9af50bd88aa42f29d8cfb70a214ebe12f82650bf14eb612f821ea757061c09b538f8afe166c9c793a980c216627fbc0471fed41de0189076a74f0cfc01b4a6d85ee29b29d2c2ef16514e8e07c81289cc30ffc73053a186960efa9cfc2cf0596063409b526ba4d60bcc555536d8afe4db29cec6790a254ca605e93289eb309547ac52f1a5e2144a7acc2db1eb1052e0a5818102214e6e16d894e9e573cac1644e3f9c7e394c3608e54829f053c28753998d4a4e2433f5397965a) (ReplayFast.packedGroup 6 0x2b329fdc1550b3d4fe671b8382a7ef3e4442753f5834a4fce12681e4a7e33e4404153ef8ac2110a9f6c76b0ec54fae1ec8374a7d3037442783c51df94f960bc93a2a7a3038477b53c5836224ea9e0d0a51ed52f0e34186810d0a2f0a9d5c66b0cde06140c084b6a4c7173c4e749a99766134c4d441cb9302072c4e849c5899a13444e249c7899a13444e34bc3977e2f142e48bc297771a0c34292630b9e17545dd52638d061a145de85cb178123e66c28656906320c49d5926311f14eae340868527562eba931c6830d02498c57081151375498e2ec89d589a226d247cc6810d0a255c50f84d1146520c625f86831062275493184d112ba17542e5896111f2257a931c9d5097e20c434089fb022a258a736c43f0cbd275625f88310d061a0473685cd0bb2175c4ea88f924c624f247cc66b0cda0e2c2de866f0966106c25c818f0d6e18c49e288f893ab1a044ea811516014b3e31886589cdb12fc41886830d0239b457d811513a139b625f8831099a174c2ed8e6d097e20c426885d30d060e2c4e64e6d8cde19ac25f84b30972063c341866d11ee4f0420688f9259e1a0c34086851cda10ec52253c1887e10f45fe48f980e2044c35c904b01a923de1d58833a4f23a62418c6830cda19ac34086850d6e19bc418883311f22efc47b85d30bb62eec9e093d1177920ce336866b0d021a1435b866f0b9a17642eb8bc311fa24049f28bc490631a0c336866b0d021a1435b866f1062288c4198a290baa172c5138a2527cb0e2c9e8c4b90b7a12cc0c7841b0c6203549e2c43f0cbe03bc1d553c18d061a141c58bbaa7571a0c3428bab0bb2287a4dec48b0912334a4d8c9b1137a272a824c217043a075a760c6010c4e195c7608658931f1a14824498792f618dc2c289870bf20bdc4b682172755261e34e86370c0e1b344b6898f05e2261a4c7c30f131d4ee631b85bca59f4b3c2de498f85ea263a9d5c2ef130d4e16292837108f54da69e280368c5b18b430493d10cad361620d8d84a6c71a7c2a986cea6c3062c9dc535f8d3a18dc2df535d88aa4e82988c6831f1a0f943089110a583139c1ba4ec1a52a3e7c76051d18a5e4742698c5271a614abe02793c0a48b0164771522980be11ea75cceaf088e3ae2285c50b05d148662c2935ea41f183c2d051f787aa015c77144818a4e12028fac62520c5471604b826b279d3c6e12c81e8937f19d44df4f178b52096478d4851880a214273ac3311ce9304e0208339078e4714604c0d90101301e603820103ee37ea603cde503f63782526c3170d9d292e6a28d3b1a8e10140d283371e2d29165218c09148e29442e48a4c838f291c4fd81cb13cd07160e281c715f5290e6038a4b148a173c5214a4b8b9617545254c078ba617642ed8c069813304c60685d11811304e2e685d7182507360228229039a45028a9c03f22a5472e1028084a36f00fc78c51b383e20aec76d51af807602728d4c0fd025106f60de821e9a5b34bc2798d2ca34f13c48ccc41322e14606112824b04fd3ad60de8eb4a2a707fc03e50858b521b5a817c33b07fa0dfa7f9c03b1e313566047808d1ab13bae047824b04463baa7f6c7690dfd3fa64bd89790a62260a7d4c0ed1ed306040d04e8d831e3a32796c18125ad3c3e08393aa9df7014408f4ea781da0682736cbfb177613346044e4988220d141c747cd8b4e460439d87cd0bbd38ee00880171e0d38de957861c8e9b180c3a64623880e188a70bc3b920e9384606f8f63010137260308fa903b536c61fa84248ffb131c3fe4d9f8a3a3fb26c5c413077d1eb629c81470e4a1eb26bcc6051fd9356e3528d338b0a16fa698c45308f533e692286290bed10e621c8f2c92930ef428649458b720ea249dc061274d24861ea908488ff130c23f4913849a48a2484c6051d1123d67ce840b096523ce0bf809501e63c3a45cc1831df522ae0338f689153051c9608f1891470f0c907489f82f612249d1489788064032443c3f709164032434c09704ce0352427c3fd06760df2424c3c7205d06fe10f81bf0bed1c3e01e870e908705cc094480382f63fa23a6c57f0bf119a631386588b8f189c2fc45ab8a3248620d5c1ab10ee048c8cb8802891b032405d91ca853f037c04041ab824606ac0efd197270906ae0d580c9019a155c09191b500ca01cc0389197062a0b4c33881df10d2147414f41df906a465c8d3806500e601c418a82d30cfa0bbc45c8e7d0fce1e4428e918903be227a14fc6bd05e2181c42441df8d0a01cc0389197062a22e416988291cfa0a7c3f3874d0d7a077c2408113055a0bdc0e4884f0c2222aa0efc36b0bb222aa0d5c123228e048c0d581df06f3465c8cc41df82460bcc0d5d19726c5048e032883500ea01cc0388123097e0de435481df23c21f9473f81ab112614c479b86e705f2185427786850a4e0b4c33d85c711064934845888683571234032812306f2077c0d584bf106a47843f28e7f0d52032403a807300e2009c16b9153108614c479b86e705f21854169867b0b8e4da2246c06502460de40ef81ab106a1aa406680c90aba01cc01382d722a6210c25f91e10fca39fc346807500e601c42988f370dce0be430a82d3053e46cc03a807300e238446cf85ab091a19a2227c76706ad06ae25f81ab106a03240398027089e454c421444fa3c21f9473f807300e23cdc17c82c88357)))) (q (q (q (ReplayFast.packedGroup 6 0x28bc65980e100ce03dc35c866b051e0a1c5e781a098c324b4146868105ae251c341905f18e6052c65a8a2f1966038403380f7004e00ac35c866b051e0a1c09c8c5f020e3eac0c08c6907e645e45e7c56f179e05bc1178c91202e31568208cac945f0a3434082d7040628bc09c8c5f17c3060478e4a2f8d0625742c8839d195d252e496803f07e601dc019801f0d061a14306864712963c64379878d084a0f041ba83a69297106432b49478d020b5c628414b925a009c01586710cde0a3c143828d0c1a251c216814b01a9251e25f80f70066007c013802b0d72251c2bc90f50826252a4dec0e1084e3dbc78c494b8d061a0434282d71966314489b80e1027e1c3c1ba8cae928f19c4337814b0341250e4838830925b007c147828d1259241e34086851286241c26084c715a9241e4a18681120e4ff24a1c6830d02250c9fe84c317fe072452049438d061a0434284c1098e500249fca23148e24de2618a2c926b31846688c55137a20c2499cbe10bb228ba496ce9711dd241e2618af492033cec21248ef8d020b5c61348e7806a008c89248e184ae187a46dc6251a651c1638283eb11ab00541be48b7916e07f40fb8d06916f37841018d108f5f46743d781fb19dd20f646a883d116e235441e8d0491ab080410181f71a1d22de0fd8d00916718049d7862b0cb10f5e1eb84ff2331220602f882f81fe047a415c60123ba40843138ec1252a195c2b691b4904f026404b8ffc8aeb10842b44467888e130c23340258aea0094413882b0aea20bc17988e0908b0dac969482f804a176c179882e906f147c27390a090570674290c575106e148441582ef116d20ae01285db105520de01288279116176c41345218a42030c05c88b30341148606180b9034202542cf85208aeb030c05c8575106e0682415c2ef105515d62ba8837108a00942ec888105e6235241bc0950b3e502a2bac6830c1220dc898852125ba0cbc2ba865e906f182434180c3018a48247e44025804a20da459d2dd065e44d2456c0c70186026404a93b08f5f07f41028d7e804b470c96d8025018e00bc3d793bf26560e3a436c60710d91ebe0ce87ae90e7026404b917a908f19dc33d85bc805b024c04b9122804b009406280c3106e1a048e1802d241244d2420c69b1db100b642391c3017203141498203040a019c04c80930112007404b802d012a074c4208de51bd637346f48d5d1bc607c415c82b507fa0cec06c85a31b1e379c1bf817304aa1b7a423d1c3108b20bc17988269083031405c801d005a0a4c0e9883d83fa08141018dde906f211404b940f126a17342eb893f2432251a3d7c89105e6239a396d1d31ac90096a0780248d5f19dc916453d9a7216446a244378aba145c2894025886e009226ed20b0cad10de05c801d1d2d009604b80950d5e009418f92b0804b1abc21b80250a7a23bc2d285a90d7e0314049801d012e00b404a919503e207646808d0d19fa33a468d81a7044e137468983070ea6082226ec6bf056e1b2467a84dd1a3114f649f88b3238614f2357c437018a030c48886af127e250c45991c3064e236c17d80c5003a00b40f8883d03b2344c0fb8d088d5f244421b80250b521abc2e68845018a030c01691c3064e07c4423882b1082344a357c0c5018600b449a8937115a470c19388d505f607c4689453d85da236a28ac72d0efa0ed226ec09519fa05cc04c8d1706760ff424784f30a7a241c3d744378d4a10dc7ff8873056a20da21bc5850b8621cc15a86af1042145426e894b123e10dc496852f1a4d145689e882110e6240406380c30132025428a8fb69203026404a85170a2619d433c85c3056a10dc41bc6af106d13764808821018e030c2ad855f0d4613742708cfb19d5137622684dd097124064398821018e030c0178901094e1274499855b0a2a33ec675847b1bae3a3c8ae4cfb88620eaa675c02f003a4d22499c099005e007404a912920ea4d22480c0c70186026404a855d0abe0b0c28b939d247d21ce48091c3018602e499581a09083007401681d9012e025417d88d510e620bc0e488409203224449a801d012e00b404a92b1117a21140ec81c91a12210667d82db1a0520de49a9127128d208634e85852771009641b8821004a145635d886c804b210428a869d22ea1b240124515812a33fc04b8d1d0a2a244445e890105b634a2488c2a12779240606280c3033a0c9a420c09519fe0264a084025812a33fc04b8d1d004a00bc00e8d2925be0b6c45e48218126031405c801d012e00b48e181d91a16208480a823e9043024c67580971a3a089c9d988210402348241bcd1511de20dc21b80c301724f8241bc8370b9a172442048379266174441b48ef926a17344224437805e007421d843707564b041d34515929624d406380c3013200bc00e8095125a14547db855b0a3644a4477837512020d4c6954515812a33fc04c8d2f1a5a14c448f891108aa1452a08c5111a5a247a68ac83d018a007401681f11a2a07dc0ec8d0a85d3183c2cc41598afe00cc10b82a9124e4004174841502b20efaa07c097013240029ffc68327fd3f9e20a8fe6a80f501c56a540d88323eaaa05d1310a414cee99d8af70b9e2be2a04c0f902f604a2a03c353158d50162848e9aa807038406f8ca483cf06940fa81e6a8032efc0e48a28a7ff08e40ea53fd8d061a145d88a210392) (ReplayFast.packedGroup 6 0x34140d281f703c53f5e829839b1a993f1e01285a90b4e351c7e38d50802705e40348fb71e4a3c9c794801303d53ede006800f23713e9e12482611a7606a47cdc1eb0e36459a7bac64d1ee93de66a884050716351a7afcf5f1a693dbe08493929ebf0b0c6a14f5387263532779cef301013ce62568d4e9e0f347469d4edb80de03bc06a4ed9811e095479245e7815e02cc1fb83f507f20fec6a38d491a9e354404c8e491b0a179c69f4ec19de607a2755cd41057234ea741c343219137ae15c8d349bd3063c09b4de7807e377a043c1af1a72379c0434de59a7a34e469f823f044637926f3c1bb036e34f40e080ef1a7e08fc11183950b3a14f46f2c20113c535760c192089a4f0cc46a048a383023e6a2eec33707ee00942ee8dd70b2234fc071864f1a4e16a469d826f1aba0df46f284151a922f3c85988a29bcb03b40378fab01aa34d40c292a29abb164402683370eda1b844518d5d1a91378e101820119ce375c69f4d5d8eea1bcc3b987b11bbe339c2ee8dd7082a34fc3278d5d0bbd377e07080809abb16946a885a91a7609bc03987750de63c8401283f700da038c8328d5d19ce03b406a817103063c941278d429a4f349c1bf4dd79a8220cc6a683a11a8a3e8c69c804d0bba01bc0128d851a9e099419b83f700da30dc198920902fe060469b8d35011a03f4247837d0eda1b8436c88a3034e37366a485f31a7917764198d4d0742351419b8d511a02169486186491a7e1dcc7d187b10a7a17743548f531a8120ce1bb841d097e20ca6d8c0551d31363e071864f084d35966a683a11a8935760488d49011e34f468085f31aa134ce11181f3050134be0bc8d2d9a6a34ae15c8d409a53169429e90c31a4f4a842ef4d218cfa19d461b85a30b4a4c346a34d1d856a350268dc06b0e163c1c3be801707693466071825b03f2214268bc1851a9d345605685a703f61cc439d875b004a400c20283fb080e351c6a58d4f00ea34540d48d3d04d23e7268ac64b0b4e07ec1268eab03ca3ca43a482f50505340e32585a703f6093468a800f1a053456126806b225d252e2d388531295344e15b8d408e03352c2d1824d10a61c041fb83fb07f2351c6a885e71a9d214e001800f10a5179e2d18185082e01d42dc8d3b049a07ec012863b1f3a03546a580ed19ce343c2f38d489a1f02441fa87008bcf03b467385b91a7607ec2d18d0f1a86179c6a28f1b1de64192687c38b01da105c36490990bce0eb2686c1791a6a12b478745e7986e0f5c2f34d0b9a6a43ac39c4d098d7e1572681c61d200e0792680cd011a06342485f4d039a063426102820119ce34167d28d389a073404128864d01c647aa680c2510e8a1ddc82e4ce99dde1f7265cc1f71f4634e265bc62121fa1e743ea4cb18b5a0cdc2028384995b459c7af90de8e8f08043a34c9189a2134c5d84a97925a0bc417a8a9698d3127c24a867e894b12942558eda98bf15340a74b9198fa31dc1e48c3894d3082479c9166930b12c433f49718d4e12da0a7c51d029d24b617982f705de29a2477d21f130a0bcc4b8428f85b60832143c0e11fae2f3a0a5c28d050e23bc340828d05ae0a3c35c86830d0a0a343068c511f4631cc0a58cb507420e8c77c8d051a0632cc1f8859107922e444cd81151589052e1478c5100de052c418848510ba19ac3388c5f059a122c2448183196232dc20b892c851f052c1474c55866e430a4a1c6250cad10be20c842e91cf1a0c7d3442fa7aa16e401a838e851f1a1477d42878d020a3416b8ce9045e024c473814b0d021a141478287051a059c4a38c9118aa317c21781a11286057c0c18cb518d232b427782db090a432a217c647085e10ec2b08139007e1ae465980e1197215e44de90f507ee01d4658442f8ac204e401f864707e610bc4de8cb298ab3244049806700e23eac0c083f322f204dc217815f278232cc634901701c203ec62a4cb980ce15bc65b83f919721ba48db4cb9996e05ec07c808f0e2a1f0c9d191ed04aa094c12b90cd196232b465c841921f133a6473803f051a088468280d90406436460448e799d20a344738d0499eb01841ba48e79a0233a467a822d11ce1a0c88f814b051e0a1c14682210c8e342c68483c91a071a046814d0981c21a04342911b0fa21bfc16b90e11a11342e07086830d021a1403083750782446c3e886ff05ae2c5c684c9470f1a04e42128c5f07e63eaa683c0d922353406674828d1a02341634082d7187d34066808cf49a070b5c6574d01807608b4336860d044248642fc91130ca6322c64b81a904a607f41058f79181133ee02d86830d0a33ea67fc3c3179e1e1c67ec779076533ee19f93ea99eb0a346304ceb807a2c5c6254ce9851a08e4630c68124bd2f3e1e18db0940f27dc1778a069297096c0fe8700925b1a0c147860d1e1a3e1c049912082971a0414682d7029624b44a580d902ce30fa4a5c0270056252c786814b125a1a0c82f8c73007e0a3c146822107e6191c0b381a1187e1584217809d196640ac37f494b81a2052c07f8027005643e44a54a2f89e61ca40a3494b8cd619c4166414b804e00ac33586710d0219bc1478287051a0b5c5e7811102963a0c06a414b98c224b4146868105ae251c341905f18e6052c65a8a2f196603844a54bcf820e0604013802b1e1a0fcc146868105ae31a449689470d06417c639814b196a)) (q (ReplayFast.packedGroup 6 0x34d4689cd131a853c7e0dc81369e2f11749cc4f05826e34d2694c5a704b607f40f2873b0f1a1d6c6944f0384b6123c2d68f9a9d230fec20284011a96351c6a480990fad39d60fc829e9b9b10741d34d219db60e9a68bc2651e69210e15c90ea87d71cec78087750dd20dfc004808283770fac1be41b98376352c0dc83f91a2d06e60dd8d4b037207de0708d64837335940fb81b91e0a34ea0fbc1b91a7607dc6a68d2103fa210c0018e7483ef07dc6a381b91a7605c41c98d4503fa252c0208d5111560c1e04780911b9907de0fb8e90851f17cc18341f78376352c1fb81b91a7607dc0bf81850306339c69b8d4f1a86038424787de837735940dc8d3b03fa06040bf81831a6a34dc6a1828f03763d2475180070dde020a147c1b91a760a3c0c08d35030a353c0c18d431e2e3c0c6a34f1783fa16a42478f17002e3c7a782c2590306350a421c1b91a7607f40c28d4f010a1ba4376871521fe350c0c681891a6a34dc24490d3108539d669081b91a7601ac0b88f05011a34dc0c38d0a929707f412d894a851f06e469d81fd1cea354405781851a9e100c6a3828f0dd20214781c3971a4139d605780b5037234ec0b884071ffe353c0c78d0a851f3cc40c18d431a2e02bc05a81b91a7605c41ff8d49072e342c0c38d370be634f40d4828e9bc7037c6b2c08719cd0c161288de2837706040bf8d351e0634da0dccd2b010e06e46a88d3519ce06ec182423f9d461bbc04241b99a6a033c0dc93d51a8e35040bf8185030634dc8698d4f1a86359440141b9817a008474b8ce71a2e06bc69c803f036e34f404781b9205605c405e817f030634dc1758d431a820b6c12a823f1cea352c07083f9115508fe69e8d391a7e08fc11189de9acb1c5c38f8f0b0eea35940d181af036e34e469e82090442088c8838d3e9acb07c49ea85a31a8e100c7eb43058306350c0c28d4f02fe34dc067901503e2401c2d18d511e06101c12e871d1aca1d643da80df060940560c18d4302fe34dc81581b9036e405469e502b810e339c05e80cf0406081469c8d411a7e44341989107053608b490c5007819e07c49ea8d470b4605c40c28d4f080634ac69a848f200d4056175939aa00f04b4801c71f0eea3f5a29dc487112e14ec3ce87709a43060487541bb830243ac6a08fff1a4234ec0dd8dea9fff10141fd8d471fd70e5c6a54d218b4e07f46904e91830234d2690c25b02e205fc0c281831a6e353c6a1808d03d23aa439b873b01be1d5c3ad8305860a34fa0ddc1851a9e101c6a0812121d601a474880e11a9606ec69087d31e423f5c1cb8d469faf123c1c14e918306350c12e81851a9e101c0bf8d37011a05c4385875b1a410c1e1838d3c9a43060c6a1825d030a353c3608407017a033c0dd86210c8e192c7488d3e837703440678c370b4616940f882b12366351c0dd8c691a413f1e0088d3d070a168c88a4de5845a0a5a6f1c64b0505375e1c88d449acb03f404681711e11345603a802501aa435c13682631a7a34ec69f808f03523f1c06f8d15230934a612d81fd07e6105c20584110c42353c6a58d4901c2343c29a8426996f16949f8838294d33a5c6734a4b8b72238620c838e8f9b00943e688339a3a350a3e6c24f04ba34fc6a880f5081e3e0a369c1791db117760788faa8a7b0fd419c83b2810f1b4c0438d4703ee009403785dd1a9a20cc6a5839f1a8a0cdc6a08fa51d3214f401082b91a6a122c3e681f1270e09846a88d291a7d1f360f792f91f3a12d451646d39a82238469a80871a8e07dc68e8d43004a03b40378fa51d321f3469c853d004208046f18d3f1a96098473a83a31f3a07c415d8d511a9a12d46a786d3243a122c3608bdc810f07dc0438d411f4a34e41cd82011a7e0cc415d8ebb05ad021e04388e19a5607da3d9c26f2819021e0fb806f01da021c6a78185004a105c06a826f1aa23e0c69f864b10d234f47d28d39047e0e64111865d13c9021e69a8087196e168c0fb8d1d1a863544360852b02f217746a68489149623843d98a6891c307dc88a8d3d010e35442038d1d1a861b043da8d650816352c32488e09acb1ed40fb80871aa2101c68e8d430d82097401280ed1f0634fc325861e810f07dc04393d4996f354420381f71a3a350c360825d0a5634d40bc85dd1a9a12245258d650816352c3248cb69acb101c0fb8d1d1a861b0412e802501da3e0c69f864b0c421f543ce8a69a1fa375a525c1f71a3a033c04381f10b761b4c1c58a348f9b0e846a6839f072a352c4198d4683ef34ec0768a691aa2359469f8fa31d2e34e402a81f70a7a1f343248a4b1baf0e646a54d659aca351c32581fb1f4a0e54682cd390a7a1f32534cd3b14d234fc0fd8d651a8e341469e8fa5072a0e6469c853d047e352c1118de50c9e168430489e49acb07ec2ee8d4d1066352c1cf8d45066e16a412680ed1d2e3e9401c8d390a7a06947f545dd87463e946a5839b1a7217746a34a6994d20e8c6a5839b1bae351a534c2651a7600940768a6906620cbc164940d1ac929a66a6806f004a36146a7826501da0a6c75e86530442352c6eb8d470832341487c8edb1f5634f46a1817f1a6a06a469b848914d1359603782c903023a6400e801f1b0a270409b45dd8bba20cc6b24d298c9634a2682c41901da01bc04b914504d6350c06a8fab04b206140bf8d351a9e434c7eb871d1dde) (ReplayFast.packedGroup 6 0x7dc14384251a920f048b0430185be34f2095c06b1a6a01a412980f702560fcc20b8411081610646a78d491a9635440bd809103ee1c2c793878d091235341c98d450c922f3a095c06b02563a8c377808719ce1d6c69d83011a7e10dc87583930fab41946a244379bc6472a180c03103720c0413084368eb7021c673812b1d461bbc38e8eef04a61cbc3ad8d3f015e0c023adc25303fa177c040472f83f239d42efc00703c504ae0358d35006606e461b872f1a861f5405680b302f605cc1808d4f1a6e34fc043810d021e339c2ef8d3b03f204ac1c7875b0b5e43a43f1cd151aa104ae0358d3501ee121424c90eb02551d6e1808d3f04a600cc0dc8c37071e168c2d781e91aa21cec326878d0eb6109c31085611a11177e13685de8fab1cbc6a1806b1a6a094c07b8033004e04bc0938485010e0e3c67385a321d60e5c6a08d4b03ee179c39582b51a751cbe0358d3504a603dc019802702f2456c0938485071e168c0438ce721d60e4c1cb8d451a96179c02081f706021cac69f8d3b0c9e08142dc88ab0cba20fa395c1fd10a63aa2180c06b1a6a01a412980f700661cac132826104c6097c6a88d3b1a8634f40bc808f06023c940fb8d4b072e169c8af8eef07321c7467390eb20b11c6e38d915e8e57009c01581b90e5303c406a45df8056009c0dc80d500d634d40188c3702f605cc6a78d3720d204342db81f0886f3a446a885b903e10c0638c8f29025e3f748af407b8e561d643a187271e5206a410481e304ee0c02035c43700d635441378d3b00f609ac69e801f017e099469f85bb9f1607e4534407b886e01ac6a8826f1a76041c69b82711a8609ac69e82db0352094c3ea406b886e177c69f825f04c234f469d87290e6601ac2d18731197207f4673406b8e521ccc21b85df1a7e098469d806b020e34dc1318d4304be34f416d81a902120bac2dd808d04a622e438187e31a8e16b43978cb919ce01ec4c447e3886e177c69f82611a76041c69b82631a86097c69e82db02120bac30a80d300660e3c5d0907d1a9e1b042d38b368e53041c69b84370bbe34fc1318d4304be34f416d82611a7606a412987288bbf3aac0fd8de304a6007c01887e307f6101445c8d4b1a8e168c1c883991a8a339c32590651a0a1bc43a587b105023df42ef47e38b76378c68145bb886e034c05f81071a6e094c013802b015a02cc0bb81751a9e350c74e808721f209b46a88ce71a7e34ec0fc85bb10a2351a2ddc1b91a2910de21b8d1288830fcc20c841b082a351c6a784411a9110de6958d3b00d6041c69b808d04a605d42dd8623086e0fcc20c841b082a1c2c6a38d4f1a921df4220c4f30fc510de2dd8623020e34dc0ba8d2b1a760234085810904a600ac0dc8c370882168c2d78d470e0e28bc69e84370be6353c6a4840309e6346a517c25303520b6c39887d58e661ca6785820c8e0f06e40fd81fd1a7e3b6c67344378be217cc31b867f0d4610dc3ea44418056009c0dc80d50b76188c0838d371a5634ec0858109006611043838a2f1a911c1e01985bb0e52401c6a38623020e34dc046825302ea34ac69d806b0212042c015802703720354220870b0efa0cec03581b9186e0ed427887d50cfe17c438347d58d8e12bc2af47298b76188c0838d37011a094c0ba8d2b1a7601ac0198109021600ac01381b901aa1104385877d0faa1ca407b8c371a9e40546a484f322660b6c69e85f10cfe0ed419d8d470962238280acd37145f01ac2f987078e0e34f2220cc370882353c20183ff1a8e352447085ef130911060dc8c37200e351c1fb8d4b08820ff46a44441945e11042f786270cfe12bc2ae5007895a23823eac5bb0c46041c69b81751a5634ec035808d021604241298027005606e461b80b707e603543ea8d4f200e0fdc1fa8d471a9212b42d78e48a00f16ec0838d3702ea02341298d2b1a7601ac31180b70056009c0dc83f3200743a406a4a2f8c8a17bc363867e8fab0fe48744623804e00ac0dc80d703ee03542078d4a8b77041c69b81751a5634ec12980f7004e00ac0dc8d510b76035c0fb80d51a96102c2068d471a9e16b43608a2f0faa188a517c1f71a9610346a78409145e35222ddcd51020e34dc0ba8d2b1a7601ac04682530b7622e405b8f250f3a3c848018485200e440c6a35007890a041c69b8175004e00ac0dc84ad0942353c6a686c10ede43f427884f31a96352421484baa007041c69b808d04a605d46958d3b00d622e438487b52006353c2d386c104a6188a801c8b9006640d46a38d411a5634ec2d6806b020e34dc046825302ea1c24777810b0212007c61b82bd22be07ac754867f1a7a06940fd8d391a7e15fc82490f0917304240838407080a10046a78d471a922e8472445bb8d4a042c0848c370b0a19fa2dbc5b30b7619fa129c5b71aa222e46a38253016a03dc0dc8c37054a401c2d185b10c6e18e428a92490216117469a855f1a9e400c401500784a609247cdc03103e116de12e85b71a8522e61298833054a094c0198c3704ba09546a88d3d0b7217c492488e08b6f347412945158b6216da129cd3b049a34fc015825304b2350c01390f884a734ec1268d3f04b2350c1248f9b1172096c6a884151a9210646a3833b0836353c1298d3d04b2350c05a80f705b20b7c69b84f30a2a44ca7cdc25b0c7a35427a4c6cb0ce617da79ac17b02fa))) (q (q (ReplayFast.packedGroup 6 0xa3c6a78d851a7e01ac0438ce70b52244a035c0131aa200c469d828f1a9e009c01580871b0a339c0fc8d3e802704bc1478d4f029234fc088806b1a6a00c469d82c504a604ac6a385ad0026350c19780f10536440c3238e36829304ac6a380311a760a3c6a7812f004e00ac0438f9d19ce34646a5412f822200c469d812b1a8e01ac69a8253029204bc0a98d510b5a004c6a1826304d234fc69e81fb1a021cc46a5873b0eea44146588d490ab23512097c111006234ec0958d4700d634d407b80ad1bc634fc132825f025e354469e8ce90e39054e088806b1a6a094c07b827104d6350c69e81791f250526088828f1a9e01ec69b806b1a6a094c07b85091a9202440a481531aa209c46a181791e4d054e03d8d37051e353c2848d4909e204440188d3b0256351c2d6910a829304441478d4f00d634d407b80ad025e1c5c3bc8148822300c469d828f1a9e04ac6a3806b1a6a06e4242848b1a9a04440fb8de3058a352c69f80d30ada099412f85571aa234f42d6915f0b8a0522088c12b1a8e01ac69a848b1a9a12140188d3b051e353c03d8d37004e00ac0ee81791a86021c2b7811119ce35440a98f9d1a96346469f90f5065e45e20a9c56f01a6054c74d41dd8256351c24280311a7607746a883070b5201ac69a825300d23c947948f21006234ec09581eb1a8d07760ee80311a7604ac6a3806b1a6a01a412985ad0eb204ac6a380311a7616b430a828f1a9e01ec69b8027005606e40478091020234f46a484130a12035499485f524b507760188d3b051e353c03d8d370256351c0dc80d303ba023c0488d3d1a9209ac2848d510abe17d42d6925b020107760ee8d3f017e00c469d806b1a6a01a4129801f1e4a3ca41bf8d5104d616ec69e437f8256351c12985ad03f607a20eec0311a7604ac6a3806b1a6a01a4129826504be354469e85ad011e07748af414980f634dc0958d4709e214247e78d48806300c41338d3d011e094c1308d3f1bc601ac69a806904da350c0bc870b0efa034c1478d4f00f634dc0958d47029212142458d4d0ade110474d8d4909e23f3a0a4c03104c234fc6f1806b1a6a09b46a1817904ce34f40478253029100c6018812b1a8e01ac69a80f71f36168c1c187711d46456c419403186fe0a3c6a7807b1a6e04ac6a3806b1a6a094c0188485091635341c28125010e339c2b784411a920ed43f943859aca01ac69a848506fe0a3c6a782c504a603dc1c28f0902f220ca220c41328090e161478d4f00f634dc01981b90122000c6a48f19082614241df86f30aae0f043c68f8086ff0a3c6a7802700563e746a542c5804e00ac0dc80d703ee03542068d4a851f0a3c69d838504da01ac69a817b0256351c247807b1a6e043c086825301ee30dc1bf8f27011e024469e8d490bea0b1433f437f80620dfa1c2c28f1a7600c41c28de31a7e09841bfc37f076b168c0f843859a860e140958d4701ee01ac69a817b091e01ec69b810d04a63c9c1838d51059a236435086c112290e160958d4701ee01ac69a88030e3e1dd438c828f1a7605ec247806904a60e147938ed91f8d0e1603d8d37021e30dc6f18d3f04c246cc2d1837e851f0a3c69f812b1a8e0e146a885ad076a01ac69a817b091e094c07b837f1f6e3c9a1dac12b1a8e01ac69a80f704be34f438d8802870b0a3c69f806b1a6a05ec0958d47091e094c07b82650c460c1c793428f9aca378c0358d3502f604ac6a3848f04a607e405b85ad1aa20c1c0358d3504a605ec0958d47091e052607b8f26816f41ec71d838480f701ec3848d51004e00ac0dc82650c461ca43848d5100d634d40b9808d0256351c034825307e6105420d870b1a92353c3ba833b091e0df203dcd3f00f604ac6a38027005606e41478d3f016e350c6f187091aa201ac69a8173011a04ac6a3825301ee3c9c242848f0916353c6a6811188361b2484c40b780f6378c3848d51016e34ec0358d3502e602340958d4700d2094c0dc81490e061f7c0888779090a123c2458d3d1a9e353422085f31a920cec1da84f10ade155a0a4c12b1a8e009c01581b9051d01ee6f187091aa202dc69d806b02864f0c69a81730256351c12980f70372034c138826b1a8634f416d807b0222052420183f709e2353c6a5863f0abe3ccc22c8f2e8e131ccc69f8de30e111cce3ed80d30256351c05b8d3b0b5a01ac69a817301ee06e412f82631a7a350c0d48fa705b63c0c242848b0fba1c246a78d4d0e6607dc3928d4b23fa0522384c12b1a8e10140358d3502e6094c04680690e161dd43848eef016e34ec2d681ea8fb704ac6a38405016e34ec2d6806b1a6a05cc046806904a60dfc3acc7090e163bbc3ba81eba00a07aa1bfc12b1a8e01ac69a80f7004e00ac0dc80d703ee03546a5840d0812353c3ed8d48816f00c405b837f1bc6480c69f437f86fe1d64133826d1a7a04446a14759816e3e6a1bfc12b1a8e009c01581b9080a0fdc6a88d4b04de4f3a05bcd1d016d04460358d35011a05cc07b825300d23bfa05bcd43028604ac6a3806b004e00ac0dc811104de02dc147c3f307ee400a05bc06b0256050c088826f0c4616c42d18d3502e602346a3806904a603dc019801f004e00ac0dc8c370e121c2c05b87590eea3a8c40191671a9e121420d837f0676352414786bf1e2e157a088d3c3108e16f433c8110907f102c6a5475b8082) (ReplayFast.packedGroup 6 0x101c1ff8d4b1aa23524788826b1a7a3e2c78086e903cf41946eb4005802606e40f380b30009079e0438ce700d6378c0628d3b024b09340fc9084816f004c0dc8485024a3c12002c0052012001403880b707fa079c6a440b780d6031469d824d010e339c0fc8de30b5202da0f3c1e71a9606e4788806b018a34ec126808719ce07e46f188511aa209ac2d48d3d0e621cec78087750dd20e040048e74800b079c6a5806b018a34ec126808719ce07e46f18d351a8207dc2d1825b1aa2009436b87f5080635246a7857104ce00146a1848d1d3900160fc8f1b0e6e3c0475186e922b6001473a426783ce352c2b884851b12110427f816e84b7021c673806b018a34ec12681f91bc621420fbc06b018a34ec126808719ce07e46f181f71aa216b420281011d5107de0f38d4b00d6031469d824d010e339c0fc8de30b521fd46a485f31a7a1cc478086e9010a4194875839d1a89079e03580c51a7609340438ce703f2378c1fb9084825f019c79288ab1e52177a062c12f04de354403581f71a96099c69e808f04da350c12480c51bc6021c67381e91a72096c1fd8de3010e339c0f381af00e6021c67380130072010401b8d4506be076212dc08719ce081403541f7825e01ac0438ce7040a09bc6a8864b049209bc6a882671a7a09b46a180d31bc6021c67381b903ee096c3748745010a0a0c6a083291e3a210a12dc08f1bc6021c673806703723cc43b087770f86187c0be81750d7e0bfc6a78d370ae2156c106886709e2005c8488d4883ef09bc6a882671a7a09b46a1808719ce101420084071ffe351c6a48d4f0722351483286e90ae2406c69b916110ce11043a6843323ba3de452241e9807e07fc04086e91e6243120f3cd2f115504be03981b9025e352c7888d4903d2079c6a341e9825e352c03981b9081607a20f3c12f1a9601cc0dc81e71a9e10340f4c02501a9079e0978d4b00e601ac0438ce70372009406a840f1aa216941288f350fe904be039806b04e606e401280d506fe04bc1c48d46825f01ac68086391aa101ae0358d3e825b0104143412b84be3792035c08719ce009403585a30abe04ac69d82c52226171469c803f025a351c2d28d510102105420d86e91a92353c3b5884f1a82123c6f5412d84c2021c673812d107d04ae03580250372169c2d48d511a8e01ee1328fc480d7021c673806b00e634ec0fe883900d601d403980710d5e1a9403d82ce8223079c01f8ef280f7032c0dc8c37244901ae0438ce7037230dc03581fd1a763504130922480d712946a88025010e339c0dc81e9025634ec2e0825b00f63e1c06a8d3d0222098c3988d430e6e3c043ab879d0dd202140358d3521d605e47ff872a825707a42528d51004a06e47c183f30712351c42381f71a96102420687cd1a92353c0438ce70676430c3b88757012209840dc8c37060e1b6c09582c3025e48220fbc08719ce00940098c3703ee16ec69c81af0d4a3a0c6a2838500821dd43798dde83d300940438ce7037207a469d82c504c2444c69c85c50b76351c3eb812d1a9517160438ce71a5604aa2ddc08719ce00fc1f9906f0102352437484130ed6353c7eb8d2c83d312946a88025010e339c0dc825b00f63e1c06a8d3d0222098c3988d430e6e3c043ab879d0dd207a46a384050dad07a60438ce7010a0204020806b1a8a0e4c875407b84b600940438ce70372034c1f9807b0dae351c3eb84170822352c6a78d490c92343c694817702fa06a469b8d431a7a0b7c87881a51a7101ee03d87731dde07a22afc08719ce07f41018d3b222634e2252c1b904ca30dc9128d40886f015474b43eb9e7234d21dac0131e3d0e161fb8fd286ff34fc3278de303e206bc0db8d390e8e34f2183c17b02fa3d7a096c02f1a9e0fe40fb91131a7200fc0968419082235446a482030c92020414386f31a8a1e3421385631ea504b607881b9229d00be0dc8417005e0984078914e805f00bc20b8c371a7e0c1c1c78485095a129469a90eb086e1ba438a81f104da04b40bc8d42860f07dc01a8335067a0d146a28d4907ea4e1c6a8864d19fd00be20b8393093235141c78e49008200bc6a482c51a7e08143278286858b06e40788f82851f00fc06b808103fe094e0788d3e83d709343768f290e5d077620e81f91bc61c020a9cd3502f2342a0a4c137092e128c9c5412f9a860ca47b0412b825634d40128de31a7e07dc6a581b900ee04443eb8d4701ae04bc81981a11e3a353c25a848f10263a02097cde31a4e34fa095cde31a7e07dc6a581b921d6349c78e411199ce378c69f81f71a9602bc00981b904ca098412f8d511a7634f42d381fd0e621cec3ba81111a8e430c88183eb066e12146a28137073a43aa088cce71bc634fc1308d3b03fa09946a885a704be34f439887370f3a1d5c1318d43022201ae00981b9026e12142568d4f0d823dc43b7875505b213c403541119bc634fc0fb8d4b037234d46a0833102223c7487541119bc634fc1308d3b03fa09946a885a704be34f43988f010dd21cdc75180ad024e0014041407b8372035c0fb8d4b004a378c69f8d171aa21f5c06a8d470812430c19d8d4880d7056c69b403181ea345a009cc37006604ac6a3807b1a6e0434087801307e6101420183fd07ee35446a78d491a9614241df85ef0cfe1b1c2188866802704ac6a380311a7600ac01380131aa2)) (q (ReplayFast.packedGroup 6 0x27144d4428f8132104c8794287a2fe2f548bf84cf175d099e5e5853117d908d611a89c9135a13044dd425b8542433a129cd2504a635cc09f8cf684a704f409d8cf2846b08d498989a4846b13348e6421d84a23c4a0f5c28d0665077603981dc83cf112c76b41e58e2204620f1c603043a404481241b981fa3f8a0dbc35108fd0696301859882a70bc4550412783221572062c607042e17f205bc3b9205102c63099136810f19ec33982ca805f0fe40be87c2802709c487b400f81d2016474480aa801b099432982988013016c9d34005845a0a52001c00501e234fc001824f1a8609347834003800a03c4001800f1a7607ac1fc8d4f001a351c05980091a6a001406b80bb010e339c69f81f90bce1ce424c90ea801f0014874800d1a8e021c67383f907f6353c6a885b9005d003600283f721d1000e0068d3b1a3a000a006c00d001e34e40d29039001e34e40438ce7007e003412d400f801a001405d808719ce004c05890e9001e1ba40fb8d45018a1cec7948775016e023c0488d3d278a352205bc08719ce001400490e903ee351487580d700ce3c9405b83931a8e3fbc6ef40c5801a0014874800f0dd2078c0438ce7000e377a007c003010e339c0048d35001a001406b8067186e3c0400787c302e6078c7c58d37034634f48558161046a1af2007c00f03c502c600180b1065a3502058c1531a7e003400180091a6a001405f808719ce06e405880c502e605ec69b8d4f21d2049c37486f31e021e340db8d471a32354436483271f160c020dbc005001234d4874817b1a9e05cc69b800d018202ec05c808719ce004c61b9069036e3514327875a836f018419e803703463a840f284ab0b463f7a093c00501ae021c0428ce6818b003406280048163002469a800501ae021c67380b10e71031606b808719ce019c774400d800a030405f80b90e0d000e6a180c51a76079c1298d450026023c69e81b70122352400280bb127634e40468d37001a000c0048d3502f2035c0438ce702a634fc09390eb04ce1ba438a915b090a0e4c6a388031a9e09b62b7844084cf021c67381ff04b7001406b8080824f049c77a915284a7001412981e7012235240478d3d000a43a400280d70182021c6738c371a820ac415d825b0de21bcc3a5878d040a193c6c78283084a0a042b0832907820884412837b0bea4e8433f425b810e419467341e7801234d40bc800501ae021c67380670f861ba40a981e70faa34fa0f5d0e90009079e0048d3502f2021c673800501ae02ec05c8013186e054c69f8d4105620aec0ee8d39007e07fc45541dd835e3a0a0a9c0f1000904be3778ef6818b002469a8d4302f2001406b808719ce03c469f81f9025e000c00790391ce901ae27282d68013001407883b50012351c2568d4f094235340438ce71a7e34ac69d81eb0f1201ac6a583f90ac6363a035c0f30009002669f8d2b1a7609340438ce703f20ed424280090dd21dac78085a903ca005c1c04009810e339c69f8d2b1a7607e41da8485000a035c05d80b9002630dc35380091a9e129c14780811a7201040ee8ea11d063512004c24d010e339c0fc8005080643a46ef872f0012410c39d4005800a351c12d806b082e3cd46a7406b84b6079c6a580051a8e01d40628d3b00d6021c67381b904da34d40bc817302f6350c69b8d4f21ae025474e8d3d1aa219340a990eb0fe215bc7ca4153800a351c0438ce700d6031469d81f904b609b469a81791a8606e40b98d37012a01d40bd8d4f1d3a35440f38d4b0c9a435c69e8153049a378c13386e90de23c043a58731050234cc2d182211a723b9c1c7426d82a60ed2133c08719ce01ac0628d3b03f2378c042415384ce350c12d8153000a351c03a808719ce01ac0628d3b03f206e41368d3502e605ec69b8d4f012a3a743f1426d83ce352c0a980051a8e031469d806b010e339c25084ad1a9a353c2b181eb0f12363a133c25b000a351c0bc817d07d5096e1338d3d012e054c0028d4700ea01ac0628d3b049a021c67381f91bc6019c0dc825b1e4a02446a4841101aa09ac6a8826d0b46214a136c0c51a76169c080426782a601ac0628d3b049a021c6738de300ce023c792825b810e339c03580c503d634ea0fbc0411bbd079e0a980051a8e01d403580c51a7609340438ce71bc6019c0dc840b03ee009406a826b1a7a023c12d8f250dda079a12dc1f7000a351c03a840b0372009406a82711a8605f40ba8d4f1a1a34da0fbcd51000a351c205815300d6031469d824d010e339c0fc8de3037207ac4a587490fa6192c2d38d15060a188417e8d4283bb0acc6a04153800a351c03a806b018a34ec126808719ce07e46f181b907e607dc0ee815321d6350c86b8d3d04b6352c1338d5107223514020807d0dd23c042d3873084b7096c6a7806b018a34ec1268de3010e339c0fc81f703ba054c6a180051a8e01d41fd83f51aa2352404c8e9c84cf096c6a7806b018a34ec1268de3010e339c0fc81f703ba054c6a180051a8e01d40128e9c84b701ac0628d3b049a378c0438ce703f207dc0ee81531a8600146a3807503720fe420383ff1a9635446a482711e2107760028d4703ba353c1fc8fea83bb00146a384991fd6021c67380b3000a351c03580c51a760fd46a481dd1c9107de0028d4700ea021c673806b018a34ec0fc8013037204dc2568d4f07f2) (ReplayFast.packedGroup 6 0x324035814b2411079e035860d1f92468a035d1ab019602ec039806f053620f48c6806b00de02ec066807505ae06dc34d83a907564a440f3482d9e021ba473a480f87ee0df23c1c4f1077d1d6e263875a88cf14b427c41238246220a17ec0a905f90de68f9832a83cf0d9c22141df815a3c62035c06b23360de4035807500e201bc013801b03be118408f8253234615bc27081e7111a243c08a8d731b06123c6c341e780e201bc00d802708c2047c12984e10ade0bcc038846100e621dc3ce8e7d0fce1e4417684672342465c1508d691126079c43c41df83be0de403588cb00d646fc06480bb00e201bc0d084e704a6057403982c90f3a24a49c682f910c20b6495e929d06d61e0c265890512151e0e03a80711c8e36bc6e98cad091e1fdc8d8468780ea01cc038879d1dc1191623b8b1686f301cc038879d12524ad49c68e93036f139427681aa80d706dc03580cb017601cc037882d0536495a0dbc64511ae1a1c8d688e906f2006c01481d927b6464495b88c5036e231a343c06b00e601bc45b882c8c8b168c9b2837991c601ac35a868680d701ac474837910dd048e03a80730b0a18dc92d406b91ba19140918d0500d6231a091c6bf024601d403891d5101e1a1a322c78311ba0b5c32386bf019a032c03a8073265613b446b86450c2e39bc2d48e188f07237425f88d30f06231a469c07500e2475440793bf11c5203e8f285cf11ad1e0e29188dd1a12238c99588d7101e131446287830b92234a46ec8dd1516468a684c4cb101d2a2e16b843b00de13b45454d058d7e1214091480180be4c0a170c6071002358a0dec67f05c206f2174c36705d1340e29384829a03160c0d7859a99ff0f143e84cf98d6e195a67bc09524251c1628b851f08bd06ee1e48047066e0e149f6835680231c1400881ba84b7142412d4cf38a0a104c9d0425b84b60b8c0ad4b9f943a2e942eb8b9e81430fd41e284231e7602825f1c51f09050a1e5f19368846b0a1c11a4ce980da10147914b49969236dc1ff8dba9693100c1fe8dc28897112c5a44ce788c6012c1ac4cb98cfe32c622e845b006d28ae26184cd145530de5bc9333170930661fd864d084d0a66078832f0531305e36787450af130260628415124d2f9602c81d897a72f4c6018be509822f12602c6070b1a08542fc423f827a08fc0944c018102214c01e800297f3085c7b24bed89864d0a3dfc0970f7d22b60468f7a8dc712243ed46c981be08147b190648bd74aec60043eb9bd20b4a138c05506e902de0a183eb00de03b413880b70cda17ac8cf43bb87f63dd205bc14300de03b41f582710a3a0eec04c8013016e1b8c2fc45ff982e30642e48c108bcf2f1c2678c0484e314741dd81830a22144c33c85ff04e2004c36488ad033a405a1ddc0c7077614442898e9d0cf217fa1f5c51d01da01bc04b85e7077614442898e9d0cf20fac2fb86e38c0e1b8c79e928897ab3a943ed4bcf811e092c7924bcb91da3e2442741d18c2207440e79010978719dc33d85be977710548b84ba986464f4a5d0c68f0a5e1b1259bc63720c52cbe9c480370b1a4422568c415077d07460e885988b4327b456985d115a1074685781d10b412a5e0e79284951701d41d54a6f811a13cc1ff8ab494d319ec1529284945f134454549c59806133c5e249a9965e0bb45bb425984b209546fb49a596f226261798af89297115c5fc47378b0a1cda3a2c0f30e8924c6348929e9243036c8c0491581be472a489c60119f11f863f08ede91f305d479f48ed87fa472246cc3c30a79179e03785e68d470fdc80642ff8d460bfa45cc221152d003607a800c913f024c7c248978b0a4d7a43fcbbb178521a606c8ff290a700ec604485188122482421c13b113d20fe24388968b8f18042e3483980e621a2349c6a90d2520ce28c90949027180c81248038c0247d23fac08b1ab1152622a85488fe70a949ca47e3883647a23f0d1ad26311f7e06f90708d271a24349478386d621fa20cc5f70bfa10643c147dd80ba3b3a3edc1732351003e11c800e8faf08948d747d5807e080c6ef47cd81b63c5404e479d8cea489a2c4c62f0712487208ec11d023616223bec5311e991de6306898e8edf0a443048e6c8eb73ac48f047598d1a4f8a3abc3ad1fbe0eaa3aac4cf0acd1d1e34d8eba8e8b103c009473b8d4612e239cc5490776317c06a47378c6e418c2ff860710491cce21d84ee8e5f15fc1b391c68e5723e432f447b8a4a11ea394c0f10341188e31186ce8e3b0bcc4b3471b85de29ba155c79105561f82387c3f708491c2602383551fda027a05bc0b70cf2385a383c4d31da10ed603683b48e03021c2df46df9f763ff236dc2ef14111b5e9ad8b048d8f45741d346418cf60a941519011238d151634e85450c821b2a357c367241d188e1998d850d99188606e803b1dfa3dda30fc627245d179e07691448bbf1db4375837d015e3c622e2c2030b22020c83983588b7710241df45ad81f61c3a2c3c3ff21c5157e02e805902dd1576835884e89ef14bc49844ab8a5e42e427b44a5882a45ca246c45718090fae30291ce876b315420286de871b1a44476929e8703181c10b824486ff189c36643278c0247d490c84bb230d0c1e31281e0860b183484d43018c56402a17fc587071a16f217ec613048d0a1e8bf828709a2134c5d442c5813201cc13792868577))))) (q (q (q (q (ReplayFast.packedGroup 6 0x38fc090849314692ff6150815725c50c7618e80d497e7034c060842d0c5e4aca5ecc6b70cbd2f0e31c86250716161493d4b318c721894598468d8d121a3250dc9fd05e6286a598c6390c024a2a346c68d146b2f742ec8a349413062c289451985ae0b340c7802885ff09045f28242858707b417f844d004a04cc16180371dbe282435d85191d1a195a597c5c11786486a504d22908f9279635d86588dcf19e4254923e8c8718bc1c485c08c731aa452286430bb2175437386a9127a0bbc17b8a090c722792534c18d0051290e8a3841b245d281620d826501a91b9e32185d50d521b9c61b49cf8a4e19f441a836d2161269e08d87dc934b132c26189a690531a9413182650e01190e4148643033a269249dc37722e920a6321819d14d11b9e179893c8c87190c49d46e585424b2c18f8f0f05a5190e373802515f2290c50286e5177a0bcc5bc8643139d1b961c586a5004a1a14293844d09be4b4c98e873b25320db41ae811b023a04d441a882910de4c82321c6e50d120bbc6078b31245e451c15090a70c86106c46b4a058dce2be45ec8a051e9d2a5e2c288d28dcb0bbc3728b3127f62fca502c2a1140a4b2c1728c0f05f21ff2502c14302aa421c5f946e78dce176c3548a0505de24f2545ca0505da2852373c5db14d20c242cf91db0286290c51b9087145a0e2c4ae84d30dce208452446e78d1214bc37386491d6529a62ed86a9127a0bcc50a4a4d8fe64e7a189c31301a9252629884c70dcd24ee5fe85db147518e64368607042e07849a586390c760c2c9a880d487df14a41f749298c7218ec06a49278c7245dc20890628247189c300812306fd1cae1488ec2837f1bf439540798d0a01e2091c1bf024523f647e86ca92370534457490f8aa203522a3c5470d9d1efe5e6816e886b0a8418f90a7264610d2170c15505c1006e00d87be9217006c67b490580364f32481c01b197123f600d8c16850f006c14348f580362cba3eec01b0fb9074600d81d08833006c20c48f380362a5a474c01b14d1047600d811c8e73006c39c474580361d12311c01b0c451cae00d872a8dbf006c36f41e38036078a320c01b0c810a3e00d828e8603006c18048e380363c42004c01b0011237600d893a8063006c01840138036004a46bc01b25cd234e00d93989197006c85748c780362932316c01b0c59231600d8d30917f006c8e248af80364f5a18bc01b062d229600d93ce9127006c479488d803623d2441c01b214921e600d8d848a93006c2a4487580364e9a437c01b276d0c2e00d830a90c3006c910483580364e22214c01b08510a9e00d82a69053006c90b48238036404240fc01b2289207600d8f869033006c87a48118036435a405c01b21f1201e00d8f0c8fd3006c83c47e18036428a37ec01b1f391a2e00d8e9c8d0f006c7d6466980363ada06ac01b01a9198600d8e80806f006c01b44538036114a2a1c627042e048c36544fb8c021f82271c523211507ce00d86950a86138c0f9443982b6249a016c01b26a6052c016903f0cda19ac305862706fe244c108865b08721b2a1f7c0a907de05bc1d784fa8ab714a46bc42098c2602a412241bf84d206fc1048eb48247408c09185c686c303341b08656897b006c30086270cae03348108f490bee3e7c339837e86c3006c350916d1f3e1b2a104c675274233cc81341f3982e3daa0f3c69d22a906de10b92b9018906b600d8cb1129200da0d5c67f02b7006c7dd41238b16362a066c6010cd1032631b914a80e70d8423d4045808a089c0d3809d0dfa0822038c32f1ab901be078920c80d707b499a406581fe04da014cf6f026d006e014801b1da601aa014c1b70035009e19b83548037006c035807300e20cc419782c88037009c411802700de006c341861105de20a40ad934d00c9006e013806f003600a40ec914926d501be17b881e804f009c4378065100e056c405402790de019441a806b035646f401381ad111a21d403791470a564f8c345812280df0334064806e835b21bc03281ab004e056c8de81ad234901be2ad806e835b01ac0d682ef114a1b94344868b117e22bc18a93dc804f1474013415b80d601cc03882a106120b4a013c02710de01948de81aa80eb07cc611402790de009c8cb806b019a032403793fb0ab5009e437883502b6009c0f3881100ea20720f3c02702b621bc41a84d3097a240c38387ed0f82159c43781e6897b21bc41a802702b612f403ac68903ce4f8a037c06b00ea01cc038806e897b20d426981e70ace1fa408a889283cf01ac03a807300e214ac037c1ab0d0e1a9c770832d23dd009e035806f066223f440c80270036047c430888d022a079a037c06b00e601c403782c9065e2184497415b80d6462c0ad886f106a23f40358819099e0cb40d5869f097a1b3c48d852b0ace1eec3c892ff1119056e035886f11060cc41968879035620d426680cd019201d4039806f004e006c014869f097a1b3c0ad852b27c6159c33087bb0fd21e44089846502de0d4441e83a720ce434435e4883a31601aa430c01b005221840e94879a34a21d243bcc730d79079e039806f03ce21dc67781f319e121de0fa81ff1afd21be0ce806a90c3006c01490672381079e039806f1af633b40fc8d7c819713b476940bb8a2e422a035c029003601ac8d5807300de02ec065829303a620f2035c0cb03ce) (ReplayFast.packedGroup 6 0x281a18ec61106391b6e36d89f88c5300cc0118ee70c22055a2cec0f5052d1466171831c890302fc0698442832f018c2d98196850326e42ed8956832f018c0cb8fa52455065e03186830afa065c140802507ce0dbc1af88350d5214643528603149a234c16b848111e6042c19682d28903018c2be86830d5213bc012836f06be180c1d583890902234a28cc063032e0a0435484ef075610bc92986a50afa1a0c1f3836f004a0d7c41a81ed120612ec42b450194561462240d253271e0efc28086bc87cf204c03142818afa1a94012838b231e07b41f3828110450f9e47b859c832f018c003819724a60dee0798442832f102c207921c800f018c00381970d06481a0cbc0630c12001c21d8f511f923af403180070c124a2c21d876f0c5218247a88025032e0352140c6830afe4e0a0eec4cd09862e520abc0251046232c2cc400780c6182434180250576001c1b593e726de19e433989a70901001e15d81570d52018c96380250c82182432381dd102618bc1b784ef0e020b5c1bd8221039e20149b683e721e23d5c7038e311ace07ec12680db0f9a0a04003903b0e910dee409857f0c1241dc9c78f550c6243842fc837b0dcd1c06409835f0afe1824012876f11661c040c987968e03151c99e46e78c5245c231cca1305e627ca318c31d125a4bca317c6a70d0600942bf8813270623cc33f836f271e3d549ae84150bf116ce1b58812857748ac03141f183e24e1c96241dd8576174c2d981dd09a625522d9c4cd12b5021e2c181f1010d16261768a9c87cf07c49c3885e83bb2ecc2e98a2082af018c30491430d4a4bd47d2836f0afa4f6c01286410d061aa40ab82d7218e0f9c52684ef046a07b40ee890326fa042c2aa82531362394a0abc6090b121dbc0c981568a8f238432b44e388da19fa1b8c371102e4e12182c6091a024e1c9ef81d283d74f7c182874503d5137613091b287cf15f43528683004a431c9c181dd0dce44b21aec6a1064a151a135c9a513aa2eaa0cdc2f3255106561ae886080c718e4031843b032a066c2718025060233e2031c6310c72018c0c3c31f0d420dfa0a0c0250e75018e03185b3030e18c4150862f10721c0426e826b0e0e1fb43f787210f821d7c73b83e70ba62fc48ed837b05f2044c195820502810f9e031883909ba16cc380862f0e0e1fb43e08e770c6228dc8ed82f90ffa1fdc1f388469073018c31785b30c62172c2ec8a3d12be1c1c3f287ed1cfe1f0473b8a3923b60be43fb83e710711cee30688070cbd18c60c380630c622a2c2e989a88c63172c2ec8a068b6716cc2e585d9147a134c4af45b38e02134c26e426b96ee174c50a41d7806a008c0eb4187833a18c42cf908d0c72009439d826b11b6061c300889e830f1cec30a80630c62423488a83090542167c9b08187228e0b4c35385b291b7103c21f890a8e7718e485d86310b3e423431c842d087e086c485462f8c5e1cea2d9c8db147a18bc4a485b291b71cec423894909b9227e32f86290cd1137626e8a3a8e0325742e989cc8c63018c31c86310e0218e4012843f03260c02423ca2d0ba62f5a318c3050c6117ae2f58bea907328f43178f370b651cee52485d318151c06031863927be18c618e85d90ba62a3457b462f8b96176452745b38d52172c49944dd8ba62fea249c4df089a48c4969438788aa317a1b6c2bb0ba6172c648895c864f0a4432f40638c72018c219836c82af009433492cf01a9018e1c3836d00c618e4846859f0d4a10b421f88db1072055c19343878c721a9403192190c4a236c9ef882486db1a3431c431d863a0bbc17b89de863b27a417889dc8587283417789fc857f1a9416582cd03de04c48a8411d864a0c8c3cb40638c72189431c806301a6030421692b280c71a9408e831d22ea009431c865d09260b0c15f81ed03de1a141c385b30b6e18c426e836d004a3b6c403889f075a07542378062863b047431c82c303de00940c1879685871a9446d411d8d5218e424982c305ae1a94012831d03de1f8431788470b7a0b347878527023a3cb2317c6a905ae0c742498025070e16cc35286a90c720b0c16b862e8c631a1422988d289070db41d68051090518be34289cf059a0604014431d8d4a1c02161c0250716113426f82d70e7604d4161862f0c6203543cb80ed25f50b0e22684df25320e2c39d8b2f24f60b0c21d831c89bb02f426e48f79f4a0e9a3cbc42d087e0352346c6011285190e28686b90cfd16c69928bb08a33287c2638a2089f70bb454d44938c722fcc2498b310c72190c5e184fb057e3b7c9ba44fb96621aa45e184ef046a190c24986390b620c7401282d7196a146427d81268a331a9428c45b196621aa45e1864303de124c3528639004a10fc2d880d5031e3d1a321c6a511b618e22d8c12703220c8c06a449396621a9431c86a9178613bc249842d0c5e0e24321831d0b79124e51a8639229a2f0c3468b310d5213bc11a86a505ae1aac3f287970c4a236c24982a1057e38fc9354493892610bc47b44938d4a32d431c831d0cfe111401285bd0cba0ddc4058492863b16cc2d883ab24f22e7432e431b86360c7251ac639087e10cc8a68bc30d1a2cc435484ef046a1a9416b86ab0fca1e5c2c292190c4a236c193883917fa28d433e814e946b1a942de837703de32d431c914d0cfe11149b984938c72453434686a5059a)) (q (ReplayFast.packedGroup 6 0x16ea091c62702461b2a22dc6051d090b3e1679340877b055428e845b077a144a2d2c5a70b4a383218ec31d0bfd18ce2e489d68b9f209c18085d2863b0c742e785d5181518c67a18bf689a313444e5462fa5e2143a2f3c5e713b512364e289d688af115c246894b0a5a2fa2316c3c7179518a642986f10e960a0c4908df88c4335546d182251b51183e4f28745066517ae78782c88bb3381c09e8d988b5317642d385a91c95176670085a51c15174e2fc85fb0132056a0f5d13103d517166f08d5f044e37da001c03d0076000a29bcbdb17ea14dc60845b18cc611a21accec51e82044c1ac4245812e024c12245ad85de2c2a263cb8f098e2e2a2ccc0e11e310aee15d8acb098e2b321b8d33106e1160e17a89668ae72ac417b8a7285fb0bcc566420985ea1c72037c2fd00de08222a9c86310ea02c2269c553121d034e06984d289870364261456d8c161caa2b5c261105115460718c188a8303643eb410588e2041214cc263053114ee0368ff08a3f019c491434b80660d2a273c03f0b89138e2028cb6877709441dd44d3818e2232261c047109111fe0bb87ac88d7115439c4459878a1882225c13f0b590fbe201853a822307d408843eb81ce4c421f3c603271d0dc62258b4686df27849754317a0b6154418b419b83364afc954436193260bcc4bf435986a20fba193c32724ee2aea193c2ed22b10c9699389c2863b303c2e58c14853b08e414e4305977a176451342cf97da2eb426889b88597183c1b8401980321da41ac42bb899a130c56c42878d5224f2140caf3099a2b4a133c5c1240a16fc1c8933683cf2f242f541e38b9626d20cbc43f064d06469b1888320b5056694785b082af099c2978bd0828306440c684b4826324b445c8a5314a9018e53182f1154d001e03185b3000d047607f8de8821f1a0c2ca84e2810f238481a86ca800f001c08e8315010e0c7c087411d8576065c00386a100c61a0c08e814102621b3c2a081570c2215ac35e4157a0ee3b9c0e9845f1d4104c615d811d010e078c0a08197000e018c35481e70c22073c0ab862902b2073c012861111d21a84341922f270e13bc31182d3026216547d28fd083cf047404381970576078c0a08007004a41dc77381d3106a06bc0ac86a107d6451a0a0c197000e1a84011806100a63f440a086cf206a15b41d34141832e1aa4277411d83ce001a087c10f023a0bb44f485db154d04764f585db1575043e1799378810f001c0318609058618cc012862d032e0a1c0438061023a050434186a10b2a0094320867f021e18b43678281021637a2140d10d05a5047601286410c120b0c319862d060a0a02043c00700c618241618633021e009431681970d421a0c35491c70cf6160c98681f10502021c192811d1a42197a043c087238d0b0e0128360850f001c087802500c618b430486a9277619ec2c181f125fa0a040438141864a0c7c08e81410c610a0608786a10ede0c548a380d504a7063c169408785ae021a0f1d2e10e0d065e031802507ce0dbc1af8367106a180c0f1415985e6065c2ed85d316fd043e191863522d901ae4e38bb509a626aa003c06302b2001c035810f106e0dac2738e8708a23cf47e8410f800e018c30193d880d7147c4228062800f001c031806b0bb6174c0878bc115fe305439086890ba6176c57f806313a6134408a857f0585078e317922a821f018c301800700d6018c2be85db0b320d440878ad3160e0a1c0f1410f80c6475c2be859900c2001c03585db02b21a0c012835f050e094c1778b1f11a6499435e859f021e1c12129cbe70b320d441298281022a0b0a140c28108fe2762143c02503db475c2be859900c20d7c41a92530c5d078e23f8ade80d7018c2bf800700d61c1c14381e3022a134403181ed0d26180c161c6ab0fce1e442cc835108d507b6031860300c60f9c1b381ed0c5e166a143ca250b9e289a0f6c063004a0a8c150831d11d101ae03186030576018c2be86a502b2001c012914300c20d7c41a806b11e607b425f82870716116409984b8850f094c50f84cb12a9094e26184d1050107b615d806322860184341802506be20d42be81590d5207b416b806b11e60d444698445021e167c1618ed10fce1e4423289ed05de2802035d14306be01842be86a50d0641dc0e98d0100d6463c1c58391072616bc382845f271e14142bc41ed804a018c8a1835f0576018441a86a51f4a15f40038683050e208c16584bf11a607b49be810b04a62554261828085971a9415d806322860184341802506be20d42be82871206208c7d28063228600941af883506a215f43528159000e1a0c46981ed26fa1fcc08581ef059a060c330857304a60eac4b2895512b20a041bb86890a6e3ae2143c02522860d7c030883524a615f435286831a020b2c167862f14d107b62be86a50d0600941c5828703da463a082c105162d1cee9ac89f88e431844549470793ee173c4fc4197832e2862380c61111e5056603185b302b1146606780bd052d04c615e81310051078e4af85cf12c1065e2e78a1682b30aec003819700c60094301881306a20dbc1af8367106a18bc0ac85db0ba630545e0847f17bd05660318007032e204c1b382bb0c0600942bf870102b223cc0f18519271e3f9c2fc415982b241da28cc02500c6204c1af836f106a180c2bf88f303c61462380c6db0b9e) (ReplayFast.packedGroup 6 0x249e0788dfa919703cc70280e71abe3fdc6ff8877118b0e546884877840a214a3dbc0f31c0a035c21183c51abe03a46c78dfa80d301a42eec0e71abd01a60798e051c120fe406b808b0bba3664034817b0f861c2c3c287b708460f041e483c51bfe380c25d84f10a721224437c3931c0d17760798e051c120fe406b80c1017e02e407685dd1a2237ec01d886f01021bcc3c68d8e90df34441028dfa85bf344401d80671bf6022c0798e0507f2035c05f83c50142108c8b58221044a1e144978df7115a00bc8778dcf05be37f2424cd07106f08943cac5f31bed1df637690648e5f12746cc471b8c0e091c7e580a50ef91b960c793b485a320d416844298dca21220edc6130852076c2a945b18b261e542d846e5838e2cd41778b008267113409989708bd31324462459f8a12362a2c3c339078e161c98b809e8adb1314260897a8a071c6c57d43b7811e40721a6c64908490c26278855484372e8c5d2924d174d071e846834d0bea4d540e3830903aa180410d82a1277a167c8e1814d11ae244c00381c5220e058443b434d838e0a849de859f029a0d340cc8300869b071c300859f0bee19b40b086bc86134d541f381c7211a17cc9aa834d2272167c2818309018215b41df4309838e44e42cf850326aa0d3415093bd06120edc068872f077d0ede2bf83b70619071e2f491c30dca1a0c52241c5838a071a372c5e923861b943018a448dcb21bc35e45eb86120a842f586e48bd31614352886f211a086c15093bd0b3e05fc41b86bd0bd216f41c488d6906f20dc2cf817f05424ef435b9063033224a241bc6a5211a086c15093bd0b3e17b40cc817f124e03520e2c837038a4b0c532486f82c2167a41bca47038a2a42339c4cf11d107ce29181f285ab0b5426845e78d0618248cf885b0ab6204c4a186e68a8b189c41b435d8a8a0d745d480d4861b0264304814f24b20c341df80c101a2232a001c0031e31048e339867b02464c12266c4cd0bcd0c36304830c8d2721bc09b414f902648ac030840922e2252c0a781ac8c6b1a4c5c9414f8c12102440991712456252c21f89530cea02642bf81b1029e18d24a9c8132456018434180990afe190421f86090cfe240c0d781b123e2060431a412588060492086c67f1d42043446e494b90260f5c89c451584de46cc158851487a701b404883fd1e49079e1e981e717b9151e2a383a6929310b4465494383aa06c49848812925b180432c4687861e1a1a3f3c4c10a620e323f2c92d265a22c227ac7e70fca1e8c73f84f49267036c5e7412581be0492496c3f507861faa46ac2dd219d18c638a876b091e100c46a91ec8abf08f42af43d383ce18c21e8c3d107a5248e0c1818523c52486822808691e723cc0b747298e52033c48b491ba2c60efa48bc0f10535243e033806d1a451fce35083150fe6451a317c51d0c5d072e0e5896e90af19d442b48f79c02100c70448f58a5e3b2476248e991d239da479c17f0e5123a67638ec4854b1a9c15248db9c9220ca469c3511025232e30083010cad23168878f4489571124255479390c602c41a883af0f25227e13e827714c522364a9835312a90a9615293c690c34dfc977485f9e1e18ba42bc6790cfa2932099c13311e91c6e58285c916010bc638d8a6505e22aa238dc2f70e3521265c082f31601211e5c282f31609211657a917d15a9208e5d38353178d182e150831f212d0ede305863506020eda263cfe912f613e44ba41dd83ba131a3fbc92921a9174e2e985fd082a004a3bec21503591b2e18086ca8dcb0c2491a4195832a2312053c529014e48da1b4c93d05ee205a0edc529014e0da20dac1db036206d201bcea1006d1aa67a58852835b14748ec81ac899b13344d7468790462fe21dbc5f704360eda313c035248d0c2e9a5830a8b1f1aa42c7893c89eb47443fb84f48a2314c427c446986a611a2228c4f10975054e536815280e7114403942bf854a0afa26ec17714dd0c6635086e480e3098c03841ad8a2206b2169c6910ef90a4615188e883d3037c0f4400fa7fe003a091c4dd05a5033625e80cd0c4e180414682890522195c47183190d9a3bb433b866b0d0e153c75681229073181c8a483812486024c05288230616302433d815b02a2358a41bc0c518120efa414c6850a4e41fa411c217036e0b9c84e84151235205e40b85d5267d205e4f185db151d144604a80990a21006e2e3801a8143037405047fd85da2ab23fbc615122d1b9e2bf86030bfa1b9c3a645eb8d4e17aa3f9d3771bd20b22311d22f06ba067c39c44d1862a1a84311415382a62972266c4cd09a11fbe88a93008a2f145c28747ed817a4c1a3ebc42907551f3679e83aa8d571aac54347ad8c123f223cbd40f0e71090e77c8fa30485171e05e92d8876f0edc06a4543842e171c2a1476f952a175c548475f965a2c842608b248abf157c94447398c7e18f406a473794522efc2eb8bc4853b016414e472b8c02445a390cb991726133c4d0471d94162ce42eb8b328e0f18dc2c2838908261cdc92d46938d262e62382d27f177d1b2e3cb90928d5725ac4b684cb150914062808a4114661304514469389822e5a2ddc4310b751a265db8353173117fe9a28756824712f409185ff0b8f19cc2e34663977e133c5ff45fb8bf217ec2c583be8bd717ac1724635860217e22ffc6010c4e033432b93ad006a))) (q (q (ReplayFast.packedGroup 6 0x3be46af4011802201a205ecf4b20ad02e608484a110b902861e4931b1fed00a61cd8e0080230044050867b0cee030405e8c8701da34440728dff017200a46cc85d9027242642b78d8108ee02fe8ca84ee817303946ff80b9018202fc40c8dfb017a1fa46af80ed1a2203cc70280e7078a380c19f87d9014202fc05c8221045208946f08df703660184153821e81cf21a437586f704e5039606080bf017a1fa46af80ed1a2203cc7029031017a02fc06087e91abe03b468880b9103237ec00880a10cf619dc33e8c87005236642ec81390ade36042e3810301ca088411482251bc237dc0d987dd077a087a072c0f31c0a0f2410540d78456381a008c0f31c0a12140088dff01ae03b468893d10dd21dac38a86a31c0212b46cc80e70fb637f46e793e50259035e0768485002237fc0798e051a22035c70086a30eda1bdc06080bd017e1fa46af83c904e5035e24c84ad0bb1004624280f31c0a004405a80b307ee38041c984ad1c0e36641ca80a10cf619dc33e80f31c0a035c06080bd017e02e46438d110fd220646af8dfb24ae00ec327823f1c2203f411082251b9e06f46fb4011890a02840798e05017a00440728e07093212747008d99021a0e846888f731d4615bc3ed8dcf05ba23540cc854b272104361d080a11a2204e46c081030c89039600880a1097e0394688810d05821762072c4bf014219dc33e80e5072a12e2086c0111a22039e24280a1018202f405f87e91abe21a4374871501ca36643ed8dcf05ba23540cc854b24e9039616080a080231214050867b0cee19f40798e05018202fc05c8c871bfa039c6af80ed103234446fd824f0022381c072817502f2373c6cc84ad1c0208ac43486e90ed6203c42783351c06167c08683c102f508ae09f812d82ba3602072cd11007637ec04580d7040a22aa008cdfd0172030405f88191bf6093c0738d5f01da344401d80670116121405080d7093212747008d9902f2004438588ab02721dd44978d81109e06cc08188dd1c0502862ee80ed1a220394703806901e6381405e80a11bfe04b42ec813f2402360470084ad00c904b60508dff025a02e40608069017e20646fd80ed1a2203cc70288691a0e1ba437982250ec21e346fb8f6d1c1617cc46c8e02814304b405c80c100d202fc40c8dfb01da34440798e05045621a468386f3044a1e346fb8f6d1c1617cc05083f51c0508ae09680b9018201a405f881901da34440728e0701e6381405e8c870bb204fc6c0806501fe12bc25383430fba05ea096c0b9018201a405f88191bf603b468880f31c0a0f041e283c91c0637fc19f9199025a08ac3ec412d81da34440728e070172321c2ec813f1b02017c09680ff02b504b605e80b900be03fc34940ef990e1af2074c3951c0103960798e0501ae039470080e71abe04b40778dfb04ea37fc1e480470c9e1c3c3c386f701d109d61d0812d81ce357c0798e0501ca38041fb8069018202fc05c8d11103237ec09680a084e700ec074417b9bf637843db8f4b228104b605c80c100d202fc07388191bf634446af8551078201a40738d5f01e638141e28e03079237fc19f859f1b9e33cc05c80c1017e039470088191bf60fdc036852b0f1204b4210817b21321cac92b919514621d6c528417b990e126c24e867f1b3217bc0b991691c1504b60798e0501ca38041fb8d8e81d3035c04f40e580d203cc7028393093237fc0bd8d5f01ca03a468892571bf6419432786f1025a1ec47018e490b46001c2f1417b82f6249a0d6c3fb069905ee03483931bfe03cc70283c9190e030424c82730c9e0e6c6889257014215bc74d812d07f6380c7058e490a0a16ba034c0f31c0a030405e80bf1c120fe407687e901e234446af8dfb00d202860798e0501ae21dc32790da80d301a40508e01017a02fc06080f31c0a38243f48d5f0ac6381c1e483931bfd028605e80bf018203cc7028e090fd2357c0768d11007603c46fd80a11c0609d41e08421079205ec6ff8e0b22e209440d682051c2106b670283c91bfe37ec11482251bc237dc03081b1035909d60508e03017a02fc06080f31c0a1fa46af808b01da344403380f11bf60fe413a82251bee17cc70582510c9a0eec3fc85351fc21e2a13ac0bd017e03043f48d5f01da34440788dfb04171f442a886f8814303cc70280f11bf602f405f80c10fd2357c0768d1107f20cec1e280a119fe1be437a8f210ec2213c29683b0814303cc70283c501ae0ecc3bd87610dda1e144298279084901a60798e051c120fe40348e0101ce357c07680f11a2237ec01d820b1c060f1416f80a104ea45aa105c0ed1a2203c46fd82c701e638141fc80d702f6108c3c386f7106e1f420bdc0f11bf603b4688808b00da03cc70283f901ae030405e80b9190e0f041e485f30bde37fc6fb833f22e2092c0bd87411e161d0c376870322ca1edc0bb8d9900c2373c083869282f70894125806d041643140d18de111ba1544499817702f6373c0838d988aa31bb443b42c79c16249c045806d01e638141fc80d70182321c13982510aa21e243c387850dda1bdc3e1802f115a03b43db817b1bfa373c68882df1b3200ec7018107013e0f041e48f0f1bfe0b1c9ae8ea111b91ede688892f1bce37823cac5f31c1501a670480690f6e380c493825104961e5470547b781e638141fc87b70f121e1c37686f71196) (ReplayFast.packedGroup 6 0x381c09f8d8121821a9c07f81810032357c06c80171c0a004482a815d1bfa26fc6e780d3103a0dec6fb900f008a43846f0404fa03e37ea024c0191abe00cc688803b002e38140088397073a00940248647085a013c32980131bf6495c6fe824f1c22088411282291bee250c6f0404f8c8e37fc70080191abe00cc688803b01b2382c2d4840518aa1db43b987750dee1ed4379809d10ee214c1108dfb116e40f44a18dfd04b21872024c0171c0a0e746ff83971c020cdc01285770032357c0198d1101b2022c0088c87009e21dc4298dfb116e1ca403880490256064c6fe8dcf04b200c40ae81611c1636041da813902fa36640968e08809f00646af80331a2200ec06c80171c0a004437486eb0ed61bdc861809f1c160f0420784428093009470080191abe00cc68880d90116005c7028c870e5201c40c98dfd006205d470585a904ba33a2019c0171c0a0e8c00b8e05006615c47048e07073e37fc1cc8e01107e1db43708f3d1f4a36040248de0806700cc79e8d808067381c00b8e05073e37fc00881130276118c6cc81811f52340c01985290a3a05846e7804f1c0602644718409090219a4307404f9c0e00646af83c7171a28bc27987211c123a7c3584033802e38141cf81131c0e04ec6cc8fa91bfe00646af904b02de041c78784d10bd612143df84f108aa0e6489f8e0110ce18b47014019802e381400c83e302d603ba00cc16b02ce360400c8d110272366409f8e070066005c7028be1025a38241cb81810126013c018832f053a382c36885a9240a37f445b8f96809f005c70281671b020064688813f1c0e0e5c700839d1bfe0cdc0b581391b3200cc5f0812d11ee057c6e781b3030200f404680fb012637ec92b80df0a3e22ac8368249114a16a200cc03302be373c04681671b0203ec0b580171c0a0044027839f255e0e8c1cc8dff1a06381c7008463027601b419b8d9900323cb46fd81eb088601ac207864b1c1500ce0b38d81002e38142bb8e07027e3be46884017806638041fb806d002e00440b3815f02d636046e780b91a2204e409f8d991c0e060407381a1036604346e6412d83023d7424e810b0fe604b20d9c011030206840bb81751c1237f47ae849d062a042c096c85f0aa904361948d1101c2321c35e805b00223dfc1f28de1222208ec11b8dfb125e3bac6fb40e7802e059c6c080b91a2204fc70380e102be373c0b580331c020fdc0368011190e15bc70486bd02ee039c6ff805b1efe0f9411d80ab0f6e37ec11b86ed179e37da073c01702be373c0b38d810172344409f8e070ade38240bb8561027236640c0803d006603ec0468e0101ce043470184f30fc9043600b816b190e1af405c8d1101c2059c6c0815f1b9e03ec0198e0107ee01b41ee85ed0abe37dc497904100e237f2073c33701c20fdc04088ab22d6147c3798249078641b43c687e91c06109c20a86191c1502e677c801680ab380442783831c0612942d44033802e3be400b803302ce3602019cd1100aa37fc0708139027e366470384a110ba3c3c0198dcf017240d472488e11c12380c70584f3078622c499681ac8173344409c8d99027e381c25080b910ba001c6438857002e024c20e801107120afc2d7880b1c16197492b86490f4e294202ac01702ce360409f886e803b004421b4017802e043464380710591005e02a801d002e344200ec181026e007c0734017802e380402a90c11b02357c0868181026e00ac07e80430022001c00e8e0302f616a42e084290d6a4154430401d878a116400e85d100a1005e02a90c11b02005c6ff83931c0e04fc4624055821a321c03880251abe005c6ff810d025a360402182a5090a060479582a303660cf405c82d11c0e015409f8d10836700940088e0127d2380c43a88dd00aa22dc68890e70b5205ee13284151f5505e6688803b090a0cfc19e8e0327d23802096c0171bfe017c152810d190e009409680350206065458b412d80be01c4168410d9abe004400b8dff086e344401d8dfb021a37844978fb11e96377a086cd5f0022005c6ff84371a2200ec6fd80dd00c221dc37586f70a8202746fb82211ea9040e07f864480d701ac74a848c812f01ac246405181ba240404f401d8076377c37586f701ba027a00bcd5f07920d4420e8c87002e007404b807100a1025e07e8d1100ce0f2406e8c8700e2025c11090570dfe1e343f584250ac2191c39482850442415c37a8dfd01fa321c0c988af0206096412e82311c161af48478879082a05846c08e091c063ecc6e741039bfa037404580110f8600bc0bc81751c1236646e78413020e3c3c2a48f2b05422f3204bcc8700e237f407e8d1100ce0f2406e808b00223fdc37a86ff0ec21e342128647052e1464124825f0f8600bc0bc81751c1223646cc8dcf1c06041c12d40519bfa025404b809925ba373c6fb83e905b6227200ec0171a2237ec6af801d07921be43bd87890fa21fe41128e0b1bee17cc29e8e02803b37ec2a88d10802f357c1e4804701ce007400f805300a237846c08591020637ec6039141039a1be400b844e82070f240238103021a38043b3839b06b6118c703410d8df23fda081c3c9008e0ddc19b81bb06ae16a43b188790ed63824351848f090a21746cc40fd87f60fe470588791c11039e0088e9680333e8c87d8de11bee01342c881a7003103961e4870880d3)) (q (ReplayFast.packedGroup 6 0x366424580271c0601de05c884f1abe1dc475181630219009e6888e011c0e3664245802700220cfc20483750886053c74a80d7028208d2032c0191101011600c80651bfe017c41780251b32011403b87cc8207106c06a40779c0a01946ff8103008a381c08e80771c12006420b811b090a4dd47498234823b005c1fd83f707ea107c07e8e0b1c02380c6fd83951a222124019410380ee38240328dff1c0a006400888811b32040c1fd83f707ea382c7008e03072a026414780fd1bf6495c327862b147d040e03b8e0900ca37fc0228e07002e040c242848b1c020cf420b9035130e4dd2081c11b1c02040c0b98084823701dc704818500ca37fc702801700220e5420b8d11004a038406a824922020212081c0451c0e381400b800101ce1ba479e85991a21039e3b5871506fa00540944077803201dc6cc80ff00ca039a03bce05008a381c08d8d11020601da08dc0451c0e12240908e050ac614ac0328dff002e0e5425a89b280ef122400b80768207005c38a86e3010b05746e7407781c20fe42b186e90f0a1e6c04284270bb61362032c049008a0d4403b83ac801f344400b80110dda21a40428d5f24ae22dc7bf800e808b38140228dff07420e4c7028d1101c2380400b816702ba357c6e7803b10d21ba437587230dee027c87283c11c06191408180f71b3205cc3188147234e3822022c04500933cf46884045802e059c8188d5e804f005c1f083cf1abe02e4701401d8fb6366200cc025004e381c0228e05002e0044024812d06d6007408d8395023a00641c480650ac638240c281a126ea1a744824065800e272200cce07002e1d5c2ff801901a2382403284891b31047674986b3025617fc46d411b804e381c0228e05002e380408d8997136610844dc8e9523f2006208dc4870916382408e8d98803b009c88c8045009204b41b5805f004a381400b811b032a00741d592fb02c2063c70183c50065063e88c8025002212ec1c3846b02b6086452286010b9d00760138045009200740964161933626842e5899c825b381c70280171bfe427c1d284bb1c060f0c4cc85631c12061420b88890aad012601280271c0e011400b85251dba403c1b282cb090619d42298dff075a1ac443186ab009237847d181b11bf637dc11280328093164419281ca804f01147028461002211dc2378dff09be01241e080271ece3442039c07324c62742039c5cb0c65009e00b8c8701c201049e886eb0de61b843c6802706aa0d6c70083350672380c04c8e49035a16447058de120a216d43ee4049809211dc6ff80451c0a005c26f812d132d012623b8dff008a38142308017090a01cc700833702c2063c688804100924f420c7c0111ecd058623b8dff025b0f24019407389d611dc6ff846f08c2005c643839b1a22038402093d1004a1bac37986e10f1a01cc1e483c31abe380c02b8345152e3922039c01713420d6c0d685cb0baa382c4ce8625133d013e9e883c3067201268dd86ea808b01240278e0302c201cc84f8045025905866ff833908c2005c24292d302da357c02383c706aa1d8c3b4876b0de6213c4348e0107323442096ce0702563a4c00b8011102612f444b8443003210342058e09090e3802039c049009e11bc23a84df09d601cc40984bd112e2912039c12b00e620ca027c0450022321c2048443009e381c23a908a8257005c2aa89b11c11013e0228049097e427c25d84bf1e7a0ea2024c045002211dc1c88e071c0201242ac84090886180402780d7019e061448585aa81af191c0128e010022035418082491c1616a420293f8809f009400884850916121c6cc8e09031e4ed418082c280930e7c688804500220e4470084771c0e11e42388e03009238242068443097a013c242855500e728249da404f802e321c42787750de624540274049802e121c05c8032808b01140248e0101ae102c0398525002211ec33c844d071e099c012879d1f7e26fa086c7db1b9d0126022804901af0f7c82640d3891602e69fb88688093381c00b8dff08f6427c2268d8902ba43047048dcf1b3212245ea883e808b0f042308017074611dc6888dff00820e5c70080270ed21bcc434803382ce357a00cc9b703c626ea00bc0331a220124703813f1b0205740228dfb0066344402485d90302005c70280d30856004405c88111bee092c2b88e090ac2381c09f8d812182121400c8d5f01b2019c6e7853f09ba380c1a585ba8173005c70280d30ae238242188561008a37ec0198d1100921764703813f1b02430424280191abe03640338dfd137e270412780b881a7321c00880171c0a00646af80331a2201242ec81811c0e04fc6c080451bf6035c86086a701fe06840ae83291b9e04346fe89bf11f2034c6fb837b117e403c70590e11bc224bc10e410d806634440248e07027e360400885d9030205746e781690342430407f80191abe00ec06c80171c0a0c4418a88e31f6a380c7478e090926161c073cb171bfd035e06c8647087610b40d0816906521af419992570ca220443144045806634440248e07027e360400b8e05190e011432a908e808b00cc68880490bb2060400b8e050022321c02284310856207403880171c0a15c470485610066344402485d91c0e04fc6c090c1090a00646af80d900ce37f44df89c104b202e606b85170976373c26e8e02808b00cc68880490bb2) (ReplayFast.packedGroup 6 0x16540358dfb013f08947aa8df680d7180c00893ca80a3088404d801102524d1c2e24029802a0e5470280150052381c07280191b02010c00b8e0100a20f0403581190e1a1c4c391879f013e3824243856309a9027e19f80191b02167c8cc8dcf09e245bc0ba80b71bf901ae702802f0052039400a833f00a20f04230806b04e2027c3278dfb1f4648aa04fce051c020fdc06e80191b02010c00b84270f123fd43c3406b88c2381c2b0842100d501467028e0107ee00a470380e501ba00646c08043002e004404f80510df21bfc79087110f1a04642118563098238241c1828f0c9e16a41328dfa81cb00a470280dd0032360402180171c060f1404f86f90e22046400a8017003236040218e051c0e380c1e2801d1a22037404f86ff0f1a0fd421184c127d203a2014c0291a22381406e80191b02010c04d8017000604343ec4029874200567028dff002e40c468880191b02010c00a8e0700523fdc37c87671e420f2408d8337070a17241ab40159fee1be438880dd08c63f9400a80e4805f381406e80191b02010c00b802f1c0e05046ff84631fee039437c801503c905063238e050032360402181411c060f141fa8050828305040178e070c8e381400c8d810086005c0a28e090ac60fe44de88c4828b050419e88c50267026400c8d810086005c434801d078212ec2cf8132828300bc3238e0501ba00646c080430136005c70083f700a20f041e28e0301320cfc0a083d70b3e33cc8cc8dcf08fa13c40a28d11004e000a0a2c33f016e0c3413841419c0a38041fb8e070c8e005c0088e090ac626f421b8d1082370fdc0a0402f805e00a43238e050032360402183f7023637fc0a0c3c900a1046e1d0802f8c8e381406e80191b02010c00b8d11206237fc434801d0dd21bcc1e083c50f1a380c04c802f072638041fb84270ac2046c7048441233204ce6e784f1004d046e00b86311b322174083811a825b00646c08017090a1284a048d98825334446f080171bf624bc99c405582520e4c02a41298032479c00883d9067e444402d83750c2204a428e8bbb0afe1d347ab859a825300441ec911100b60cfc1ba861101dd0156700805b07b20044888833f090a00646c0801707420e7426f8d111c0a0dd401e80e107ee073c78c800f00121ba43c480f70ed604a402a8d99093a4762017c33f090a026400b801101160e4c1d0839d1c0234444878e0501c221a41fb800f0dd21e243b5837d070600542d48129082a366424e8e091f56004c124802f1bf904a600b8f731d460fdc04c80191b0200443ed93e523da373c6fe8e09051e167c34582630782382c7cc8dfa804f00646c080fb0dd21bac39186f7004e051a08ec0191b02373c68880d9007a019c07d808d002e00446ff9031089638147038409072e15dc2218e01066e1f6443486e90dd61dac39186d50dee430c0d180271c1605142f782d9040e22cc10f8df6804f00440bb81751c1237f4209881f1016009a08dc3c91bfe037400c8d811b9e03ec0218017002210dc68887d91e3204363758ef1206d036e2788558814310242b080990032360400880430aee05fc4858249014202b40be8dfd04d2004c4058df71bf6089404e8df71c0e006437c86f51e423cc441f8dff067e15641e7883b0e9a431467a8de08143381c04584090132006400880a101b2036c6888dfb006220744058e0b1bfa1b041f78dff067e15641e7883b0e9a09c2050c487080601b47928ab51e4213c441f85591bfd02162b0807b0aee381a03dc0191b0203ec2018017090e11fc27885591bfe01de41f87a51fc901969ab92c080bf009400884271b1e19246fd807b1c1500ce2b5800724ae258a00cc0190065015e1cf8d1080930e7470340279bee15046fd40199e7a344401d80271bfe017c00c801702ba373c0248d9901fe4304242853f00ae38140bc801d07820f142708e0301324664099811e80af03640338561002e15c42ac8e091c0602e426e84f31c02092440a840b0fc101260238d11002e1ba44344047802e3e82013c02701b20122013c0190ac2009c703804707460e6c7028e0107ee0282023c0171a2240c42bb8e04808b1bb443440278022009c6cc815d008a12fc0238019002e007481884c30782381470184090ae24304353935d0a7e12ec25940458f9e3442013c027091238240ae8dcf003206740238017008a027c37a8723243e437a022c3c90ae23812013c019008e005c02287710df6009c04f8e0107820f1c70184bb09e205746e781730371011600b8084804f221c41f8e050ae2382200ccc87008a01941e88018803b21a406c902c8033011403284090022110c02b8d5f004e37fc00c8017190e05740b480771e7a102400884431d2a381c643901f1b9e005c68883a924ae21a425d85010dd212143c084ad0e2a007203bd01f074642dc92b8076817f0aec4224057808a0194204805680ef22344ae4065804e37fc00880650f9e34440208e03002e059c6af886901b20f1c816405780ae43440b680ee80cb3664701807700ca381a03bc045002e0e8c1cb8d111c0201dc02283971c020064242848f1c12103405f937480cb019424284bf00323a5411a40659b32380c022801700ca0e64700884f0ee2021675187db010901967018d11004e37fc00b84c30065009e0228019002e017c1ce839f0722381c6888e0100ca)))) (q (q (q (ReplayFast.packedGroup 6 0xe7c688803d01be01242458f1901ce1ba2019c05b10b23e32000c3c10032360407c80031c06380419d806d0122005c00883c50786357c6ff911102be373c0b9803301c2038c6888dfb074208bc11c8e071bee37842458001034e1b72019c1730032360407c8e010006380c01987170e321c941e98147049213cc70481850fd2106c705825104ae37ec1178df6806705cc00c8d811c02005c9d1848b1c0e0e84688803d1e32011c374402f81f6373a013c0250022193c3248dfb140a382a00ac6e900131d841d94003803236040048dff0096005400b80110006357c017840907aa15dc1cb84431c020e8c0368d11004e033c12480511c1648142d48c55080a040483080ad0065014604c83008067344400b8f210eea3c9437980df010637ec14e88b6804f00540178409072e38040048dff013200646c0801700220a3c4498fab1c1223dc6e78d99091e03ec01391ec805f00246ff8099002e0044702802f1a22019c07093d10dd20154700841100660354147890b030638246e78dfd07f222b412e879504b100ce008801701323814028802f00aa38042088e49006636640048dff1a224f44378874b0dda0384033824900be37ec92b864f05060bd4364405f819e004407e8263103a37f43698df680673eac426803280ab005c0048dff005e34449e886f30f1a1ba43b586ed01c2019c02880031abe0054008838500aa366442e8f0f0302007c6e7808d00be05dc0ba8e091bfa104c14783232131017e1fb809900223c9412480d5082a382c1db861904a237dc3878dfb078243ea02ac3f7002a01440078017001237fc0178d1127a21ba438a86ed01c2019c00891ed1c1215bc220828f1b9e092404681731e49003e00c800f1b0101460048dff002e014437493d1005e3442028c485001237fc00a876b0e2a1a8c7008499025a3822017c06900070054001801d8746002a001c01d013600246ff8015002e344406c8003093238240968ea3025d000e6888485001237fc00a80191b02005c70080030dd21dac38a900d016623dc9d1872e803b006400a80091b0200bc00583a31a2237fc0258099002e00743ec83c104420472017c0091bfe005400c8d81002e3c3c6cc80f904da3824005802f1c0223dc014402f872e0052014d1ed091e009e38f8775201900260048d5f00160e7400a4009867e005400c8d81002e01541ec805b004e344401e839d1c0a038478c86eb1de200241ba84610232003e07c80fb1b323c3c6e7400980220f6488881cf0012003c8b9851d005d003e0148015073a381401380550726380468880e1001e1f4c1fb8413082a38248ec8e0b0b52170432481570c3500be00883d900d64442014c01500b600441ec9111067e148c03240278742005600a8029004e0e546ff4027802a00bc6e7805f1c1200646c080fb004e357c70380171fca1c3438a88431dca3662014c05f1c12381c700848711ee005400c8d81005e373c07d80271abe005c03b8dff00aa0f641cf8e050ac611fc2788bbb0b5217044db401580be38240178dcf004e357c70383af0022321c688801500a2037c7028dfb08120f540148e0102d601ec80f93ee80bf017c0138d5f07ba0f6c077405f882600646c0802f1b9e03ec0138d5f1c0e005c008805f1bfe01f405592af004634447f2844b077e1c3405684f11ff101f60138d5f02d601ae643907e80bf009c6af8011190e44441eb907e80a334440708014805f009c0af8d5e804f381c04c80191b02005c0288d1101b221a40178dcf0896009c00580db1bfd00be0288d11002e381c02f8e0110d21bbc3b286eb0dc21ba43b583af005e382400c8d810a12002c2ac8d891bfe121423183372446135c2e58ce680bf0ebc028802f1c1234441a2813280a3381c00c8d81002e002c1cf8dff08c63a546818043800e26b2017cd1101b20052014ce07003236041ea84bb10760e441cc8dff1026344423180df1bf60a746f088b70b22288a00ace03002a34447038e050032360400b803d1e321ba438a88431b320604379878d0ac60fe402f83aa802b14ac70380191b02344401e80170022102400a802908863c6437486ef0ed61c543bb87651086366401783911c0223dc24380d7070605c40c685a900fe37f42f98258805f102400884431c0e00646c08dff216e118c41f8e01097620ec3238099002e00447d582490c56382c203861d0b463924242836d09ad00a664383d0802b00646c08d11007a005c00a83c107aa00746af40158ac2381c00c8d811a2200f400b801500fa1ba437787150f561d944218d99005237fc231800709b500a62b08e071a221564278852b013200646c0803d002e00441c88e0111ee121c27185391c1605f47df8dfc802b344400a9257116e0e4414e8e011abe02840428dce802b158470380191b0200f400b8dff17c6118c78c86ef0eca136c21d88130bb60c12005c017002a014403080b71a22002c6fd92572422088404f400b816e01ac1108d11002a014403080191b0200a407d8dcf012a03e46cc800b01ee00bc70280dd0086005c008801d10d20f041e286ed1c060cfc43a859f036238246fb83f902f60a647058dfd02fa0eda05bc01500a2018474c4051802a36c4017805100d7344400b87d8805300646c08043002e00540148d1110d21bac778811908c21f64110801d078200bc02880611b92) (ReplayFast.packedGroup 6 0x4542678eca8257470c4478829022d04a68e1892a8237470c08d411d85de225208dc88f0112046c1de815505ee219410b88391ac61fd402c82a6823704344474119911e045e17b8864821b0bbc45d41038326235a080c311062500d601a81d881fb3d6c1234035806a181c2c6821501f103ee92781d881f317e456885fc815b16041a74003815a1a7c46380030c7e134a077cc510d7903a60c2810281cf06bc5f240e58d021a5449040e3804e028617780a081c3165c0ea40dd83920d4c156874f0ea21f242d840db99ea3f4206bcef91faa091a069d05f21c102ee26482d280371a84965831f25924a0c0c5801b0d9901ce03989d3139a175421440b992463c7205bc9231d4d02b606080c70c7a000a050c0a1238623ba055c6971f824864401868d072e461a050c0071315027e26090828137009c177894f05e6071c4a8402f805e2c12042c18911a9020e15887ee80ff3244331407d89da3a4a03dc73b038e1b6a03bc06d05de0192036c06d238601dc577807b15e6175c4f940198f221e8c00c407b80d601ec578830724e101ee035887d000e2bd434d89f30ba217345798aef0053190401481d1003e073c75d868110b615fc4098903073a1b9c116908080531ab401486ae80ef01ac402927080d701ac53b406d800e2bd2035c1c702a501960038b2d1542470c032402986ce494c219802880d32a84032c2f31625018e06c90d91801017e32982650b39015e39c843880a30bcc013c051004d013e34a9290804f017c4c1804f00ae4cbc013405f809e13ac02f402792ee25ec35f89791fd215b42238063004e25f4032805508c901961a98975252e18541c6402792f21824013929280c725fc03180650bae2532032d2c712f9018e4bb89790ada1afc4bd8975098e1eec3c8927d1d5e234c4be405f800e1d1c4c04057800e1ab44c0405180a225cc2c1860b11dd01563c8860125250146027880905a9013e00389808097012c1ff84071ccd012e73284011ce101269d4859a808f4a3432b40458d06116c3d6857f0c121a0c022928b238e02ec5dd4045a45618242bf85fd045a0f9a021c1c518e500ce49481e0805f010c19382870c061a0c9a6802f15e600cc569888b245e451c18a8a430c7e14ac46b875926c62b7a019c04300c62c1c1438683269e00ca021c287100a071c53e4033850e15fc301804315d200bc5698af3050200cc76840438a3a0f2c1434033889213d2017c58f0b662be2014d0811f4618248e3930f0692151a013c79111a63aba00ec4eb19e900662248358802f4cec2814015802a0bf45a54015a62a2a0c9aa8b1c80231474170400f86d229fa005c76f13cd000e18b8fcc8003003c1e080111bfe00041c88e050006380c1e28d5f067a016c00b800b1a2200646c0803d01c23c643758ef102be373c07d811908c20fac1ba400f802e002c68880191b0200f400080111bfe0e4470280e11e321bcc3c680031c060fd40078e07084610942b18e09030a009a008c00f1c0e00646c0800b1a2200f400080031c06005c643833908c6013c702840b09ce378400886eb10d2020c6af925700b23e3414e8fb921a1004600c8d81001e381c2318017001634440018e03067200f43708ef106aa0f1c6af815f005e3f92007c00b1a2200040018e03002e0e5c1c98e0500aa37fa005c001072a0074703800b1c0a000c70180191b0237fc02583390786118c1aa80470ec5002e1cc80018032360400b800f0002002c1cf8dff0746381c681846313464464021400b9a2200646c0803d0002003c0018e031c020cec0368091002e321c05c884f0bbe357c3ba8ef102be1bcc6e78083232603ec06f86d9022e37ec0e18f8d1bc2016442c40018016357c7028001002a038400840158006380c0078e01109e1dd4379800b1abe000400c8d81002e464c008cee51a21003e24280010302000c70180191b02005c00a8d11007a00a442e800f1e1e042c6e780110ade15dc7048e0502ee13cc07088a88023004402281a08053380470384871c12005424280010302321c01480331e1e215c022c7f30c5e04aa019c0010302004400a8e011c0e121c70481a1005315c41d54015890a228c000ce011b320054000848b1c0e007677c801d1abd000600080031c06380442780031c060cec1fe8cfd0ed900566cc8e010006380c00c8d81002e344401e80150092213a00ac0291a2200046cc8e01090a123c2458e091c0e00646c0803d0006380c700833b07fa005c0198e0501c2005478c40339c02000c70180171b1200cc27883e111da357c022877a805300646c08d11007a00046cc80f90006380c700833b07fa005c6ff802900a2382424280571c0a362427888ed0ef63c843768767205e020c2e6835680af000c701801700ab4f4437480478ec22362019c56f030a38040018e03002210346c493b5088613c447680250ef6220c79085a9205d000600c8d811b3203e40018e031c020ff400b80110782000470280331bfe0f1c6af80471a2200a47048185081a15c42218051090a12f49da405180964034024c7710eea3a8c37981df2745011e00c8d8101f2000c70183fd002e057c1d18dcf1c0e05cc2458fe501ce1c32019cd990002381470080331abe015c0018e03002e0e740698e06806736640008e050006380c70083fd0032360400b8c8702be373c0b980331bf6)) (q (ReplayFast.packedGroup 6 0x31c2006c83118a1000e11082f50122000c006805f07fe100c110804b00460e5c2f9801f192a328401b8223023a31e200fc40307fe012c011839700560acc2f985ef057a007c68f885c803f088400f8109021601a433f8037988232541128ca0805717cc71782211c3a1cb4111811d1bd9008e01183971c85008e1cb8e33004600ac07b81090216041c6ec82bd199a088433f85f11c4608946b580eb1f1e3efc72e8e5720321df43934023872e38cc011885d072e38cc6668497094601fc7118225044635ac6f8809300b200da03fc397199a17c409a814880470e5c42e84970946008c71185f1073a0d3a011c023199a088411282231ad637c47c780ad1fb5012e1ff804b1c7201fc057c181117d01fe11090011c5208941118d6f1bea016492286050369012e05782210096329c10285f319321cf41128c7f023a311a025c5f308060ffc08b83f30a5602cc71085ef0be602640798181009624a418084bb068e110c03f8516816717bc2f9822100d20f5408e801f097637bc03f851d0f022172025c09901e6060415987f702350036001809107fe100c20380af07e614ac025800d016a032c72a8e6f1c7a04ac086812d1ae2089471685ed0d7a0f44059412d833a24b4428412b83f20ae470c410d9caa0264079818105663eac5f7812b057204dc15e8e1909520432095c34523b216ea086c0990cfe06ac2fa80391fb238b2065c92d07e615dc07983d1088502d620384030122000c05a8e6f17c20cc472540b5880e100c048852b07fe012c11083971caa02d41988294816b101c201800d07a2407c059c51d0975012e73c839700950036672839719a9000e2018407000636f40868dca800702441ff852b000637041cb8b48800702442018221000604ac02f8da68007026404883f3044202cc7248397000636ac06580b48007003432980f500063a2a065c221025902ce04880af0442168c2dc80b3007a04346ce80cb01021ba47808731016904361cb8090819707f4102805f1b2d02ce11083971aee47dc6ab80b31b56089405ac5f31b4902ce110805e812f3f0c870409185ea0ffc20183f9080e02bc0488dad1b8a36fc6e38db9012e35d405980b500820e4c6da40b3868a02646318e49093e125426f85ef26fa1f746c9930b1aaa089c065409787f2101c6e384031b720ffc6df8c63015e00f404b80b51c9217bc634409787f2101c6e384031b720ffc6df80af012e00f405980b58b4616e46cd81fd1de60432059c0991c920e4c27285f302fe204c522830102be03c431040979b1a17cc6d182af1eb236ca048c40307f202447278e69012e12a425883f919be0ffc73984071cf60acc8ab409788060fe473483ff1ce60d142038e7b1c9e0adc5258e5b1c2a07f47878ddd0e6a17cc715409188060fe409780911c8a398404b82b71e1e39646ed82b90be6383c71281fd0e69025e73083f90806333c15985ef1a3d024609783ff07f202bc25083930122393472083451c92010452585a3000207f404086e91e021cc42f98e1e81230e4c1ff83f9015e02d41f980970b4616e40488e5f1c2601040fe8ec10101024604c83f307f20ffc04b84a10be618ec048810b10b9024625082b71e1e0acc17583f307f20ffc04b85b9016614ac2d786850d021ae465f8c6b192e322c277850f03520b6c0489381033e3eaa097c3ff08060fe420383f319c239447358097056604bc2db8d5a825f19d433c82b90b7d04b611282231aae04746ca412b825617cc6d0412b844208941118d531b22047602c806882370d1c4c28e48822f398c71a81171ada08942f98e26822f088403480590be637cc1118e26821b1cc4065c5f31b45025e2508e49071e335c823407f9e1e0acc85e407380e6025c1b6807f0b9210a2050c0070115024612a820d0ea60c0a047c30f0d0e085c91d909d01460b9c0c58738811b15fc14689131166040a045c027014201440e38994803300643c987bb2159015e003805681131304949405780ae0224447402d805a150a044c0cb00ae0bcc47240578196045c02b4085822a005202bc057010a0bd442a884a810b015c42a887080d30f54771405780d2156c045808900ae1a0404682170fea02148bc869b1235023602b808901160e04402909d0bde1512045c0570116024404782171ac10226008806880af015c034d23d10e20bb4435405780d2043405180a50112358c10b82a905ce0c8402b4069821a0464034811d118101a6046860d1b3e1de4034812f0f7204cc0a2852f05da22843aa880c811b0434054808d023604ac0348091011604bc3bf812c8257043405180a50112358c30382170cf60aa42e982e6823704ac08cc2a11ac502360868141015214740a3808d11be004408d408d815202340478011028a053c08c8dd11baa08cc117826924961c6a08cc4210231053e054814f084223c417d889a829f1a04046808f1ba208dc8cf414790a21fb47da414591320bbc4384141802201a2096d089025904be0978133919a0bb4453412f8f42023404890a924d904b608c88c280d3234417680688257237c08dc2ed11690466176889a821b05949bd40cb8236032c0864117879a13a2086c11b0112045c08c888f269e19b40868c090253181c10b830a822f223c08d82ef1176045c9a78671212d046e8e1881b023604a48e1891d111e04b409588fe825b) (ReplayFast.packedGroup 6 0xfc04b906e81b7016c00480170722042400f800b004a00c434186810d0a0f0421883e10fae03640b880db194231c4101803f0aba41bc2428bd30b92034206dc0d9040a036c63c8c3907fa00ec02f87df0aba094412785a3090e320c63a8ffb1901036e01f81030dd21bac3b086f7228231041fe833b0765016e00480170062016c1e083cf07c231ec65180db1885016e00480170722042400f802500621a0c34280f701d633ec02d8ccd18f6328c1ba803f02060cd4374876b21863374207810681ef002400b83910212007c06c803101de31ec6518c430402413c7a58fb081df1ae407740098722042400f86b9001230bc077c0f71126200200fc66d0cd609bc2de80cc801300240778025003e03ac083c7e10885007e1c88c2d002e30840188c250d061a0460d8fb10df23c8404b902e80130e44616833b07fa005c6108031184a0f041f08c1b2282002437a400b804a005c018866d0cd619c435b866f072e0e740268109020e0434207826f019a168c0058247048203ac06a88210be6190c00f8577022d046e61085911855002e1cb8109001620943418681038e003a08bc6810cde001c5b98456803f00c461a8cd319521f7c66d400b872e0424086826f081e005c35b81172026002c00f857710a1002e00386810d06002a08bc10d020e009433587450d9d007e018801f187a30e41118c3a821b0e5c341866d0cd61a040864107872e1a0c336866b0d02041c086c5bd1489041e1cb810904de041a084c6830cda19ac34080c0820f009437e410383fe0a7a077c66d0d6e102420785f681bb00c406f80d91942059c2438831189d036e0ff86a92281036601880df01b230f2026c0db18560134610401781e2005a04ec03103fa07ec612401781ba005c01286830cda19ac3408a45254a170c20781ef02060b5a04bc5a31489005e00b80dd00621a0c34283971866329c66380df0082419437586f701de315c04b8221013a059c62340ef8062329c02082050d061a0452285a301de319409c809a81df00c465382b901de323200bc02501ba1a0c33886810d0a12fc1d4810d002e30ac0838c1d08c620c4522813b090a45fc2658c1f1e1e0adc218843d033a2efc61482e506ba2d4c41140178d061a14069810d027e04f435c86830cd61a04342866f18a6312402082b9056e31340038017046a0b3c78785710a1e04243678c590b9214da00bc0070d0619c43408685071601cc00b887f085210c42d38b9b18b60bbc1a980af05c62cca086c6810141042e0188681189e04fc05041098062313c15c80ef1899041e341868501a503de3418685067e0f3c1ba40dd81ba32bc078c06100621a0c34286b703aa189c833837507c203f206ec68303aa037461340ef83f209347608e7481bb00c464d82210d061a04342820520ca1bac37b8007148e28a41a98a1d0fa202a461f40db808200fc63b40d182b21c12045c6830d021a1405f8501120e07240ac8bda80870ae46244031800e1a040788683008607140a580db0536052c340808b00621ae4341866b0ce21a1435b8331065e24f439b811501de430416640438d02022c07886b90d061a1435b80430296036c14d833118e624f439b905f01ed010e34181d500860cc463040c18b86291205ac6830d022e7a058c0d101822522018c031016a19b4955403180620cc406e4031816a037435c86830cda1a0434286b7004a001c021814b051624f439b838b25ee022c08a80ef24ba064c162803101623cf436340438d061a040ea804281ef438408a80ee81bb19ac338868101ba098c130937081bb245c0a58ebc81b719b435b93ae816b02d4066c6830d022912065c1c5189502d605a814b01e219b435b93af052502d63408683029607541448007038a441c6394019899e14bc00c40a5814602949b382a10636358c604815102b502ce0948585181100b6008802c80fb01f417985ac815b075c06d409383ba18d2048c0910d3a18dc366832d03321a7431b86cd061e21cc06487071209024604891c3019a2912048c199245e064c3cb4045a5aa1b3a014c5e7008a023496d869b00510236898808c811f023c5ad82f315b9023e56e82ef038e2c8a041c2f300ff2ee403f8083169901fe03f8b510bae283a03fc08f00fe2d32047cbb901072014920407f80fe2d3c2e68a0e80ff2abc586830714e1011e023865880fb1ff454c4069a4a23aba02bc0570a75017e02b88aa8097015c87f403780ae1f0a015c0571e4900360068cb480470d4c0e480dd0cca199c2c987cb08d1006e011801b006e187c0154037805600dc574891905ee023c544403795d20bbc593402b805649a4933402b806e012c0154037830e4b42015d2ad0a862d9c574401b804600dc00d8069100a00ac02f926880d3008c01b801b00be00ac2ea8b6480974b24107821325960a8418f92dd0095017e02f807d0bb6280a02fc30f25ba023a00dc037004600ac00d806900bd01f6177802a80d3247c04793a480bf008c00d931e8097429c0a881da806f008c01b82f7005500de011803714ea00aa01bc0230056071c17782f714d500ae00d8aeb0bb627c200dc01b0056470c559402b86524a9c305927280370bcc00d932b09da3b4c03e88cf05de2c4404181f30631006e35691c305de006c588402395da2dac17781c71655007e00f82270452323a00fcc6f044a))) (q (q (ReplayFast.packedGroup 6 0x419410286f10e96007c8ff8732803f00c465482b71986093c141832917c1000e01886b70cb20e741cb84bf0c8e1a043428733090a47fc09082b70006327c6508c9d066e100c0be837d0eda3c84392801f01b202bc0b3815f191e313c63382db1f79007e03382b9003d000e0018403040a00ac65d900d1f224192015c40301be05f412780568007037c0338cc5197a41940be824f0dda1b24001802a806f002400b866f0cd600fc2598037087600e41d480310d021a140788501011608146384037802600fc00b80090866008401c806700621a0c3428ce3194e330466880df049e05f420180370dd20ea47d78205024a020402b8c8d007a123c58b80428027005c0098008807f005c004803f002700c435b8659085a10fc0128012807f19ac337803f096e005c004843b007200c43408685008232740258cc0808319ac337803f096e00240188017072210ec01c86810d0a010464f804b198d01060048017007200fc026866b0cde12dc219843b00621a0c340868500823174653848901a2024c1a98007175d010601c80410012005c01f804d02fa19ac367866f096e00c435b8659086610ec32386b90d061a1406f8205049e1b2402f822107fe18940568e4918f614342c881e6809b19ac33784b70d0a10ec01886811952338c025c2050a0100fe0048031002e0e4421d843f004200e432382b7007e32a46648cc301be081412790650de21d2c14183291ed100fe0048647002e00e421f843b00620e44216866b0d9e00fc65d8c9d01be08148328181004a1bc40d088d70e960ca41248282807f00243238017007210fc21d80310d6e1964090817d007e01040258ca701be08141278e110006017a025c0390082002401886b7002e1964219843b087e009402580af0f66042c6478c8502ce027406c8fd8809701040be864701be0814127906500be1bc43d886250d061a0434284cd06da14cc34485e4807f0e440188c9f004a060405787b30342324c64483290fe100860048017004200fc0c080f30876068201fc42d006203cc19986b90d0a44ec08040218cd619bc010803f096d008600b80090042002400b86810d0a1ccc65a4039802e0024335866f0072012c61984b70041012e00b80090d021a143998039007f005c1cb91fe807300c400b80090d6e10fc32c802503020c02010c6810d0a10ec11a401f806205f4025802b049e321200bc009001700c45ec40098016002401880cd0b46007c0268017184a323c64294030e623c0437480310d061a14827808118e200e401e905f023e313a00bc04d003e03342d1800b001200c434186b7002e075482f822105fe00840d1803f28060174645824d27e63ca478087490dd209fc194805a80bb193c03d405b8d0a020401e811f128d00fe026807b001200fa026c00b00b60814026405b8062002c02e401f801600c400f805b00bb0274642405b803e081400f800b009b0274611401f803e3d5c00481b120ce018402e80390d060754110807b009a00fc3278063188901360188ca5184a30f464f80bd03ed007e018801718e2002c6428c250012500c06685a30221005e005801700f6002400f803f8c9e30c200fc00b002e01ec004801f0c9e322a00fc0cd0016005c03d801f007e168c41693f4803f00243278c7c802f005c00f8c2103f231b200fc1ff00e9005e0188c2518e207d4642400b8d061a04522800900621ae434186b7002e329400f805b01ce327c1f8800b1879007e00f8031002e3094638820300f5007e0188017184a002465285a30c9232ac2dc8ca1074e0eac00f803100b631c43ea868107ee1a14374876b0706121416b819d09dd007e0188c9b002f168c0048017003e192c3278ce10b72333c1d3804d00b70184473404d840a00c4a0186830d021adc63e803f20de335c67d8c45048e08a440b81c4803f005c102807a802f0024618864f0d721a0c35b807b0402308447380e700c20fc460d8c2b00170f2400380b4801300c400b800b00120ea400f8c251866308408d82010099007e00580090752005c018801f194e31c464f82030b22013634186810d0a29145238a23071624da00fc00b00120ea400b804d0d061a0434280df040a02043748f01003e016c52285a3071614042188007148e1cdc50e835318ee4fd4644405b803e005c004804d01be081404086f10f62002c1d486830d0a03342d18945071601ec3258c831996164413585e0803f005c004800b18fe331c2c8801f19b2016c3258ce50be607a464c405b8d061a0401dc0071819007e00b800b18fe00246638591009a037c10280810dd61b841d4840b004a19b435b83af18260ce4623835701d60f04221801f019e106200fc0250d721a0c336866b0ce21a0433780d527561bf4671864311fa001c29b400980160e44084801f001203bc66c800b001230cc0188ca7002e31fc01f8391012e3342004c3910212007c01280310012016c01d80f70dfa0374654403b80621adc00b803b1f1e09041c8800b01d61a0c34280db1f5e016c0048109003e0094336866b0d02040c01f8097021a041c49a8fab015e10ac2de8072820f1034083410d8d0a2c5a081c3910d0a31e467580968077016c00480170722036407b810318f230e401d8096820700fc08186eb0dee025c7d88c40812f1a0c34080970fbd03de00b80310d061a046508c710406) (ReplayFast.packedGroup 6 0x1e443dd84f90a56032406f8a450ba2000a022d1fb008a0c2202dc03901b1007e3508835003d015e04c80d480a7004401cc1c701890046305800d002100d608a80a080230044019c0b10085004608c8033013a20140088033012e175c02d4033806a071c01980110126010c06b82f30a4e1084029807e806b20a400881430066006c150852f015e43b43d487ff01ba1a942c28038802300449b34033806600d410b82e7013e015a019c01b006a20140a680b5042e16143038033181217f405187830c4e0e0201ac0eb006a015a075c8050639014e02980a081cf13c422f40098a1e002206ac5130011032e1dc8008818f153c00440c189fe002205fc4fd001102de2838008816b055400440b388ba0022058c51d001102b622a8008813f21b4059400f9222003a034c0c70161019e02780b6806721b4019405f809e10d202cc05901cd00be02f802f0126016202fc647127a024c963806700b200bc03480df0ba2017a034c61100d24f6404f4069805e02b400686110182032c3c880a708c202d405f80688197118403680c10f76029c05a80bf0a21029e30881ec80bb15f4352805c8127030410b80a7005e00440db909d05ce10542f7814d100e024c0519122814f20144a04093904e0c02046c1871056016203cc02101f5016606d803501b1004603c80110c1a09140074011863e00dc10b803d05f2201401a80572432037c02d857b038200d4347805905e6029c03f83530b261f140088e7f01961b1202cc57b01aa01b42c987c5002239fc5d0800880af019c1798092806b03ac01a8211032644c43654035807644c4146808d1eca3f2c02c80ed00ae00d2076c05907b6417c36f40eb8c1a065a031c2ef00c5001e003926e80b7001c02d4003800e000a074c007272d039e00386d681bf001c21440dd800e086a06dc0071579036600382f081af001c42340d5800e501a068c0070e390336003875e8197001c5b440c5800e29fa060c007112102f60038b24816b001c57040af800e2e4a056c007158d029e0038b42814b001c554409f800e2b5204ec0071481025e0038c028127001c5c4408b800e2cea040c007163501d60038b3880e7001c5904071800e22f2033c0071611018e0038a0a80bf001c4fd405d8542007a01cc01f181203149d080c5042e00e2020c0410011012e33c804a8027004c087405ba42a4a6c0e38b7a80af183402040318152184c07e8247014e417c2a9402d80b6015c0148b590ae6183402e8b3d119202ac047857b15620bbc5878041006200b410b877900120dc45ab8b6100fe14bc3478353016217ec30a86c30ff61f1c155859280af015c5ac8b5d0bae284202ecab105ee00dc539405b800e2d7a02bcab105de2c3c55882f7100a29ca029c4cf022a23d2000c001259901360008514809700040914043800241fa020c001233d00fe0008070807b0004903403b8002422a01cc0010a1500de0009352806300049a6402b8002477a012c001047900860008ea0803f000433f401b80022422005c51b00130024356800b265e0022005c00b0012006c8e1898c8037006c0058021004a007c2988b62804b002c01280088043002c0048021004b470c5aa40218016002400f8b6315660084420807e804313248c487912169007e8e1800880270d8c1b9883480170004179801315ca180c2bf887b00121a6c96381a505220d0c17a80f905da002c52d4017813e49f2009c2f30012004c57489f101561734573401385e6175c4f8400f814a0e02006c001269d002e10b8a9e8013001c57582ef1652071c930400385ee0bbc4f388051415000600584bf000200c434186810d6e19bc00680090cb6000c39f8a4480071adc001868500120004018865b00161a0c340823501da035c0ce800e8013000400180310d061a0435b83990cb20022006c00100621adc32c86830d02291435c80031e7a3be4000866d25ee3c3c0b7400b800200c435b8659001600046728031194e192c0018fa518fe080403d400b8016000495280310d6e1964066400b8736000a004d2a51489000600186830d6e000402981d520ce06c41214001800e000c01886b90d061a0435b800107460e8432f8ef9048e0fc40e28b9101690006004800b1062121400086810d0a08d4340819d05ad002e003800300621a0c34086b718fe071477c82468013000c79e86b70062002412380070d061a0406540099df2000a000c0030062326c000800907462f64659864f0062326c001807b04023e946394009996a000c01886830cd61a04342866f046a12140068efb01fe12e439f839917b201ca000c0311936002c659800900061a0c340864f00020e846578fa518e6164401d40018062326c0058cb30c9e009400480030d7215e407680e904de00040fd807a8017002400186830cda19ac34083990182000c012839f195e0e8c65a803119363e941378c730cc208042c893ab0d061a04342893e801310ec00540038026005c004800300621ae435b866f0cbe196421f80212792007a010c0090d6e00c47e486590ce2008400187e3001200c435b865f087e005c0128190802f0024335801306fe19c40098009002e10ec00180210cd6094c9da4021801200c435b86590006002413786b7004a06fa00fc54d0601000e0108039002e002432380310d021a1401b8397073a000c6548cc901be)) (q (ReplayFast.packedGroup 6 0x240078023003e046403682a10bae00cc0069253159e2bf4474800b003100ce031806d002a0262006c02300120004007801f023201b4006827d0bae00cc0318805159d00ce15080330aea10843dd80070f220be47628052806724445648ac511d200cc02e401f80120004083809300da003401a80a10062007c7668aaa8063018c27d400d8012041c007800101b60424031807f012601b4050802d0fce185400280eb0c0e010c2c29063006e00340584025897e0422011c12700c6041c0048ad300022c1c00782a1012601b400ec6730039003e03180090002041c049809d00da008c03f802d01a2036c44282f9001e046a011ca6700c601b40958ecd021900260458008803b02d46b1400f8542014c75f809e8013018c00782f300fe002404e8ecd005900660318019016a007408b400f80d6018c179807f05de019406a802501e2008c07c80a90a522fe400780d302650096177880500c9002604e82f300c6000403f80c5016600b408384c500e2024c05582ef225603ec3c7879105421e843dd85d7017a01d4963807301fe0b9423380b100660022003c3790ad1001600285a30c2a180432b865901ea0274018808b000e30140f88025007e1692018c09d1c92180403485f70b160e3a002c03b0062185c30a80390e9a180c2bf922b05da49547ab800500922a9c5fc81d28077185c03d85cd0062185c4c4403985e600c630b86150062026c03d86010cae107406f8063011601fc08a80388063185c0838093006203a408480c901da12fc0508101005a01fc91982ef11f61e3c05382f90f42027a018c0930052018c04e810900fe00b425f80310076010402a91888083173406e403b8052173407740318b9a03c2012c6150c02196432b85a30d7e0be43608e1b0dca0c2402585f7018200ea003c6150cb21afc023812304c2001c2d286c11c35008626780568023009c1048010803f1624016401da58e034c0374013a58e00c2008c2f70199000e0a184ab0169000608580a100b2017c1d0800100220204001808d020e0294098883d056a0112008c13d0102016402f83a1000220f415a804d250202dc05f80c700b2000402f83a1107a000c026810502210006040805f020e0004236847300f2004c08780c300220abc02240018002017c1ce801f0cf20d0400e82e90c26417c073800b004a024200ec0010c1604f4071808100be000c00f80010c160d0400e8021006601dc0208105074201640838131008a0ad43d78115025d00860018520803f0184083802103b216541af940f003d010602f844506a212fc02084650f221eec25f808d024e15d403e404189f601fa000c05f020e000407090771dce11b4073804080bf019c02f812480cf02e402c8067074e021c072883d027b023400180a481cb020415a842f22d9021e05c8067074e010c0018521006e041c35d80b108a203943138b37010d0396148914301c901160018044809b020415a804d22d901160229280825b04b444f89dc825b09dc096413ba5d2037a09cc2f3005a24e403f4137821a00ae058802a826b0b9402981430bd104b613d807a8123002c04840858c1a021201cc0d5013a00e491c802c80b3017c096403980b200e2027c05914ad000e0278002808f0164023407d80b201f2014c029000504ce02c88f28173016405c800280cf0164033800281cb0394001401d803a000a098c923000504be02c924080df0164037412d80b227fa095c059177104a602c8360824f0164193412580b204c2091c05921b9048602c819a823f016431c405f80be000a08ec05924d5046e02c88b882334cac001411780b24b92088c05925ad043602c92ec8217477400141099d76000a083c69b0005040e34c8002820313ac00140ff80b22d1207ec05916dd03ee02c8b18805b0164016407f80b201fa07cc059167d03de02c8b4081e701645bc40f180b22db2077c059132103b602c899281d7016455c40e980b22aea06fc05913d5037602c8ab681b7016455f40d980b22dda06bc05916fd035602c8a1281a3016452a40cf80b229e2066c05912d1032e02c8a7a819301645b840c580b22e1a05ec05916f902ce02c88ea815f01645c140ab80b22dd2053c0591629029602c8728814702ac001408380b2020a050c4e50005027e15082e50286447405a409d8d5a000a04cc003099e1ab4565409780b2295c9b39240800b01640024095811601b2049d2910005022e99780028013002406a8413024d021602c836e81031e9c001407580b22a02039c1431e8a02d2038c0591435018e420800280b71a3c348808e80b3470c0014057810a01b2000c0610001014e05a82e4807301fc01684c11425005626484c5002900d63a38002805f3f040014011812a015a006c4510b79000e001860700b5000e4c78002800f033c76a400380b6001c01780370005001e01c800700b60044177803500e5001e02d801100c6014c02d800d00220bbc0038065011601c406680e9017a249449c87910c2a185c3dd80df0c0e1594831841d00ea0162038c05b0022014c32382ef01a2004403880530ba2029c06f405980ca1084040405380a60162048c0cb07d901d63c980ca8073006c001c09100060b6406d4003800600e400180d8806719e405987008007014c03880db0c46181c0198081131e01cc052808d00ea019405092ff099e) (ReplayFast.packedGroup 5 0x3800905e6006c00a800300c60274016800b001a000403f8005001e183405180f701fa005c057400f81460014090400d800a002408c80d7007a0bdc065400b8006001405180d8800b018c00480050016003403f8007020e000407780bd022a0054079860d00560094762879100c601fc049809d01e20224016400d85e60022005c00905e6001c002800905ee033a002c0630012020c2e68009013604540838003011a01c4002809d0126018c0048003011a01c409c811e8013001c004800313ea0234038800b13ee001404580630012000c0468071013a27bc4f687e700d9002e0048003011a01c404e89ef023200bc036809b010a003a004c0090022002c009800715ee0464001806d011a027457e8adb004e23ec17682f9001a2a8a009c0130129005632380028027018c0088007159e000c046809d15fa005456d400b8016018c25f8011000604240148103159e2b6c260803d00d9002e008800b000e297a008c00300c60044009809d01460024045806d009e0bd45308a59002b00143f340138116009c036860d013a028c0838109097e004402d800f011e001427b81368023028c04685cd1605003e03184bf0a624a4c47d85670f220be43dc8e7f1262185494b809724fa003403e400b85ea002600480a30005002606f800701ba173407540078052000e0048003000e2014071400980060042003c003000e026c00485d701dd00260018050800f04a4001c0630006002408a80828007027403180010012001c045800b00da0be4001800f00fe0034018400f8002001c045806d0012002c0018107001e03a406d80df0a621f9c3488615000a03ac2c285bd06ee3ae41a888130bae0372007c001000e022c03680090016000c17c800d023a022c03684470012001c083800b0a621f9c34882fb0eaa185400287bd154a1e6449d8490801b0a8409a400380c60be4571802d15960bec54e80032305002e0318021002a2b2a003c063000e022c0368001160e2b4c26788fb013a2b7a003c00702760004045800700ea002c036800d11f60274016400d825a174419588fb0eba1f0473b85670a560bd452c8a61014202b494c400780c60004004808b00da044c0068ad701b601c4267827d000e10742108ac90a5202a40998012801b022c005809d00da003c20e800d014a004a007c0bb005a001c13e89ee801b018c2108ac3121a2b02005c10700490026083809300c6007c150800d0016003c004806d1ac616842678002801b003c00f8009000200344028afc801b000403885d70045002e03180010012003c00f811900da0a840058071003a27b2005c0630002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29839 : (runProg 6 (evenMask 217) (s29839,get4 s29839 0) p29839).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1.H3 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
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
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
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
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4198 := (m.poolC true [21, 28] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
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
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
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
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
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
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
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
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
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
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h52 h64 h76 h78 h80 h84 h90 h91 h100 h116 h117 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u16 := (R u80 Z758 80)
  have u27 := (R u91 Z1341 91)
  have u94 := (R u30 Z1500 30)
  have u36 := (R u100 Z1818 100)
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
  have good : Claims4 f s29839 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3955,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u52 Z983 52),(R Z5105 u84 84),(R u52 Z983 52),(R u52 Z983 52)⟩,⟨(R u7 Z1993 7),Z5842,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R u117 Z2800 117) 126),(R Z7590 u28 28),(R u126 (R u117 Z2800 117) 126),(R u126 (R u117 Z2800 117) 126)⟩⟩,⟨⟨(R Z164 u36 36),(R Z4292 u90 90),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1205,Z5246,Z1205,Z1205⟩,⟨Z2187,Z6390,Z2187,Z2187⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u65 Z418 65),Z4584,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1574 u27 27),(R Z5410 u90 90),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨Z2326,Z6793,Z2326,Z2326⟩,Z3382⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R (R Z4797 u76 76) u90 90),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R Z1789 u36 36),Z5645,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u121 Z2541 121),(R Z7097 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z4124 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1076,(R Z5150 u84 84),Z1076,Z1076⟩,⟨Z2044,Z5974,Z2044,Z2044⟩,⟨Z2850,(R Z7648 u28 28),Z2850,Z2850⟩⟩,⟨⟨Z270,Z4383,Z270,Z270⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5333 u90 90),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2224,Z6506,Z2224,Z2224⟩,(R u121 (R u91 Z3057 91) 121)⟩,⟨⟨Z493,Z4646,Z493,Z493⟩,⟨Z1595,Z5549,Z1595,Z1595⟩,⟨(R u126 Z2388 126),Z6832,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3437⟩,⟨⟨(R u80 (R Z809 u76 76) 80),(R Z4857 u76 76),(R u80 (R Z809 u76 76) 80),(R u80 (R Z809 u76 76) 80)⟩,⟨(R u100 Z1859 100),Z5744,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R Z2612 u116 116),Z7231,(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4180 u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1124 u94 94),(R Z5176 u84 84),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2076,Z6074,Z2076,Z2076⟩,⟨Z2868,(R Z7743 u28 28),Z2868,Z2868⟩⟩,⟨⟨(R u71 Z322 71),Z4419,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u91 Z1379 91),(R Z5363 u90 90),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2243,Z6586,Z2243,Z2243⟩,Z3231⟩,⟨⟨(R (R Z572 u16 16) u28 28),Z4707,(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨(R u65 Z1694 65),Z5603,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2430,(R Z6891 u28 28),Z2430,Z2430⟩,Z3521⟩,⟨⟨Z864,(R Z4882 u76 76),Z864,Z864⟩,⟨Z1924,Z5780,Z1924,Z1924⟩,⟨(R Z2662 u116 116),Z7279,(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4235,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z1161 71),(R Z5203 u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2136,Z6206,Z2136,Z2136⟩,⟨(R u57 Z2940 57),Z7818,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z341 7),Z4460,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1490,(R Z5388 u90 90),Z1490,Z1490⟩,⟨(R u100 Z2273 100),Z6686,(R u100 Z2273 100),(R u100 Z2273 100)⟩,Z3327⟩,⟨⟨(R u80 (R u78 Z682 78) 80),(R (R Z4765 u76 76) u84 84),(R u80 (R u78 Z682 78) 80),(R u80 (R u78 Z682 78) 80)⟩,⟨Z1743,Z5624,Z1743,Z1743⟩,⟨Z2454,Z6976,Z2454,Z2454⟩,Z3620⟩,⟨⟨Z924,(R Z5060 u84 84),Z924,Z924⟩,⟨Z1963,Z5809,Z1963,Z1963⟩,⟨(R u52 (R Z2690 u36 36) 52),(R Z7491 u28 28),(R u52 (R Z2690 u36 36) 52),(R u52 (R Z2690 u36 36) 52)⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z3988 u76 76) u90 90),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1044,(R Z5112 u84 84),Z1044,Z1044⟩,⟨(R u71 Z2007 71),Z5855,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 Z2809 126),(R Z7594 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z194,(R Z4303 u90 90),Z194,Z194⟩,⟨Z1217,Z5289,Z1217,Z1217⟩,⟨Z2196,Z6418,Z2196,Z2196⟩,(R u57 Z3019 57)⟩,⟨⟨(R u65 Z427 65),Z4598,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u91 Z1580 91),(R Z5417 u90 90),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2336,Z6797,Z2336,Z2336⟩,Z3388⟩,⟨⟨(R u71 Z745 71),(R Z4821 u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u100 Z1797 100),Z5652,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u121 Z2548 121),Z7155,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4134 u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1088,(R Z5155 u84 84),Z1088,Z1088⟩,⟨(R u100 Z2057 100),Z5994,(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R u117 Z2854 117),Z7674,(R u117 Z2854 117),(R u117 Z2854 117)⟩⟩,⟨⟨(R u78 Z293 78),Z4394,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u121 Z1280 121),(R Z5338 u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2230,Z6522,Z2230,Z2230⟩,Z3071⟩,⟨⟨Z515,Z4666,Z515,Z515⟩,⟨Z1606,Z5564,Z1606,Z1606⟩,⟨(R u126 (R u78 Z2394 78) 126),Z6849,(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,Z3446⟩,⟨⟨(R u1 Z823 1),(R Z4863 u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R u100 Z1868 100) u116 116),Z5754,(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,⟨(R u52 Z2623 52),Z7243,(R u52 Z2623 52),(R u52 Z2623 52)⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4190 u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1129,(R Z5182 u84 84),Z1129,Z1129⟩,⟨(R u57 Z2089 57),Z6102,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u52 Z2884 52),(R Z7751 u28 28),(R u52 Z2884 52),(R u52 Z2884 52)⟩⟩,⟨⟨(R u71 Z327 71),Z4436,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u91 Z1388 91),(R Z5372 u90 90),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2249,Z6618,Z2249,Z2249⟩,Z3257⟩,⟨⟨Z625,Z4730,Z625,Z625⟩,⟨(R u65 Z1701 65),Z5609,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2438,Z6895,Z2438,Z2438⟩,Z3547⟩,⟨⟨Z879,(R Z4887 u76 76),Z879,Z879⟩,⟨Z1937,Z5790,Z1937,Z1937⟩,⟨(R u52 Z2667 52),Z7287,(R u52 Z2667 52),(R u52 Z2667 52)⟩,Z3780⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4258 u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1169 71),Z5222,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6254 u28 28),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7823,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z363 71),Z4466,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5394 u90 90),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2280,Z6718,Z2280,Z2280⟩,Z3351⟩,⟨⟨(R u80 (R u78 Z691 78) 80),(R Z4771 u76 76),(R u80 (R u78 Z691 78) 80),(R u80 (R u78 Z691 78) 80)⟩,⟨(R u100 Z1751 100),Z5630,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),Z7012,(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,Z3641⟩,⟨⟨(R Z942 u27 27),(R (R Z5074 u84 84) u90 90),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1972,Z5816,Z1972,Z1972⟩,⟨(R u117 Z2749 117),Z7515,(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4010 u76 76),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u117 Z1053 117),(R Z5118 u84 84),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u71 Z2016 71),Z5862,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z2816 126),Z7615,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4308 u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1228,Z5301,Z1228,Z1228⟩,⟨Z2210,(R Z6454 u28 28),Z2210,Z2210⟩,(R u57 Z3030 57)⟩,⟨⟨Z436,Z4616,Z436,Z436⟩,⟨(R u91 Z1584 91),Z5513,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2345 u125 125),(R Z6808 u28 28),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3415⟩,⟨⟨(R u71 Z751 71),(R Z4832 u76 76),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u100 Z1845 100),Z5711,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u52 Z2576 52),Z7208,(R u52 Z2576 52),(R u52 Z2576 52)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4150 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1106,(R Z5162 u84 84),Z1106,Z1106⟩,⟨(R u100 Z2067 100),Z6010,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨Z2858,(R Z7693 u28 28),Z2858,Z2858⟩⟩,⟨⟨(R u7 Z308 7),Z4403,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u91 Z1369 91),(R Z5343 u90 90),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2235,(R Z6542 u28 28),Z2235,Z2235⟩,(R Z3120 u128 128)⟩,⟨⟨(R u91 Z531 91),Z4675,(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R u80 Z1649 80),Z5574,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2407,Z6878,Z2407,Z2407⟩,Z3498⟩,⟨⟨(R u65 Z843 65),(R Z4868 u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1893,Z5768,Z1893,Z1893⟩,⟨Z2652,(R Z7254 u28 28),Z2652,Z2652⟩,Z3754⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4199,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u7 Z1139 7),(R Z5190 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2117 121),(R Z6130 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2907,(R Z7762 u28 28),Z2907,Z2907⟩⟩,⟨⟨(R u71 Z331 71),Z4443,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u91 Z1392 91),(R Z5377 u90 90),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2258,Z6638,Z2258,Z2258⟩,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨(R u78 Z631 78),(R (R Z4755 u76 76) u84 84),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1712,Z5614,Z1712,Z1712⟩,⟨Z2444,Z6900,Z2444,Z2444⟩,Z3569⟩,⟨⟨Z909,(R Z4892 u76 76),Z909,Z909⟩,⟨Z1952,Z5797,Z1952,Z1952⟩,⟨(R u52 Z2673 52),Z7338,(R u52 Z2673 52),(R u52 Z2673 52)⟩,Z3818⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4263 u90 90),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1175 71),Z5237,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2171,Z6358,Z2171,Z2171⟩,⟨(R u121 Z2953 121),Z7831,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z4551,(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R u62 (R u30 Z1509 30) 62),(R Z5398 u90 90),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨Z2295,Z6737,Z2295,Z2295⟩,Z3357⟩,⟨⟨Z705,(R (R Z4785 u76 76) u90 90),Z705,Z705⟩,⟨Z1755,Z5635,Z1755,Z1755⟩,⟨(R u80 Z2489 80),Z7033,(R u80 Z2489 80),(R u80 Z2489 80)⟩,Z3647⟩,⟨⟨(R Z966 u84 84),(R (R Z5080 u84 84) u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1976,Z5823,Z1976,Z1976⟩,⟨(R u117 Z2758 117),Z7546,(R u117 Z2758 117),(R u117 Z2758 117)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4042 u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u117 Z1062 117),(R Z5124 u84 84),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u71 Z2022 71),Z5872,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2832,Z7629,Z2832,Z2832⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4371,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1232,(R Z5329 u90 90),Z1232,Z1232⟩,⟨Z2220,Z6478,Z2220,Z2220⟩,(R u121 Z3047 121)⟩,⟨⟨(R Z462 u14 14),Z4640,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1589,Z5520,Z1589,Z1589⟩,⟨(R u126 Z2380 126),Z6815,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3425⟩,⟨⟨(R u80 (R u78 Z798 78) 80),(R Z4852 u76 76),(R u80 (R u78 Z798 78) 80),(R u80 (R u78 Z798 78) 80)⟩,⟨(R u100 Z1851 100),Z5736,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R Z2607 u116 116),(R Z7217 u28 28),(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3719⟩⟩,⟨⟨⟨Z35,(R Z4170 u84 84),Z35,Z35⟩,⟨Z1114,(R Z5167 u84 84),Z1114,Z1114⟩,⟨Z2072,Z6046,Z2072,Z2072⟩,⟨(R u117 Z2863 117),Z7719,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u71 Z318 71),Z4414,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u91 Z1375 91),(R Z5347 u90 90),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2239,(R Z6566 u28 28),Z2239,Z2239⟩,(R u126 Z3205 126)⟩,⟨⟨Z548,Z4699,Z548,Z548⟩,⟨(R u1 Z1666 1),Z5584,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2423,Z6887,Z2423,Z2423⟩,Z3505⟩,⟨⟨(R u65 Z851 65),(R Z4873 u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u117 Z1905 117),Z5773,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2658,Z7273,Z2658,Z2658⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4215,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1146 7),(R Z5199 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2125 121),Z6158,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R Z2926 u116 116) u128 128),Z7777,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z335 7),Z4451,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1447,(R Z5383 u90 90),Z1447,Z1447⟩,⟨(R Z2267 u36 36),Z6658,(R Z2267 u36 36),(R Z2267 u36 36)⟩,Z3319⟩,⟨⟨Z644,(R (R Z4760 u76 76) u84 84),Z644,Z644⟩,⟨(R Z1736 u36 36),Z5619,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2450,Z6920,Z2450,Z2450⟩,Z3611⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z4902 u76 76),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1957,Z5804,Z1957,Z1957⟩,⟨(R u52 Z2681 52),Z7377,(R u52 Z2681 52),(R u52 Z2681 52)⟩,Z3824⟩⟩,⟨⟨⟨Z155,(R Z4282 u90 90),Z155,Z155⟩,⟨Z1195,Z5241,Z1195,Z1195⟩,⟨Z2180,Z6374,Z2180,Z2180⟩,⟨(R u121 Z2961 121),Z7839,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4568,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1553,(R Z5405 u90 90),Z1553,Z1553⟩,⟨(R (R Z2319 u46 46) u61 61),Z6761,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3375⟩,⟨⟨(R u7 Z722 7),(R (R Z4790 u76 76) u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1779,Z5640,Z1779,Z1779⟩,⟨(R Z2501 u128 128),Z7050,(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3663⟩,⟨⟨Z976,(R (R Z5085 u84 84) u90 90),Z976,Z976⟩,⟨(R u7 Z1986 7),Z5837,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R u117 Z2767 117) u125 125),Z7577,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3967,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u52 Z986 52),(R Z5107 u84 84),(R u52 Z986 52),(R u52 Z986 52)⟩,⟨(R u7 Z1995 7),Z5850,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 (R u117 Z2803 117) 126),(R Z7591 u28 28),(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨(R Z165 u36 36),(R Z4294 u90 90),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1207,Z5270,Z1207,Z1207⟩,⟨Z2188,Z6398,Z2188,Z2188⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u65 Z421 65),Z4586,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1577,(R Z5411 u90 90),Z1577,Z1577⟩,⟨Z2330,Z6794,Z2330,Z2330⟩,Z3384⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R (R Z4798 u76 76) u90 90),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R Z1790 u36 36),Z5646,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R u121 Z2542 121),(R Z7130 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z4126 u84 84) u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1077,(R Z5151 u84 84),Z1077,Z1077⟩,⟨(R Z2052 u36 36),Z5978,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R Z2851 u53 53),Z7667,(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R u78 Z287 78),Z4386,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5334 u90 90),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2225,Z6510,Z2225,Z2225⟩,(R u121 Z3058 121)⟩,⟨⟨Z497,Z4654,Z497,Z497⟩,⟨(R u91 Z1597 91),Z5554,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u126 (R u78 Z2390 78) 126),(R Z6841 u28 28),(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,Z3441⟩,⟨⟨Z811,(R Z4859 u76 76),Z811,Z811⟩,⟨(R u100 Z1862 100),Z5745,(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨Z2613,Z7233,Z2613,Z2613⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4182 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1126 u94 94),(R Z5178 u84 84),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2080,Z6078,Z2080,Z2080⟩,⟨Z2869,(R Z7748 u28 28),Z2869,Z2869⟩⟩,⟨⟨(R u71 Z324 71),Z4427,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u91 Z1384 91),(R Z5364 u90 90),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2245,Z6590,Z2245,Z2245⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨Z599,Z4708,Z599,Z599⟩,⟨(R u65 Z1695 65),Z5606,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2433,Z6892,Z2433,Z2433⟩,Z3524⟩,⟨⟨Z866,(R Z4883 u76 76),Z866,Z866⟩,⟨Z1925,Z5781,Z1925,Z1925⟩,⟨(R Z2663 u116 116),Z7280,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3763⟩⟩,⟨⟨⟨Z87,Z4243,Z87,Z87⟩,⟨(R u71 Z1163 71),(R Z5205 u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2151,Z6214,Z2151,Z2151⟩,⟨(R u57 Z2945 57),Z7819,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z344 7),Z4462,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5389 u90 90),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2274,Z6690,Z2274,Z2274⟩,Z3328⟩,⟨⟨(R u78 Z683 78),(R (R Z4766 u76 76) u84 84),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1746,Z5625,Z1746,Z1746⟩,⟨Z2459,Z6978,Z2459,Z2459⟩,Z3632⟩,⟨⟨(R Z938 u27 27),(R Z5067 u84 84),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1966,Z5810,Z1966,Z1966⟩,⟨(R u52 (R Z2691 u36 36) 52),Z7501,(R u52 (R Z2691 u36 36) 52),(R u52 (R Z2691 u36 36) 52)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z3994 u76 76),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1046 u53 53),(R Z5113 u84 84),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u71 Z2010 71),Z5856,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 Z2812 126),(R Z7596 u28 28),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4304 u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1222,Z5296,Z1222,Z1222⟩,⟨Z2198,Z6430,Z2198,Z2198⟩,(R u57 Z3020 57)⟩,⟨⟨(R u65 Z428 65),Z4602,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1581,Z5510,Z1581,Z1581⟩,⟨Z2339,Z6799,Z2339,Z2339⟩,Z3390⟩,⟨⟨(R u71 Z746 71),(R Z4824 u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u100 Z1799 100),Z5708,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7167,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3694⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4136 u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u30 Z1090 30),(R Z5158 u84 84),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R u100 Z2061 100),Z5998,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u117 Z2855 117),Z7678,(R u117 Z2855 117),(R u117 Z2855 117)⟩⟩,⟨⟨Z296,Z4398,Z296,Z296⟩,⟨Z1296,(R Z5339 u90 90),Z1296,Z1296⟩,⟨Z2232,Z6530,Z2232,Z2232⟩,(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨⟨(R Z517 u27 27),Z4667,(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),Z5565,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨Z2401,Z6856,Z2401,Z2401⟩,Z3447⟩,⟨⟨(R u1 Z825 1),(R Z4865 u76 76),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R (R u100 Z1869 100) u116 116),Z5755,(R (R u100 Z1869 100) u116 116),(R (R u100 Z1869 100) u116 116)⟩,⟨Z2625,Z7244,Z2625,Z2625⟩,Z3750⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4191 u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u7 Z1132 7),(R Z5184 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2095 57),Z6114,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u52 Z2885 52),(R Z7753 u28 28),(R u52 Z2885 52),(R u52 Z2885 52)⟩⟩,⟨⟨(R u71 Z328 71),Z4438,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u91 Z1389 91),(R Z5373 u90 90),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2252,Z6626,Z2252,Z2252⟩,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨(R u78 Z626 78),Z4732,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R u65 Z1703 65),Z5610,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2439,Z6896,Z2439,Z2439⟩,Z3550⟩,⟨⟨Z882,(R Z4888 u76 76),Z882,Z882⟩,⟨(R (R Z1948 u46 46) u54 54),Z5791,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u52 Z2668 52),Z7289,(R u52 Z2668 52),(R u52 Z2668 52)⟩,Z3782⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4259 u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1171 71),Z5227,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6274,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u121 Z2949 121),Z7826,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z364 71),Z4468,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1499 u125 125),(R Z5395 u90 90),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u100 Z2282 100),Z6724,(R u100 Z2282 100),(R u100 Z2282 100)⟩,Z3352⟩,⟨⟨(R u80 (R u78 Z693 78) 80),(R Z4775 u76 76),(R u80 (R u78 Z693 78) 80),(R u80 (R u78 Z693 78) 80)⟩,⟨(R u100 Z1752 100),Z5631,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u80 Z2484 80),Z7016,(R u80 Z2484 80),(R u80 Z2484 80)⟩,Z3642⟩,⟨⟨(R Z943 u27 27),(R (R Z5075 u84 84) u90 90),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1973,Z5817,Z1973,Z1973⟩,⟨(R u117 Z2751 117),Z7516,(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4014 u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1054,(R Z5120 u84 84),Z1054,Z1054⟩,⟨(R u71 Z2018 71),Z5866,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z2818 126),Z7618,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4310 u90 90),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1229 u84 84),Z5304,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2213,Z6462,Z2213,Z2213⟩,(R u57 Z3032 57)⟩,⟨⟨Z440,Z4618,Z440,Z440⟩,⟨(R u91 Z1585 91),Z5514,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2346 u125 125),Z6809,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3420⟩,⟨⟨(R u80 (R u78 Z787 78) 80),(R Z4835 u76 76),(R u80 (R u78 Z787 78) 80),(R u80 (R u78 Z787 78) 80)⟩,⟨(R u100 Z1846 100),Z5715,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R (R Z2585 u54 54) u58 58),Z7210,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4152 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1108,(R Z5163 u84 84),Z1108,Z1108⟩,⟨(R u100 Z2068 100),Z6014,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨Z2859,Z7712,Z2859,Z2859⟩⟩,⟨⟨(R u7 Z315 7),Z4404,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u91 Z1370 91),(R Z5344 u90 90),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2236,(R Z6550 u28 28),Z2236,Z2236⟩,(R Z3121 u116 116)⟩,⟨⟨(R u91 Z535 91),Z4684,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R (R Z1654 u94 94) u128 128),Z5575,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2409,Z6882,Z2409,Z2409⟩,Z3500⟩,⟨⟨(R u65 Z845 65),(R Z4869 u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1894 u53 53),Z5769,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨Z2655,Z7260,Z2655,Z2655⟩,Z3755⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4200,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u7 Z1141 7),(R Z5194 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2119 121),Z6138,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2914,(R Z7763 u28 28),Z2914,Z2914⟩⟩,⟨⟨(R u71 Z332 71),Z4446,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u91 Z1393 91),(R Z5379 u90 90),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2261,Z6642,Z2261,Z2261⟩,(R Z3263 u125 125)⟩,⟨⟨(R u78 Z632 78),(R (R Z4757 u76 76) u84 84),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1729,Z5615,Z1729,Z1729⟩,⟨Z2446,Z6910,Z2446,Z2446⟩,Z3608⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z4895 u76 76),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1953,Z5799,Z1953,Z1953⟩,⟨(R u52 Z2675 52),(R Z7358 u28 28),(R u52 Z2675 52),(R u52 Z2675 52)⟩,Z3821⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4264 u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1182,Z5238,Z1182,Z1182⟩,⟨Z2173,(R Z6362 u28 28),Z2173,Z2173⟩,⟨(R u121 Z2955 121),Z7833,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z4554,(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R u62 (R u30 Z1513 30) 62),(R Z5400 u90 90),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨Z2310,(R Z6738 u28 28),Z2310,Z2310⟩,Z3359⟩,⟨⟨(R u7 Z716 7),(R (R Z4786 u76 76) u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1758,Z5636,Z1758,Z1758⟩,⟨(R u80 Z2493 80),(R Z7043 u28 28),(R u80 Z2493 80),(R u80 Z2493 80)⟩,Z3649⟩,⟨⟨Z971,(R (R Z5081 u84 84) u90 90),Z971,Z971⟩,⟨Z1977,Z5825,Z1977,Z1977⟩,⟨(R u117 Z2761 117),Z7548,(R u117 Z2761 117),(R u117 Z2761 117)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4043 u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u117 Z1064 117),(R Z5126 u84 84),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u71 Z2023 71),Z5954,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R Z2846 u53 53),Z7631,(R Z2846 u53 53),(R Z2846 u53 53)⟩⟩,⟨⟨Z247,Z4379,Z247,Z247⟩,⟨(R Z1233 u84 84),(R Z5330 u90 90),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2221,(R Z6494 u28 28),Z2221,Z2221⟩,(R u121 (R u91 Z3048 91) 121)⟩,⟨⟨(R u78 Z473 78),Z4642,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R u91 Z1590 91),Z5540,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u126 Z2382 126),Z6817,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3427⟩,⟨⟨(R u80 (R u78 Z799 78) 80),(R Z4853 u76 76),(R u80 (R u78 Z799 78) 80),(R u80 (R u78 Z799 78) 80)⟩,⟨(R u100 Z1853 100),Z5738,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R Z2608 u116 116),Z7222,(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3725⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4171 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1118,(R Z5172 u84 84),Z1118,Z1118⟩,⟨(R u100 Z2073 100),Z6054,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R u117 Z2864 117),Z7727,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u71 Z319 71),Z4415,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u91 Z1376 91),(R Z5349 u90 90),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2240,Z6570,Z2240,Z2240⟩,(R u126 Z3207 126)⟩,⟨⟨Z550,Z4702,Z550,Z550⟩,⟨(R u1 Z1672 1),Z5586,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2426,Z6888,Z2426,Z2426⟩,Z3506⟩,⟨⟨(R u65 Z853 65),(R Z4874 u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u117 Z1911 117),Z5774,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2659,Z7275,Z2659,Z2659⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4223,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1148 7),(R Z5200 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2126 121),Z6166,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z2928 u128 128),Z7787,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R u7 Z337 7),Z4452,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1461,(R Z5384 u90 90),Z1461,Z1461⟩,⟨(R Z2268 u36 36),Z6662,(R Z2268 u36 36),(R Z2268 u36 36)⟩,Z3322⟩,⟨⟨Z651,(R (R Z4761 u76 76) u84 84),Z651,Z651⟩,⟨(R Z1738 u36 36),Z5620,(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨Z2451,Z6926,Z2451,Z2451⟩,Z3613⟩,⟨⟨(R Z915 u90 90),(R Z4903 u76 76),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1959,Z5805,Z1959,Z1959⟩,⟨(R u52 Z2684 52),Z7378,(R u52 Z2684 52),(R u52 Z2684 52)⟩,Z3825⟩⟩,⟨⟨⟨Z158,(R Z4284 u90 90),Z158,Z158⟩,⟨Z1197,Z5242,Z1197,Z1197⟩,⟨Z2183,Z6378,Z2183,Z2183⟩,⟨(R u121 Z2962 121),Z7845,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4571,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1557,(R Z5406 u90 90),Z1557,Z1557⟩,⟨(R (R Z2320 u46 46) u61 61),Z6765,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3376⟩,⟨⟨(R u7 Z723 7),(R (R Z4792 u76 76) u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1782,Z5641,Z1782,Z1782⟩,⟨(R u57 Z2509 57),Z7082,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3665⟩,⟨⟨(R u52 Z977 52),(R (R Z5086 u84 84) u90 90),(R u52 Z977 52),(R u52 Z977 52)⟩,⟨(R u7 Z1987 7),Z5838,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R u117 Z2769 117) u125 125),(R Z7578 u28 28),(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3983 u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u52 Z989 52),(R Z5109 u84 84),(R u52 Z989 52),(R u52 Z989 52)⟩,⟨(R u7 Z1996 7),Z5852,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 (R u117 Z2806 117) 126),(R Z7592 u28 28),(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨(R Z166 u36 36),(R Z4295 u90 90),(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z1210,Z5278,Z1210,Z1210⟩,⟨Z2189,Z6406,Z2189,Z2189⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u65 Z422 65),Z4590,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1578 u27 27),(R Z5415 u90 90),(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨Z2332,Z6795,Z2332,Z2332⟩,Z3385⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z4813 u76 76),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1791,Z5650,Z1791,Z1791⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7133 u28 28),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z4127 u84 84) u90 90),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1079,(R Z5152 u84 84),Z1079,Z1079⟩,⟨(R Z2053 u36 36),Z5986,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u117 Z2852 117),Z7668,(R u117 Z2852 117),(R u117 Z2852 117)⟩⟩,⟨⟨(R u78 Z290 78),Z4390,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5335 u90 90),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2226,Z6514,Z2226,Z2226⟩,(R u121 (R u91 Z3059 91) 121)⟩,⟨⟨Z500,Z4655,Z500,Z500⟩,⟨(R u91 Z1598 91),Z5557,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u126 Z2391 126),(R Z6844 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3443⟩,⟨⟨(R u1 Z814 1),(R Z4861 u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R u100 Z1865 100) u116 116),Z5750,(R (R u100 Z1865 100) u116 116),(R (R u100 Z1865 100) u116 116)⟩,⟨(R u52 Z2619 52),Z7234,(R u52 Z2619 52),(R u52 Z2619 52)⟩,Z3737⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4184 u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1127 u94 94),(R Z5180 u84 84),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2083,Z6082,Z2083,Z2083⟩,⟨Z2876,(R Z7749 u28 28),Z2876,Z2876⟩⟩,⟨⟨(R u71 Z325 71),Z4430,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u91 Z1385 91),(R Z5367 u90 90),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2246,Z6602,Z2246,Z2246⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R Z620 u14 14),Z4722,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R u65 Z1698 65),Z5607,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2435,Z6893,Z2435,Z2435⟩,Z3545⟩,⟨⟨Z875,(R Z4884 u76 76),Z875,Z875⟩,⟨Z1928,Z5786,Z1928,Z1928⟩,⟨(R Z2664 u116 116),Z7283,(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3775⟩⟩,⟨⟨⟨Z88,Z4247,Z88,Z88⟩,⟨(R u71 Z1165 71),(R Z5206 u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6218,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u57 Z2946 57),Z7820,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z361 71),Z4463,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5391 u90 90),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u100 Z2276 100),Z6698,(R u100 Z2276 100),(R u100 Z2276 100)⟩,Z3337⟩,⟨⟨(R u78 Z687 78),(R (R Z4767 u76 76) u84 84),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u100 Z1749 100),Z5626,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6994 u28 28),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3633⟩,⟨⟨Z940,(R Z5070 u84 84),Z940,Z940⟩,⟨Z1969,Z5814,Z1969,Z1969⟩,⟨(R u52 (R Z2692 u36 36) 52),(R Z7512 u28 28),(R u52 (R Z2692 u36 36) 52),(R u52 (R Z2692 u36 36) 52)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z3995 u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1049 u53 53),(R Z5114 u84 84),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u71 Z2012 71),Z5860,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 Z2813 126),Z7598,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4306 u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1223,Z5298,Z1223,Z1223⟩,⟨Z2204,Z6434,Z2204,Z2204⟩,(R u57 Z3021 57)⟩,⟨⟨(R u65 Z430 65),Z4603,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1582,Z5511,Z1582,Z1582⟩,⟨(R Z2342 u125 125),Z6806,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3412⟩,⟨⟨(R u71 Z748 71),(R Z4830 u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1805,Z5709,Z1805,Z1805⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7183,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4138 u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1103,(R Z5159 u84 84),Z1103,Z1103⟩,⟨(R u100 Z2062 100),Z6002,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨Z2856,Z7684,Z2856,Z2856⟩⟩,⟨⟨(R u7 Z304 7),Z4400,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5341 u90 90),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2233,(R Z6534 u28 28),Z2233,Z2233⟩,(R (R Z3118 u116 116) u128 128)⟩,⟨⟨(R Z518 u27 27),Z4668,(R Z518 u27 27),(R Z518 u27 27)⟩,⟨(R u80 Z1638 80),Z5570,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨Z2402,Z6863,Z2402,Z2402⟩,Z3449⟩,⟨⟨(R u1 Z827 1),(R Z4866 u76 76),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R (R u100 Z1870 100) u116 116),Z5758,(R (R u100 Z1870 100) u116 116),(R (R u100 Z1870 100) u116 116)⟩,⟨Z2632,(R Z7252 u28 28),Z2632,Z2632⟩,Z3752⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4192 u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u7 Z1135 7),(R Z5185 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2112 121),Z6118,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2888,(R Z7754 u28 28),Z2888,Z2888⟩⟩,⟨⟨(R u71 Z329 71),Z4439,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u91 Z1390 91),(R Z5375 u90 90),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2254,Z6630,Z2254,Z2254⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨(R u78 Z628 78),(R (R (R Z4752 u76 76) u84 84) u90 90),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R u65 Z1704 65),Z5611,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2440,Z6897,Z2440,Z2440⟩,Z3564⟩,⟨⟨Z887,(R Z4889 u76 76),Z887,Z887⟩,⟨(R (R Z1949 u46 46) u54 54),Z5794,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u52 Z2670 52),Z7309,(R u52 Z2670 52),(R u52 Z2670 52)⟩,Z3799⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4260 u90 90),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1172 71),Z5228,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2164,Z6350,Z2164,Z2164⟩,⟨(R u121 Z2951 121),Z7827,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z4535,(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R u62 (R u30 Z1504 30) 62),(R Z5396 u90 90),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨(R u100 Z2285 100),Z6734,(R u100 Z2285 100),(R u100 Z2285 100)⟩,Z3353⟩,⟨⟨(R u78 Z696 78),(R Z4777 u76 76),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u100 Z1753 100),Z5632,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2485,Z7018,Z2485,Z2485⟩,Z3644⟩,⟨⟨(R u91 Z958 91),(R (R Z5078 u84 84) u90 90),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1974,Z5818,Z1974,Z1974⟩,⟨(R u117 Z2755 117),(R Z7524 u28 28),(R u117 Z2755 117),(R u117 Z2755 117)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4020 u76 76),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u117 Z1056 117),(R Z5121 u84 84),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u71 Z2019 71),Z5867,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2825,Z7623,Z2825,Z2825⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4311 u90 90),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1230 u84 84),Z5310,(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2217,Z6466,Z2217,Z2217⟩,(R u121 Z3045 121)⟩,⟨⟨Z456,Z4619,Z456,Z456⟩,⟨(R u91 Z1586 91),Z5518,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2347 u125 125),Z6811,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3422⟩,⟨⟨(R u80 (R u78 Z788 78) 80),(R Z4836 u76 76),(R u80 (R u78 Z788 78) 80),(R u80 (R u78 Z788 78) 80)⟩,⟨(R u100 Z1848 100),Z5718,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2596,Z7211,Z2596,Z2596⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4162 u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1109,(R Z5164 u84 84),Z1109,Z1109⟩,⟨(R u100 Z2069 100),Z6018,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨Z2860,Z7714,Z2860,Z2860⟩⟩,⟨⟨(R u7 Z316 7),Z4411,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u91 Z1372 91),(R Z5345 u90 90),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2237,(R Z6554 u28 28),Z2237,Z2237⟩,(R (R Z3123 u116 116) u128 128)⟩,⟨⟨(R u91 Z538 91),Z4688,(R u91 Z538 91),(R u91 Z538 91)⟩,⟨Z1659,Z5579,Z1659,Z1659⟩,⟨Z2411,Z6884,Z2411,Z2411⟩,Z3501⟩,⟨⟨(R u65 Z847 65),(R Z4870 u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1897 u53 53),Z5771,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z2656,Z7267,Z2656,Z2656⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4203,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u7 Z1143 7),(R Z5195 u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2121 121),Z6142,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2920,(R Z7765 u28 28),Z2920,Z2920⟩⟩,⟨⟨(R u71 Z333 71),Z4448,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u91 Z1427 91),(R Z5380 u90 90),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R Z2264 u36 36),Z6650,(R Z2264 u36 36),(R Z2264 u36 36)⟩,Z3317⟩,⟨⟨(R u78 Z635 78),(R (R Z4758 u76 76) u84 84),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R Z1734 u36 36),Z5617,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2448,Z6912,Z2448,Z2448⟩,Z3609⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z4896 u76 76),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1954,Z5800,Z1954,Z1954⟩,⟨(R u52 Z2677 52),Z7365,(R u52 Z2677 52),(R u52 Z2677 52)⟩,Z3822⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4274 u90 90),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1183,Z5239,Z1183,Z1183⟩,⟨Z2175,Z6366,Z2175,Z2175⟩,⟨(R u121 Z2956 121),Z7834,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z370 71),Z4562,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z5401 u90 90),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6751,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3372⟩,⟨⟨(R u7 Z719 7),(R (R Z4788 u76 76) u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1763,Z5637,Z1763,Z1763⟩,⟨(R u80 Z2495 80),Z7048,(R u80 Z2495 80),(R u80 Z2495 80)⟩,Z3651⟩,⟨⟨Z973,(R (R Z5082 u84 84) u90 90),Z973,Z973⟩,⟨(R u7 Z1981 7),Z5826,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u117 Z2764 117),Z7553,(R u117 Z2764 117),(R u117 Z2764 117)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4046 u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u117 Z1067 117),(R Z5146 u84 84),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2030,Z5958,Z2030,Z2030⟩,⟨(R Z2848 u53 53),(R Z7645 u28 28),(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨(R Z268 u14 14),Z4380,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R Z1234 u84 84),(R Z5331 u90 90),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2222,Z6498,Z2222,Z2222⟩,(R u121 Z3055 121)⟩,⟨⟨(R u78 Z484 78),Z4643,(R u78 Z484 78),(R u78 Z484 78)⟩,⟨(R u91 Z1591 91),Z5544,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u126 (R u78 Z2384 78) 126),Z6822,(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,Z3428⟩,⟨⟨(R u80 (R u78 Z800 78) 80),(R Z4854 u76 76),(R u80 (R u78 Z800 78) 80),(R u80 (R u78 Z800 78) 80)⟩,⟨(R u100 Z1855 100),Z5740,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R Z2610 u116 116),Z7223,(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3729⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4172 u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1121,(R Z5173 u84 84),Z1121,Z1121⟩,⟨(R u100 Z2074 100),Z6058,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u117 Z2865 117),Z7729,(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨(R u71 Z320 71),Z4416,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u91 Z1377 91),(R Z5350 u90 90),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2241,Z6574,Z2241,Z2241⟩,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩,⟨⟨Z555,Z4703,Z555,Z555⟩,⟨(R u65 Z1689 65),Z5599,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2427,Z6889,Z2427,Z2427⟩,Z3517⟩,⟨⟨(R u65 Z854 65),(R Z4875 u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u117 Z1914 117),Z5776,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R Z2660 u116 116),Z7277,(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4227,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1149 7),(R Z5201 u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2128 121),Z6190,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z2929 u116 116) u128 128),Z7797,(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z338 7),Z4458,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1485,(R Z5385 u90 90),Z1485,Z1485⟩,⟨Z2269,Z6670,Z2269,Z2269⟩,Z3323⟩,⟨⟨(R u80 (R u78 Z679 78) 80),(R (R Z4762 u76 76) u84 84),(R u80 (R u78 Z679 78) 80),(R u80 (R u78 Z679 78) 80)⟩,⟨(R u100 Z1740 100),Z5622,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2452,Z6948,Z2452,Z2452⟩,Z3618⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z5057 u84 84) u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1960,Z5806,Z1960,Z1960⟩,⟨(R u52 (R Z2687 u36 36) 52),Z7388,(R u52 (R Z2687 u36 36) 52),(R u52 (R Z2687 u36 36) 52)⟩,Z3830⟩⟩,⟨⟨⟨Z162,(R Z4288 u90 90),Z162,Z162⟩,⟨Z1200,Z5244,Z1200,Z1200⟩,⟨Z2185,Z6382,Z2185,Z2185⟩,(R u121 Z2963 121)⟩,⟨⟨(R u1 Z398 1),Z4582,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1563,(R Z5407 u90 90),Z1563,Z1563⟩,⟨Z2322,Z6766,Z2322,Z2322⟩,Z3378⟩,⟨⟨(R u7 Z725 7),(R (R Z4793 u76 76) u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1787 u36 36),Z5642,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u121 Z2535 121),Z7084,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3670⟩,⟨⟨(R u52 Z980 52),(R (R Z5087 u84 84) u90 90),(R u52 Z980 52),(R u52 Z980 52)⟩,⟨(R u7 Z1990 7),Z5840,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R u117 Z2770 117) u125 125),(R Z7588 u28 28),(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z3986 u76 76) u90 90),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1028,(R Z5110 u84 84),Z1028,Z1028⟩,⟨(R u7 Z1997 7),Z5854,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 (R u117 Z2807 117) 126),(R Z7593 u28 28),(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R Z4302 u90 90),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1212,Z5283,Z1212,Z1212⟩,⟨Z2194,(R Z6410 u28 28),Z2194,Z2194⟩,Z3018⟩,⟨⟨(R u65 Z424 65),Z4594,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1579 u27 27),(R Z5416 u90 90),(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨Z2334,(R Z6796 u28 28),Z2334,Z2334⟩,Z3386⟩,⟨⟨(R u71 Z742 71),(R Z4819 u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u100 Z1794 100),Z5651,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R u121 Z2547 121),(R Z7134 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4128 u84 84) u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1082,(R Z5154 u84 84),Z1082,Z1082⟩,⟨(R Z2055 u36 36),(R Z5990 u28 28),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u117 Z2853 117),Z7669,(R u117 Z2853 117),(R u117 Z2853 117)⟩⟩,⟨⟨(R u78 Z291 78),Z4391,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u121 Z1279 121),(R Z5337 u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2228,Z6518,Z2228,Z2228⟩,(R u121 (R u91 Z3060 91) 121)⟩,⟨⟨(R Z514 u27 27),Z4662,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨Z1603,Z5563,Z1603,Z1603⟩,⟨(R u126 (R u78 Z2393 78) 126),(R Z6845 u28 28),(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,Z3445⟩,⟨⟨(R u1 Z817 1),(R Z4862 u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R u100 Z1867 100) u116 116),Z5752,(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,⟨(R u52 Z2620 52),Z7241,(R u52 Z2620 52),(R u52 Z2620 52)⟩,Z3738⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4188 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1128 u94 94),(R Z5181 u84 84),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u57 Z2086 57),Z6086,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2878,(R Z7750 u28 28),Z2878,Z2878⟩⟩,⟨⟨(R u71 Z326 71),Z4434,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u91 Z1386 91),(R Z5371 u90 90),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2248,Z6614,Z2248,Z2248⟩,Z3254⟩,⟨⟨(R Z621 u14 14),Z4724,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u65 Z1700 65),Z5608,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2437,Z6894,Z2437,Z2437⟩,Z3546⟩,⟨⟨Z877,(R Z4886 u76 76),Z877,Z877⟩,⟨Z1931,Z5788,Z1931,Z1931⟩,⟨Z2665,Z7286,Z2665,Z2665⟩,Z3776⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4251,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1167 71),(R Z5207 u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6250,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u57 Z2947 57),Z7822,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z4464,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5392 u90 90),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u100 Z2279 100),Z6713,(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3341⟩,⟨⟨(R u80 (R u78 Z689 78) 80),(R (R Z4768 u76 76) u90 90),(R u80 (R u78 Z689 78) 80),(R u80 (R u78 Z689 78) 80)⟩,⟨(R u100 Z1750 100),Z5629,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),(R Z6997 u28 28),(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,Z3635⟩,⟨⟨(R Z941 u27 27),(R Z5071 u84 84),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1971,Z5815,Z1971,Z1971⟩,⟨(R u117 Z2748 117),Z7513,(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z3998 u76 76),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1051,(R Z5117 u84 84),Z1051,Z1051⟩,⟨(R u71 Z2013 71),Z5861,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 Z2815 126),Z7613,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4307 u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1224,Z5300,Z1224,Z1224⟩,⟨Z2207,Z6450,Z2207,Z2207⟩,(R u57 Z3029 57)⟩,⟨⟨(R u65 Z431 65),Z4614,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1583,Z5512,Z1583,Z1583⟩,⟨(R Z2344 u125 125),Z6807,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3413⟩,⟨⟨(R u71 Z749 71),(R Z4831 u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1817,Z5710,Z1817,Z1817⟩,⟨Z2560,Z7204,Z2560,Z2560⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4140 u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1105,(R Z5160 u84 84),Z1105,Z1105⟩,⟨Z2064,Z6006,Z2064,Z2064⟩,⟨Z2857,(R Z7690 u28 28),Z2857,Z2857⟩⟩,⟨⟨(R u7 Z306 7),Z4402,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u91 Z1368 91),(R Z5342 u90 90),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2234,(R Z6538 u28 28),Z2234,Z2234⟩,(R (R Z3119 u116 116) u128 128)⟩,⟨⟨(R Z519 u27 27),Z4670,(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R u80 Z1640 80),Z5572,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2404,Z6866,Z2404,Z2404⟩,Z3491⟩,⟨⟨(R u65 Z840 65),(R Z4867 u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1871,Z5759,Z1871,Z1871⟩,⟨Z2651,(R Z7253 u28 28),Z2651,Z2651⟩,Z3753⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4198,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u7 Z1137 7),(R Z5186 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2115 121),Z6126,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u52 Z2897 52),(R Z7759 u28 28),(R u52 Z2897 52),(R u52 Z2897 52)⟩⟩,⟨⟨(R u71 Z330 71),Z4440,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u91 Z1391 91),(R Z5376 u90 90),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2255,Z6634,Z2255,Z2255⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨(R u78 Z629 78),(R (R Z4754 u76 76) u84 84),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1706,Z5612,Z1706,Z1706⟩,⟨Z2443,Z6898,Z2443,Z2443⟩,Z3568⟩,⟨⟨Z897,(R Z4891 u76 76),Z897,Z897⟩,⟨Z1951,Z5796,Z1951,Z1951⟩,⟨(R u52 Z2671 52),(R Z7322 u28 28),(R u52 Z2671 52),(R u52 Z2671 52)⟩,Z3800⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4262 u90 90),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1174 71),Z5233,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2166,Z6354,Z2166,Z2166⟩,⟨(R u121 Z2952 121),Z7829,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z366 71),Z4548,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u62 (R u30 Z1507 30) 62),(R Z5397 u90 90),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R Z2291 u76 76),Z6735,(R Z2291 u76 76),(R Z2291 u76 76)⟩,Z3355⟩,⟨⟨(R (R u78 Z703 78) u94 94),(R Z4782 u76 76),(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨(R u100 Z1754 100),Z5633,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u80 Z2487 80),Z7023,(R u80 Z2487 80),(R u80 Z2487 80)⟩,Z3645⟩,⟨⟨(R u91 Z961 91),(R (R Z5079 u84 84) u90 90),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1975,Z5821,Z1975,Z1975⟩,⟨(R u117 Z2757 117),(R Z7527 u28 28),(R u117 Z2757 117),(R u117 Z2757 117)⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4031 u76 76),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u117 Z1058 117),(R Z5122 u84 84),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u71 Z2021 71),Z5868,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2830,Z7627,Z2830,Z2830⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4370,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1231 u84 84),(R Z5327 u90 90),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2219,Z6474,Z2219,Z2219⟩,(R u121 Z3046 121)⟩,⟨⟨(R Z461 u14 14),Z4631,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1588,Z5519,Z1588,Z1588⟩,⟨(R u126 Z2377 126),Z6812,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3424⟩,⟨⟨(R u80 Z794 80),(R Z4850 u76 76),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨(R u100 Z1849 100),Z5723,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨Z2605,Z7216,Z2605,Z2605⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4168 u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1112,(R Z5166 u84 84),Z1112,Z1112⟩,⟨Z2070,Z6030,Z2070,Z2070⟩,⟨(R u117 Z2862 117),Z7715,(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R u7 Z317 7),Z4412,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u91 Z1373 91),(R Z5346 u90 90),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2238,(R Z6558 u28 28),Z2238,Z2238⟩,(R u126 Z3204 126)⟩,⟨⟨(R Z541 u76 76),Z4692,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u1 Z1663 1),Z5580,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2413,Z6885,Z2413,Z2413⟩,Z3503⟩,⟨⟨(R u65 Z849 65),(R Z4871 u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u117 Z1900 117),Z5772,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2657,Z7272,Z2657,Z2657⟩,Z3757⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4211,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1145 7),(R Z5198 u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2123 121),Z6154,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R Z2925 u116 116) u128 128),Z7776,(R (R Z2925 u116 116) u128 128),(R (R Z2925 u116 116) u128 128)⟩⟩,⟨⟨Z334,Z4450,Z334,Z334⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5381 u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R Z2266 u36 36),Z6654,(R Z2266 u36 36),(R Z2266 u36 36)⟩,Z3318⟩,⟨⟨Z641,(R (R Z4759 u76 76) u84 84),Z641,Z641⟩,⟨(R Z1735 u36 36),Z5618,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2449,Z6913,Z2449,Z2449⟩,Z3610⟩,⟨⟨(R Z913 u84 84),(R Z4901 u76 76),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1955,Z5802,Z1955,Z1955⟩,⟨(R u52 Z2679 52),Z7373,(R u52 Z2679 52),(R u52 Z2679 52)⟩,Z3823⟩⟩,⟨⟨⟨Z141,(R Z4278 u90 90),Z141,Z141⟩,⟨Z1193,Z5240,Z1193,Z1193⟩,⟨Z2177,Z6370,Z2177,Z2177⟩,⟨(R u121 Z2957 121),Z7837,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z387,Z4566,Z387,Z387⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z5403 u90 90),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6754 u28 28),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3373⟩,⟨⟨(R u7 Z720 7),(R (R Z4789 u76 76) u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1765,Z5638,Z1765,Z1765⟩,⟨(R u80 Z2498 80),Z7049,(R u80 Z2498 80),(R u80 Z2498 80)⟩,Z3661⟩,⟨⟨(R u52 Z974 52),(R (R Z5083 u84 84) u90 90),(R u52 Z974 52),(R u52 Z974 52)⟩,⟨(R u7 Z1984 7),Z5827,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R u117 Z2766 117) u125 125),(R Z7568 u28 28),(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4122 u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1070,(R Z5148 u84 84),Z1070,Z1070⟩,⟨Z2032,Z5962,Z2032,Z2032⟩,⟨(R Z2849 u53 53),(R Z7647 u28 28),(R Z2849 u53 53),(R Z2849 u53 53)⟩⟩,⟨⟨(R Z269 u14 14),Z4382,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1235,(R Z5332 u90 90),Z1235,Z1235⟩,⟨Z2223,Z6502,Z2223,Z2223⟩,(R u121 Z3056 121)⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z4644,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u91 Z1592 91),Z5548,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u126 Z2386 126),(R Z6829 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3430⟩,⟨⟨(R u80 Z804 80),(R Z4856 u76 76),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R u100 Z1857 100),Z5741,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2611,Z7224,Z2611,Z2611⟩,Z3732⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4179 u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1123 u94 94),(R Z5175 u84 84),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u100 Z2075 100),(R Z6062 u28 28),(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R u117 Z2866 117),(R Z7737 u28 28),(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨(R u71 Z321 71),Z4418,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u91 Z1378 91),(R Z5351 u90 90),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2242,Z6582,Z2242,Z2242⟩,Z3211⟩,⟨⟨Z561,Z4704,Z561,Z561⟩,⟨(R u65 Z1692 65),Z5601,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2428,Z6890,Z2428,Z2428⟩,Z3519⟩,⟨⟨(R u65 Z856 65),(R Z4876 u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1919,Z5777,Z1919,Z1919⟩,⟨(R Z2661 u116 116),Z7278,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4231,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u71 Z1158 71),(R Z5202 u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2131,(R Z6194 u28 28),Z2131,Z2131⟩,⟨(R (R Z2930 u116 116) u128 128),Z7803,(R (R Z2930 u116 116) u128 128),(R (R Z2930 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z340 7),Z4459,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1487,(R Z5387 u90 90),Z1487,Z1487⟩,⟨(R u100 Z2270 100),Z6674,(R u100 Z2270 100),(R u100 Z2270 100)⟩,Z3326⟩,⟨⟨(R u80 (R u78 Z680 78) 80),(R (R Z4763 u76 76) u84 84),(R u80 (R u78 Z680 78) 80),(R u80 (R u78 Z680 78) 80)⟩,⟨(R u100 Z1741 100),Z5623,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2453,(R Z6961 u28 28),Z2453,Z2453⟩,Z3619⟩,⟨⟨Z921,(R Z5059 u84 84),Z921,Z921⟩,⟨Z1962,Z5808,Z1962,Z1962⟩,⟨(R u52 (R Z2689 u36 36) 52),Z7490,(R u52 (R Z2689 u36 36) 52),(R u52 (R Z2689 u36 36) 52)⟩,Z3833⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4291 u90 90),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1203,Z5245,Z1203,Z1203⟩,⟨Z2186,Z6386,Z2186,Z2186⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨(R u65 Z415 65),Z4583,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1569,(R Z5409 u90 90),Z1569,Z1569⟩,⟨Z2323,Z6772,Z2323,Z2323⟩,Z3380⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R (R Z4796 u76 76) u90 90),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R Z1788 u36 36),Z5644,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7096,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3671⟩,⟨⟨Z982,(R Z5102 u84 84),Z982,Z982⟩,⟨(R u7 Z1992 7),Z5841,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z7589 u28 28),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩,Z3885⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29839 ok29839)
