import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1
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
private def s17949 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 9150566945342316298294) (lf 155653) (lf 155653)) (lf 483357) (lf 62129856913489) (lf 123155503644696)) (node (node (lf 5436088337) (lf 128657893703776) (lf 5436088337) (lf 5436088337)) (lf 13960323274) (lf 17114775790) (lf 7822239228152575868956)) (node (node (lf 2617548835) (lf 9372063008604333998182) (lf 2617548835) (lf 2617548835)) (lf 1745049) (lf 3195205) (lf 15301640232)) (node (node (lf 95119232770189) (lf 101166076379172) (lf 95119232770189) (lf 95119232770189)) (lf 135805189808295) (lf 3187075) (lf 1008908577555300404))) (node (node (node (lf 1409359877) (lf 136351925076026) (lf 1409359877) (lf 1409359877)) (lf 1017928978064261315) (lf 974931) (lf 8855392002071987912728)) (node (node (lf 46732801187861) (lf 136355548954736) (lf 46732801187861) (lf 46732801187861)) (lf 53331750395921) (lf 3211529) (lf 117658213859356)) (node (node (lf 55528357437477) (lf 101164197068808) (lf 55528357437477) (lf 55528357437477)) (lf 69825364451415) (lf 3391829) (lf 1144031961552699432)) (node (node (lf 1450033) (lf 1044928579018407978) (lf 1450033) (lf 1450033)) (lf 66527500738601) (lf 327687) (lf 981896874993221684))) (node (node (node (lf 188423) (lf 125358016593996) (lf 188423) (lf 188423)) (lf 15503909063) (lf 8121147479) (lf 8634103130781108699160)) (node (node (lf 18143619768341) (lf 9150566961834990714964) (lf 18143619768341) (lf 18143619768341)) (lf 14430150867) (lf 3227927) (lf 8412679153700431380508)) (node (node (lf 15436406946) (lf 828759098391920660) (lf 15436406946) (lf 15436406946)) (lf 15369789635) (lf 3490145) (lf 1117024657037197352)) (node (node (lf 12282388627) (lf 1044943977549987910) (lf 12282388627) (lf 12282388627)) (lf 1630363545429098538) (lf 8412417942723020161048) (lf 1117015860944044084))) (node (node (node (lf 95118293049477) (lf 123159664394326) (lf 95118293049477) (lf 95118293049477)) (lf 129207314784459) (lf 16577650871) (lf 94568469331996)) (node (node (lf 1794195) (lf 9371981935014948159574) (lf 1794195) (lf 1794195)) (lf 14295908500) (lf 3211569) (lf 426024)) (node (node (lf 1400875) (lf 101166881308704) (lf 1400875) (lf 1400875)) (lf 15571132580) (lf 3285391) (lf 126455380754476)) (node (lf 1107986675685277862) (lf 62129856897071) (lf 6862963498122637312024) (lf 117659958689846)))) (node (node (node (node (lf 548875) (lf 8855464076158700388406) (lf 548875) (lf 548875)) (lf 1423169371576303644) (lf 1657386792662138928) (lf 131951596797976)) (node (node (lf 12013707411) (lf 126459138850916) (lf 12013707411) (lf 12013707411)) (lf 5436465223) (lf 2040049) (lf 9150404801462079504412)) (node (node (lf 12013838499) (lf 101164196741128) (lf 12013838499) (lf 12013838499)) (lf 1794139) (lf 3211591) (lf 16643981352)) (node (node (lf 95119165653132) (lf 8560081975002093977638) (lf 95119165653132) (lf 95119165653132)) (lf 9076843046387410583718) (lf 3383707) (lf 13690830900))) (node (node (node (lf 2483134469) (lf 8412679170193105797178) (lf 2483134469) (lf 2483134469)) (lf 55530505150469) (lf 679987) (lf 8486466127796380549144)) (node (node (lf 86321931657349) (lf 9150539935839179931724) (lf 86321931657349) (lf 86321931657349)) (lf 15101206733) (lf 3178765) (lf 126454307012636)) (node (node (lf 125905692565667) (lf 1044936277747367944) (lf 125905692565667) (lf 125905692565667)) (lf 193520556818464) (lf 3359063) (lf 1026943867054456872)) (node (node (lf 11215841098488869093392) (lf 1071957878195994672) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 132506789404901) (lf 12214255623) (lf 1026937269984591924))) (node (node (node (lf 9739988966106397196292) (lf 136353133035596) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 1630345) (lf 8523800631) (lf 8855473066865280729112)) (node (node (lf 1261021641035644936) (lf 9150611997831264501844) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 14430134467) (lf 3244321) (lf 8486484144393913319452)) (node (node (lf 26940786663461) (lf 1044936278552674324) (lf 26940786663461) (lf 26940786663461)) (lf 15504007331) (lf 3424613) (lf 1026915279751774252)) (node (node (lf 3557187621) (lf 1044949475108126800) (lf 3557187621) (lf 3557187621)) (lf 131407411765419) (lf 83566373699608) (lf 1080990361923141684))) (node (node (node (lf 94568470126724) (lf 131955757547606) (lf 94568470126724) (lf 94568470126724)) (lf 128657491853515) (lf 206716307161192) (lf 8264916049926136627228)) (node (node (lf 1286173) (lf 8486511200076538052698) (lf 1286173) (lf 1286173)) (lf 12618104422856248672326) (lf 3506485) (lf 126450682724392)) (node (node (lf 129204227498147) (lf 111063023042592) (lf 129204227498147) (lf 129204227498147)) (lf 57731273252903) (lf 3482023) (lf 139649520484396)) (node (lf 135252212596902) (lf 69826438291535) (lf 819738698689445912) (lf 126456051843126)))) (node (node (node (node (lf 1335429) (lf 116560715481146) (lf 1335429) (lf 1335429)) (lf 1432213954964701230) (lf 16175194289) (lf 8412634115505134338072)) (node (node (lf 1220629) (lf 139653278580836) (lf 1220629) (lf 1220629)) (lf 6375989323) (lf 3162371) (lf 7896044218846057807900)) (node (node (lf 15235080355) (lf 6493992579054663139336) (lf 15235080355) (lf 15235080355)) (lf 190221619183690) (lf 3244363) (lf 1117004865827602472)) (node (node (lf 4228259887) (lf 909828290939273254) (lf 4228259887) (lf 4228259887)) (lf 62129454243941) (lf 10200743943) (lf 15033172020))) (node (node (node (lf 9463472261) (lf 8855464078357723643962) (lf 9463472261) (lf 9463472261)) (lf 11953940565911115702276) (lf 2023603) (lf 8265123213309972791320)) (node (node (lf 954848893111279762) (lf 9150611993433217990732) (lf 954848893111279762) (lf 954848893111279762)) (lf 1728595) (lf 3162383) (lf 139648446742556)) (node (node (lf 125355399856260) (lf 101164465504268) (lf 125355399856260) (lf 125355399856260)) (lf 6913040483) (lf 3391835) (lf 1035953265466703912)) (node (node (lf 1966257) (lf 114361557975102) (lf 1966257) (lf 1966257)) (lf 16712016103) (lf 13690830855) (lf 1035945568885194804))) (node (node (node (lf 10201669764) (lf 123159530176596) (lf 10201669764) (lf 10201669764)) (lf 15638077577) (lf 17114800375) (lf 774704900767809564)) (node (node (lf 12416393353) (lf 9150666041026793046100) (lf 12416393353) (lf 12416393353)) (lf 8043744303020015894674) (lf 3309863) (lf 9371954881531346681884)) (node (node (lf 57727649128487) (lf 101166478606358) (lf 57727649128487) (lf 57727649128487)) (lf 57731139018789) (lf 3359079) (lf 102266124582956)) (node (node (lf 1499191) (lf 1071984267011932264) (lf 1499191) (lf 1499191)) (lf 129207784521898) (lf 963853888912687128) (lf 102266795671606))) (node (node (node (lf 1140957193) (lf 125358956118106) (lf 1140957193) (lf 1140957193)) (lf 44535388921925) (lf 2039993) (lf 819740897712701468)) (node (node (lf 1946329101) (lf 9372063002007264231514) (lf 1946329101) (lf 1946329101)) (lf 15101255893) (lf 3424567) (lf 1116992771199516712)) (node (node (lf 1053944578930204834) (lf 6494001601647080685604) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 108203214755541699262988326) (lf 3506547) (lf 9150666019036560490540)) (node (lf 136351858475160) (lf 132507192090855) (lf 100065759117336) (lf 139650191573046)))) (node (node (node (node (lf 1597603) (lf 125356808634426) (lf 1597603) (lf 1597603)) (lf 5033746499) (lf 132506789224625) (lf 9150503878454858579992)) (node (node (lf 46731190542357) (lf 139653412798566) (lf 46731190542357) (lf 46731190542357)) (lf 1712209) (lf 3482023) (lf 8855274910680699322396)) (node (node (lf 1351717) (lf 828753600028393480) (lf 1351717) (lf 1351717)) (lf 53332690034767) (lf 3178833) (lf 1144030862041055272)) (node (node (lf 7449468971) (lf 1071957877524906022) (lf 7449468971) (lf 7449468971)) (lf 62129454243881) (lf 1035911484024225799) (lf 16107044916))) (node (node (node (lf 11074117765) (lf 116561923440716) (lf 11074117765) (lf 11074117765)) (lf 12027664488512300269574) (lf 135255098540210) (lf 9150566928849641881624)) (node (node (lf 47832447000599) (lf 8043744303011894837332) (lf 47832447000599) (lf 47832447000599)) (lf 6107619411) (lf 3293455) (lf 8855392004271011168284)) (node (node (lf 56628540203047) (lf 1044936278015803404) (lf 56628540203047) (lf 56628540203047)) (lf 7181492323) (lf 3318163) (lf 1053968763756265512)) (node (node (lf 3959873587) (lf 111063023042628) (lf 3959873587) (lf 3959873587)) (lf 1925227) (lf 15704342539) (lf 1026940568519524404))) (node (node (node (lf 1155085) (lf 131955623329876) (lf 1155085) (lf 1155085)) (lf 58829979623499) (lf 17114783959) (lf 1008892084880736284)) (node (node (lf 12550643859) (lf 8412724221582542372950) (lf 12550643859) (lf 12550643859)) (lf 186922681647124) (lf 3260715) (lf 9150666010240467468316)) (node (node (lf 57727112224777) (lf 12348801046) (lf 57727112224777) (lf 57727112224777)) (lf 1603338648727093284) (lf 3391851) (lf 117659287601196)) (node (lf 11437512780695877238806) (lf 62129856929871) (lf 1053925882802274328) (lf 8412553067204515938358))) (node (node (node (lf 2214731785) (lf 136354072559706) (lf 2214731785) (lf 2214731785)) (lf 1495239061920104516) (lf 1720444884563640414) (lf 1026906483658752028)) (node (node (lf 53328528744465) (lf 8855473108646722584676) (lf 53328528744465) (lf 53328528744465)) (lf 2040023) (lf 3309887) (lf 14227767336)) (node (node (lf 26941055131661) (lf 8560081973902582349860) (lf 26941055131661) (lf 26941055131661)) (lf 131407143526567) (lf 3424633) (lf 1026920777309929524)) (node (lf 12550824107) (lf 131957436268774) (lf 8486340027006813945880) (lf 8486466144289054965814))))) (node (node (node (node (node (lf 286725) (lf 8412724203990356328502) (lf 286725) (lf 286725)) (lf 434221) (lf 62129856913457) (lf 125354526933016)) (node (node (lf 5436219409) (lf 131956428636256) (lf 5436219409) (lf 5436219409)) (lf 13758972044) (lf 2089209) (lf 8264961085922410414108)) (node (node (lf 2886000675) (lf 9150666053121420951658) (lf 2886000675) (lf 2886000675)) (lf 1843353) (lf 3227973) (lf 15435874344)) (node (node (lf 97318390243469) (lf 1044936279626416164) (lf 97318390243469) (lf 97318390243469)) (lf 9076870068535266394310) (lf 3219847) (lf 1026922976333217844))) (node (node (node (lf 2483101701) (lf 139650460008506) (lf 2483101701) (lf 2483101701)) (lf 55530505150531) (lf 974899) (lf 8043744270026546003992)) (node (node (lf 83417800140907063963435012) (lf 139654083887216) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 62128917192721) (lf 3227913) (lf 119857237147676)) (node (node (lf 55528894308389) (lf 101164197117960) (lf 55528894308389) (lf 55528894308389)) (lf 1843297) (lf 3424597) (lf 1008926169741606952)) (node (node (lf 62125695688745) (lf 101166881423408) (lf 62125695688745) (lf 62125695688745)) (lf 66528037642281) (lf 327691) (lf 1008918473160097844))) (node (node (node (lf 319495) (lf 126457528238156) (lf 319495) (lf 319495)) (lf 126458200121538) (lf 8121147447) (lf 8855464059666025971736)) (node (node (lf 13745439023113) (lf 8486529211176512684116) (lf 13745439023113) (lf 13745439023113)) (lf 14698586323) (lf 3277079) (lf 8634040082585348653084)) (node (node (lf 126456052375714) (lf 101165002375188) (lf 126456052375714) (lf 126456052375714)) (lf 15369789603) (lf 3514795) (lf 11543150636)) (node (node (lf 12550824099) (lf 1071965575314260038) (lf 12550824099) (lf 12550824099)) (lf 1630363545428901930) (lf 8486204919017992585240) (lf 1144037459110920244))) (node (node (node (lf 112710479093893) (lf 125358687682646) (lf 112710479093893) (lf 112710479093893)) (lf 129207314768067) (lf 9372063017957162926262) (lf 7822194192156302082076)) (node (node (lf 1794235) (lf 9150666042126304673878) (lf 1794235) (lf 1794235)) (lf 1761367) (lf 3244337) (lf 116553870114856)) (node (node (lf 90067113590792198824411146) (lf 12348538912) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 1892455) (lf 3309935) (lf 128654404042796)) (node (lf 135252279746738) (lf 69826438324327) (lf 94568200896536) (lf 119858981978166)))) (node (node (node (node (lf 548883) (lf 9371981917422762115126) (lf 548883) (lf 548883)) (lf 69823216705591) (lf 1657386792259289136) (lf 136349643374616)) (node (node (lf 14161191059) (lf 128658162139236) (lf 14161191059) (lf 14161191059)) (lf 6376005711) (lf 2040033) (lf 102265050841116)) (node (node (lf 15235063971) (lf 738665108095631368) (lf 15235063971) (lf 15235063971)) (lf 1558297154224275530) (lf 3227975) (lf 17046683688)) (node (node (lf 96768634421388) (lf 101166210334758) (lf 96768634421388) (lf 96768634421388)) (lf 9076870068535266164902) (lf 3408255) (lf 14227767348))) (node (node (node (lf 4630618117) (lf 9150548933142830039098) (lf 4630618117) (lf 4630618117)) (lf 11953868503918561476612) (lf 1666396739890462770) (lf 8634040080386325397528)) (node (node (lf 117108525703317) (lf 9371927886321861476428) (lf 117108525703317) (lf 117108525703317)) (lf 16174948557) (lf 3195149) (lf 128653330300956)) (node (node (lf 125905692565637) (lf 101164465176588) (lf 125905692565637) (lf 125905692565637)) (lf 193520556703776) (lf 3424599) (lf 1035951066443415592)) (node (node (lf 91882494582086001678942224) (lf 12348588094) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 136904835916005) (lf 12214255627) (lf 1080980466318344244))) (node (node (node (lf 9740061023700435124228) (lf 139651667968076) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 15637995657) (lf 7986798679) (lf 9371981900930087698456)) (node (node (lf 1261025489527668744) (lf 9371972926716181774420) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 14430134419) (lf 3277089) (lf 8634058096983858167836)) (node (node (lf 22542605918217) (lf 12348293142) (lf 22542605918217) (lf 22542605918217)) (lf 15772442819) (lf 3457381) (lf 1035922479140732972)) (node (node (lf 3557187605) (lf 1071971072872398928) (lf 3557187605) (lf 3557187605)) (lf 129207851638955) (lf 837753097467265048) (lf 1144040757645852724))) (node (node (node (lf 112160656171140) (lf 136353804124246) (lf 112160656171140) (lf 112160656171140)) (lf 1053962173263995074) (lf 25233924214) (lf 8412490002516081475612)) (node (node (lf 18143888187405) (lf 9150593986731289870426) (lf 18143888187405) (lf 18143888187405)) (lf 12618104422856248672278) (lf 3522869) (lf 131948911951912)) (node (node (lf 129205167038635) (lf 114361557975072) (lf 129205167038635) (lf 129205167038635)) (lf 61029808136231) (lf 3359091) (lf 8043744281021662281772)) (node (lf 16644513974) (lf 69826438291503) (lf 10200973336) (lf 128655075131446)))) (node (node (node (node (lf 1597573) (lf 117660227125306) (lf 1597573) (lf 1597573)) (lf 1597507) (lf 132507191877809) (lf 8486421091800106762264)) (node (node (lf 29138736029715) (lf 128658296356966) (lf 29138736029715) (lf 29138736029715)) (lf 6375989319) (lf 3195139) (lf 8043618171436002656284)) (node (node (lf 12013887651) (lf 828752500516749320) (lf 12013887651) (lf 12013887651)) (lf 14698569931) (lf 3391821) (lf 1144026463994478632)) (node (node (lf 7449485359) (lf 936849888703545382) (lf 7449485359) (lf 7449485359)) (lf 66527500755045) (lf 10200743947) (lf 15301640244))) (node (node (node (lf 10000343173) (lf 8855473085556978401338) (lf 10000343173) (lf 10000343173)) (lf 1630279) (lf 1859795) (lf 8412697165899917639704)) (node (node (lf 954846693886673028) (lf 8855473095452583051340) (lf 954846693886673028) (lf 954846693886673028)) (lf 5839167571) (lf 3211535) (lf 8412670146501176623132)) (node (node (lf 125355869642884) (lf 101164465553420) (lf 125355869642884) (lf 125355869642884)) (lf 7181475939) (lf 3440987) (lf 1080989262411497512)) (node (node (lf 16107577516) (lf 12348801086) (lf 16107577516) (lf 16107577516)) (lf 16175145189) (lf 14362001415) (lf 1080981565829988404))) (node (node (node (lf 106507) (lf 125358553464916) (lf 106507) (lf 106507)) (lf 1908873) (lf 16712130791) (lf 85765396955164)) (node (node (lf 1286291) (lf 8412697199984778100822) (lf 1286291) (lf 1286291)) (lf 1744981) (lf 3326247) (lf 8486529180390187106332)) (node (node (lf 57727112241161) (lf 101166881308694) (lf 57727112241161) (lf 57727112241161)) (lf 1603338648727339076) (lf 3408231) (lf 8412553061706957799468)) (node (node (lf 34638307581975) (lf 111055641018430) (lf 34638307581975) (lf 34638307581975)) (lf 1957999) (lf 981868287690604568) (lf 7527109351664846848054))) (node (node (node (lf 2214731789) (lf 126458467762266) (lf 2214731789) (lf 2214731789)) (lf 44535388921869) (lf 16712016057) (lf 10469408796)) (node (node (lf 10537312397) (lf 8486529217773582450784) (lf 10537312397) (lf 10537312397)) (lf 1761493) (lf 3178813) (lf 12482723880)) (node (node (lf 128655344099490) (lf 828753601907441700) (lf 128655344099490) (lf 128655344099490)) (lf 131407277777095) (lf 3252619) (lf 12214255668)) (node (lf 16644513944) (lf 140203907735783) (lf 7822239225953552613400) (lf 9150503894947532996662)))) (node (node (node (node (lf 106663500726404) (lf 126456320278586) (lf 106663500726404) (lf 106663500726404)) (lf 13624729795) (lf 16174948529) (lf 9371864807339775852568)) (node (node (lf 29138736029701) (lf 131957099724906) (lf 29138736029701) (lf 29138736029701)) (lf 53331750412365) (lf 3514795) (lf 9371783744745506291740)) (node (node (lf 55528088969251) (lf 8560036922513145774088) (lf 55528088969251) (lf 55528088969251)) (lf 69825498701915) (lf 3244369) (lf 981902372551442472)) (node (node (lf 4228243495) (lf 101166478770218) (lf 4228243495) (lf 4228243495)) (lf 66527500754985) (lf 1143997876691730439) (lf 16643981364))) (node (node (node (lf 11074183301) (lf 117661435084876) (lf 11074183301) (lf 11074183301)) (lf 12027736546106338197510) (lf 2023543) (lf 9371927857734559154200)) (node (node (lf 10256632912558071889926) (lf 8265105231896812109908) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 5839151171) (lf 3227925) (lf 9150539909450900865052)) (node (node (lf 88859811084653856798556166) (lf 101165002047508) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 7181459523) (lf 3375457) (lf 1080990361923141672)) (node (node (lf 3691405347) (lf 114361557975108) (lf 3691405347) (lf 3691405347)) (lf 61030076801067) (lf 6715317487938654404632) (lf 1117012562409111604))) (node (node (node (lf 80999653353768227677749252) (lf 136353669906516) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 99740291179273090748661770) (lf 17114783927) (lf 1080949679992406044)) (node (node (lf 14698127507) (lf 8486511197877514797142) (lf 14698127507) (lf 14698127507)) (lf 1531270608053633044) (lf 3309867) (lf 11543085096)) (node (node (lf 57727649128457) (lf 127555697704982) (lf 57727649128457) (lf 57727649128457)) (lf 15571132642) (lf 3441003) (lf 119858310889516)) (node (lf 101717107957927) (lf 62129856929839) (lf 1116976278524985368) (lf 9150422830154240180278))) (node (node (node (lf 3288473609) (lf 139652607492186) (lf 3288473609) (lf 3288473609)) (lf 1495239061920104460) (lf 1720444884563640382) (lf 1035913683047710748)) (node (node (lf 1297054836503805968) (lf 9150621013826612281444) (lf 1297054836503805968) (lf 1297054836503805968)) (lf 1761433) (lf 3350935) (lf 14362001448)) (node (node (lf 26941055082509) (lf 101166076117028) (lf 26941055082509) (lf 26941055082509)) (lf 127008828350631) (lf 3449251) (lf 1116992771199516724)) (node (lf 12550815914) (lf 139654084813034) (lf 112160387203096) (lf 8855401025763917086774))))) (node (node (node (node (node (lf 548869) (lf 9150593966940080570422) (lf 548869) (lf 548869)) (lf 434205) (lf 62129454063665) (lf 126454038577176)) (node (node (lf 1543675923) (lf 136354475212896) (lf 1543675923) (lf 1543675923)) (lf 13960323212) (lf 2089201) (lf 8412535038512355262492)) (node (node (lf 11208532131) (lf 828739306377019400) (lf 11208532131) (lf 11208532131)) (lf 2039961) (lf 3342661) (lf 15704342568)) (node (node (lf 96768634470564) (lf 828755801064947750) (lf 96768634470564) (lf 96768634470564)) (lf 9076870068535266394278) (lf 3416479) (lf 1035930175722176564))) (node (node (node (lf 4630585349) (lf 9150539925943575281722) (lf 4630585349) (lf 4630585349)) (lf 55531042021443) (lf 811091) (lf 8265105198911463276568)) (node (node (lf 86321931657363) (lf 139654620758136) (lf 86321931657363) (lf 86321931657363)) (lf 12396644407632502292496) (lf 3260681) (lf 123155772080156)) (node (node (lf 55528894341157) (lf 936849886690279432) (lf 55528894341157) (lf 55528894341157)) (lf 53332689952801) (lf 3473749) (lf 1035947767908483112)) (node (node (lf 62125695672361) (lf 936849889374634032) (lf 62125695672361) (lf 62125695672361)) (lf 13282160193960349040680) (lf 425991) (lf 1026932871938015284))) (node (node (node (lf 581639) (lf 128656551526476) (lf 581639) (lf 581639)) (lf 1712327) (lf 8523800679) (lf 9371972893730832941080)) (node (node (lf 18143619768329) (lf 8634103163766457532500) (lf 18143619768329) (lf 18143619768329)) (lf 14295916739) (lf 3490073) (lf 9150548916650155622428)) (node (node (lf 15436529831) (lf 891813891221798932) (lf 15436529831) (lf 15436529831)) (lf 15772475619) (lf 3375461) (lf 954857684640104492)) (node (node (lf 12550824083) (lf 936859785516154954) (lf 12550824083) (lf 12550824083)) (lf 1630361895557480490) (lf 8855139800492854706200) (lf 1117018059967332404))) (node (node (node (lf 112711552835717) (lf 126458199326806) (lf 112711552835717) (lf 112711552835717)) (lf 119860459299010) (lf 2039929) (lf 7895981168451274506268)) (node (node (lf 14698373267) (lf 9372062999808240975958) (lf 14698373267) (lf 14698373267)) (lf 47834326425623) (lf 3391797) (lf 119852807651368)) (node (node (lf 90068884478223274941366282) (lf 12348588064) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 61029942616135) (lf 3342703) (lf 131952938975276)) (node (lf 1107986675685277862) (lf 61030076833871) (lf 8412490000317058220056) (lf 123157516910646)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9150666024534118629430) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 69823216672815) (lf 16175194345) (lf 139648178307096)) (node (node (lf 1466515) (lf 131956697071716) (lf 1466515) (lf 1466515)) (lf 7449747535) (lf 1974497) (lf 7527109337371195686940)) (node (node (lf 11476983971) (lf 101164196823048) (lf 11476983971) (lf 11476983971)) (lf 190221820584018) (lf 3260743) (lf 954875276826345512)) (node (node (lf 3288719403) (lf 101166210383910) (lf 3288719403) (lf 3288719403)) (lf 9076870067985174806694) (lf 3441023) (lf 14362001460))) (node (node (node (lf 4630683653) (lf 8265123232001670463546) (lf 4630683653) (lf 4630683653)) (lf 11953940561512599404548) (lf 2023651) (lf 9150548914451132366872)) (node (node (lf 117108525670533) (lf 8486529206778466173004) (lf 117108525670533) (lf 117108525670533)) (lf 16175079633) (lf 3244301) (lf 131951865233436)) (node (node (lf 94569074278532) (lf 101164465258508) (lf 94569074278532) (lf 94569074278532)) (lf 1843409) (lf 3490135) (lf 1117015860944044072)) (node (node (lf 1450156) (lf 108863999754302) (lf 1450156) (lf 1450156)) (lf 15638257893) (lf 12482723847) (lf 981902372551442484))) (node (node (node (lf 9740061028098481635332) (lf 117661971955796) (lf 9740061028098481635332) (lf 9740061028098481635332)) (lf 1908945) (lf 7986798647) (lf 9150638986443679940632)) (node (node (lf 10268876937) (lf 8855473099850629562452) (lf 10268876937) (lf 10268876937)) (lf 14698569923) (lf 3162407) (lf 8486511165991677591580)) (node (node (lf 57727112241189) (lf 101166075904022) (lf 57727112241189) (lf 57727112241189)) (lf 15772442787) (lf 3506533) (lf 1144008871808237612)) (node (node (lf 3557072917) (lf 127555697705054) (lf 3557072917) (lf 3557072917)) (lf 130857656139978) (lf 10200875032) (lf 1117024657037197364))) (node (node (node (lf 112161729912964) (lf 139652339056726) (lf 112161729912964) (lf 112161729912964)) (lf 128657491845314) (lf 25233924200) (lf 8486276978811053899804)) (node (node (lf 2214830101) (lf 9371972930014716657754) (lf 2214830101) (lf 2214830101)) (lf 12618104422856248573974) (lf 3359031) (lf 139646432870440)) (node (node (lf 129205167022243) (lf 12348801056) (lf 129205167022243) (lf 129205167022243)) (lf 108203214782563847118798918) (lf 3391859) (lf 8412724198492798189612)) (node (lf 136351858475160) (lf 110620845065368920025317422) (lf 1026904284635496472) (lf 131953610063926)))) (node (node (node (node (lf 1335443) (lf 119859250413626) (lf 1335443) (lf 1335443)) (lf 4765294659) (lf 16175145169) (lf 8633995044390051610648)) (node (node (lf 46731190509587) (lf 131956831289446) (lf 46731190509587) (lf 46731190509587)) (lf 7449731143) (lf 3318163) (lf 8264979100320919928860)) (node (node (lf 15235113123) (lf 8560027915313891016712) (lf 15235113123) (lf 15235113123)) (lf 14698561738) (lf 3457357) (lf 1035944469373550632)) (node (node (lf 3154468903) (lf 101166210596902) (lf 3154468903) (lf 3154468903)) (lf 57731273498665) (lf 963853888912556039) (lf 15435874356))) (node (node (node (lf 11074084997) (lf 9150666026733141884986) (lf 11074084997) (lf 11074084997)) (lf 56630687883331) (lf 1859763) (lf 8486484142194890063896)) (node (node (lf 954848892909928580) (lf 9150621000632472748108) (lf 954848892909928580) (lf 954848892909928580)) (lf 6107603027) (lf 3244303) (lf 8486457122796149047324)) (node (node (lf 1368103) (lf 909828289194442764) (lf 1368103) (lf 1368103)) (lf 6778806339) (lf 3473755) (lf 1117018059967332392)) (node (node (lf 1466419) (lf 127555697705022) (lf 1466419) (lf 1466419)) (lf 16712016101) (lf 14362001419) (lf 1144031961552699444))) (node (node (node (lf 352267) (lf 126458065109076) (lf 352267) (lf 352267)) (lf 127557309087880) (lf 16712130743) (lf 10469310492)) (node (node (lf 1532061) (lf 8486484176279750525014) (lf 1532061) (lf 1532061)) (lf 46734814781461) (lf 3522857) (lf 8855464061865049227292)) (node (node (lf 26940786647049) (lf 12348588054) (lf 26940786647049) (lf 26940786647049)) (lf 1603338648727339044) (lf 3457383) (lf 112161729380396)) (node (node (lf 11437512784544503578662) (lf 1044946171204452426) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 62129856929895) (lf 1008889885857480728) (lf 7822257256844736544822))) (node (node (node (lf 3288473613) (lf 128657491050586) (lf 3288473613) (lf 3288473613)) (lf 42336231399437) (lf 2089087) (lf 963856087936040988)) (node (node (lf 10537304204) (lf 9371972933313251541088) (lf 10537304204) (lf 10537304204)) (lf 1843415) (lf 3211583) (lf 963872580610506792)) (node (node (lf 1417261) (lf 8560036937906308562980) (lf 1417261) (lf 1417261)) (lf 131407277777063) (lf 3375481) (lf 954863182198259764)) (node (lf 1531963) (lf 140203773485287) (lf 102264782405656) (lf 8486457137089800208438)))) (node (node (node (node (lf 1089541) (lf 128655343566906) (lf 1089541) (lf 1089541)) (lf 14161633475) (lf 1085498367650955440) (lf 8412670144302153367576)) (node (node (lf 46732801155093) (lf 136355146301546) (lf 46732801155093) (lf 46732801155093)) (lf 62128917192783) (lf 3383707) (lf 112160655638556)) (node (node (lf 55528894275619) (lf 828759097586614280) (lf 55528894275619) (lf 55528894275619)) (lf 53332690001999) (lf 3342673) (lf 1008923970718318632)) (node (node (lf 7449468967) (lf 101166479032362) (lf 7449468967) (lf 7449468967)) (lf 66528037642341) (lf 837755296490422279) (lf 17046683700))) (node (node (node (lf 738671712145571973) (lf 119860458373196) (lf 738671712145571973) (lf 738671712145571973)) (lf 14430036163) (lf 8523817079) (lf 9371954879332323426328)) (node (node (lf 10256777027746147745798) (lf 9150548947436481200212) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 5839151123) (lf 3162391) (lf 8043744272225569259548)) (node (node (lf 127005875298467) (lf 101165002129428) (lf 127005875298467) (lf 127005875298467)) (lf 15504023779) (lf 3408225) (lf 1117019159478976552)) (node (node (lf 12550856883) (lf 127555697705028) (lf 12550856883) (lf 12550856883)) (lf 61030076604459) (lf 6862891440528599253016) (lf 1144034160575987764))) (node (node (node (lf 81000833945388945089052676) (lf 139652204838996) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 120410282221763) (lf 16577781975) (lf 1116978477548240924)) (node (node (lf 14698373277) (lf 9150593984532266614870) (lf 14698373277) (lf 14698373277)) (lf 186922681532436) (lf 3326251) (lf 1008900880973791272)) (node (node (lf 10920940892388331929636) (lf 101166075904032) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 127558718603428) (lf 3457387) (lf 123156845821996)) (node (lf 135802102669479) (lf 69826572574823) (lf 1143997876691861528) (lf 112162400469046))) (node (node (node (lf 5435957257) (lf 125359358771296) (lf 5435957257) (lf 5435957257)) (lf 1495237412451287052) (lf 1720444884563509310) (lf 1080949679992504348)) (node (node (lf 10625756950164750401552) (lf 9150666049822886068324) (lf 10625756950164750401552) (lf 10625756950164750401552)) (lf 1843413) (lf 3547567) (lf 14630469672)) (node (node (lf 97318390292645) (lf 891813892295540772) (lf 97318390292645) (lf 97318390292645)) (lf 135805726941383) (lf 3473785) (lf 12482723892)) (node (lf 483381) (lf 139654084813030) (lf 117657945423896) (lf 9150548930943806783542))))) (node (node (node (node (node (lf 155659) (lf 8486529194683838267446) (lf 155659) (lf 155659)) (lf 368669) (lf 1657386792662138960) (lf 128653061865496)) (node (node (lf 1220755) (lf 139653010145376) (lf 1220755) (lf 1220755)) (lf 5436465227) (lf 2089185) (lf 8633895967397272535068)) (node (node (lf 11476967587) (lf 828743704423596040) (lf 11476967587) (lf 11476967587)) (lf 1117015867253227672) (lf 3162439) (lf 16107044904)) (node (node (lf 96768634470540) (lf 828759099599880230) (lf 96768634470540) (lf 96768634470540)) (lf 8781695141208057757862) (lf 3359103) (lf 1080966172666970164))) (node (node (node (lf 1409392645) (lf 8265105217603160948794) (lf 1409392645) (lf 1409392645)) (lf 55531042086981) (lf 811059) (lf 8412679151501408124952)) (node (node (lf 117108525670547) (lf 8412670172889455689804) (lf 117108525670547) (lf 117108525670547)) (lf 12396716465226540220432) (lf 3326217) (lf 125354795368476)) (node (node (lf 55528894275589) (lf 101164197330952) (lf 55528894275589) (lf 55528894275589)) (lf 193520556818512) (lf 3490133) (lf 1117012562409111592)) (node (node (lf 62125695639569) (lf 1044936280431722544) (lf 62125695639569) (lf 62125695639569)) (lf 13282196226605860028456) (lf 425995) (lf 1117004865827602484))) (node (node (node (lf 1122313) (lf 131955086458956) (lf 1122313) (lf 1122313)) (lf 1908935) (lf 8523800663) (lf 8634112137980363456536)) (node (node (lf 18143619751945) (lf 8855464092651374805076) (lf 18143619751945) (lf 18143619751945)) (lf 14295916691) (lf 3178785) (lf 8265123215508996046876)) (node (node (lf 126456052375714) (lf 936849887495585812) (lf 126456052375714) (lf 126456052375714)) (lf 15504007363) (lf 3391845) (lf 1008900880973856812)) (node (node (lf 837769598262853778) (lf 114361558089808) (lf 837769598262853778) (lf 837769598262853778)) (lf 13355938164155175485482) (lf 774702701744554008) (lf 1144039658134208564))) (node (node (node (lf 112711552966797) (lf 128657222615126) (lf 112711552966797) (lf 112711552966797)) (lf 128656552321218) (lf 206716307161192) (lf 8043555121041219354652)) (node (node (lf 119859250954386) (lf 8412724223781565628506) (lf 119859250954386) (lf 119859250954386)) (lf 52232641372183) (lf 3473717) (lf 123151745187880)) (node (node (lf 102815948431523) (lf 108863999754272) (lf 102815948431523) (lf 102815948431523)) (lf 61029942616103) (lf 3457393) (lf 136350985551916)) (node (lf 135252279746726) (lf 61030076833839) (lf 8486276976612030644248) (lf 125356540198966)))) (node (node (node (node (lf 1204357) (lf 112162668904506) (lf 1204357) (lf 1204357)) (lf 1432179320012849198) (lf 16175194321) (lf 7896125281440327368728)) (node (node (lf 1728659) (lf 136354743648356) (lf 1728659) (lf 1728659)) (lf 5302214727) (lf 139654621692128) (lf 7822257242551085383708)) (node (node (lf 12013854883) (lf 6125057697579801018376) (lf 12013854883) (lf 12013854883)) (lf 190221820584010) (lf 3342663) (lf 1035940071326973992)) (node (node (lf 3288719399) (lf 891813892429758502) (lf 3288719399) (lf 3288719399)) (lf 1908841) (lf 3506559) (lf 14630469684))) (node (node (node (lf 4630814725) (lf 8486529196882861523002) (lf 4630814725) (lf 4630814725)) (lf 11953940565910645915652) (lf 2023635) (lf 9371909843336049639448)) (node (node (lf 702645114753925252) (lf 8855464088253328293964) (lf 702645114753925252) (lf 702645114753925252)) (lf 131956429430988) (lf 3326221) (lf 136349911810076)) (node (node (lf 125355869642914) (lf 828753600296828940) (lf 125355869642914) (lf 125355869642914)) (lf 1859683) (lf 3359067) (lf 1144037459110920232)) (node (node (lf 16107577516) (lf 111063023042622) (lf 16107577516) (lf 16107577516)) (lf 16175145191) (lf 12482723851) (lf 1008923970718318644))) (node (node (node (lf 10268778629) (lf 119860995244116) (lf 10268778629) (lf 10268778629)) (lf 1712265) (lf 7986667575) (lf 9371999915328597213208)) (node (node (lf 12416393365) (lf 9150621005030519259220) (lf 12416393365) (lf 12416393365)) (lf 14698569875) (lf 3211559) (lf 8634085118581622439964)) (node (node (lf 26940786663433) (lf 101166210138134) (lf 26940786663433) (lf 26940786663433)) (lf 1876069) (lf 3539301) (lf 100067101294636)) (node (node (lf 1387137825643986964) (lf 130854232637534) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 130857656139946) (lf 954846689523728408) (lf 1144046255204073524))) (node (node (node (lf 9961593105863934033926) (lf 123159932829786) (lf 9961593105863934033926) (lf 9961593105863934033926)) (lf 1679437) (lf 2040041) (lf 8855211860285916020764)) (node (node (lf 2214830093) (lf 9150666044325327929434) (lf 2214830093) (lf 2214830093)) (lf 135254360342726) (lf 3408183) (lf 12214255656)) (node (node (lf 102266125508770) (lf 127555697704992) (lf 102266125508770) (lf 102266125508770)) (lf 108203214782563847118798886) (lf 3424627) (lf 9371972904725949218860)) (node (lf 136351858475160) (lf 110621361574202983892762670) (lf 1080947480969248792) (lf 136351656640566)))) (node (node (node (node (lf 1597587) (lf 123157785346106) (lf 1597587) (lf 1597587)) (lf 5033730115) (lf 16175145137) (lf 8855355973274968883224)) (node (node (lf 29139004497941) (lf 136354877866086) (lf 29139004497941) (lf 29139004497941)) (lf 7449862223) (lf 3449251) (lf 8486340029205837201436)) (node (node (lf 8338730055520019054755) (lf 6494001586253917896712) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 53332690034775) (lf 3490125) (lf 1053958868151468072)) (node (node (lf 4228243499) (lf 1044936279760633894) (lf 4228243499) (lf 4228243499)) (lf 66528037642343) (lf 963853888912556043) (lf 15704342580))) (node (node (node (lf 10000375941) (lf 9372026955618059157562) (lf 10000375941) (lf 10000375941)) (lf 56630687948871) (lf 1728691) (lf 8634058094784834912280)) (node (node (lf 954848893111279748) (lf 9150666036628746534988) (lf 954848893111279748) (lf 954848893111279748)) (lf 5704933395) (lf 3260687) (lf 8634031075386093895708)) (node (node (lf 56628540153895) (lf 936849886958714892) (lf 56628540153895) (lf 56628540153895)) (lf 6778806307) (lf 3490139) (lf 1144039658134208552)) (node (node (lf 3691421747) (lf 130854232637502) (lf 3691421747) (lf 3691421747)) (lf 1117024664621465828) (lf 15704342535) (lf 1008926169741606964))) (node (node (node (lf 614411) (lf 128657088397396) (lf 614411) (lf 614411)) (lf 1663051) (lf 17114783975) (lf 954848888546983964)) (node (node (lf 1794205) (lf 9150566962934502342742) (lf 1794205) (lf 1794205)) (lf 186922681647172) (lf 3195179) (lf 8855473069064303984668)) (node (node (lf 57727649128485) (lf 114361557975062) (lf 57727649128485) (lf 57727649128485)) (lf 1603336999258325028) (lf 3342697) (lf 116559775957036)) (node (node (lf 11437512784544503578646) (lf 1071984262045827166) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 69826572574827) (lf 1026904284635398168) (lf 7896044233139708969014))) (node (node (node (lf 5435957261) (lf 131956025983066) (lf 5435957261) (lf 5435957261)) (lf 44535388872717) (lf 69826438225983) (lf 1008892084880834588)) (node (node (lf 53328528777241) (lf 9372063005305799114848) (lf 53328528777241) (lf 53328528777241)) (lf 15101255833) (lf 3277119) (lf 13690830888)) (node (node (lf 26941055131685) (lf 828759099465662500) (lf 26941055131685) (lf 26941055131685)) (lf 131407143526599) (lf 3408249) (lf 963870381587218484)) (node (lf 4228341803) (lf 1144046262788374758) (lf 8412553050711841521688) (lf 8412679167994082541622)))) (node (node (node (node (lf 872488965) (lf 131953878499386) (lf 872488965) (lf 872488965)) (lf 15235375299) (lf 974947) (lf 8634031073187070640152)) (node (node (lf 46731190509573) (lf 139653681234026) (lf 46731190509573) (lf 46731190509573)) (lf 62128917192781) (lf 3178761) (lf 116558702215196)) (node (node (lf 29140078370853) (lf 8560081958509419560968) (lf 29140078370853) (lf 29140078370853)) (lf 69825498701911) (lf 3375445) (lf 1117010363385823272)) (node (node (lf 7449600047) (lf 1044936280029069354) (lf 7449600047) (lf 7449600047)) (lf 62129454227497) (lf 10469212171) (lf 963882476215304244))) (node (node (node (lf 73735) (lf 123158993305676) (lf 73735) (lf 73735)) (lf 15503777987) (lf 8121147495) (lf 8486529178191163850776)) (node (node (lf 1253401) (lf 8265123246295321624660) (lf 1253401) (lf 1253401)) (lf 6107586579) (lf 3211543) (lf 8265105201110486532124)) (node (node (lf 12215181474) (lf 828753600833699860) (lf 12215181474) (lf 12215181474)) (lf 15772459235) (lf 3440993) (lf 1144040757645852712)) (node (node (lf 12282388643) (lf 936857586492899398) (lf 12282388643) (lf 12282388643)) (lf 1630363545429098570) (lf 85772107743256) (lf 1026943867054456884))) (node (node (node (lf 81000834017446539126980612) (lf 119861129461846) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 129206375243971) (lf 16577781943) (lf 1144000075715117084)) (node (node (lf 1532051) (lf 9371972927815693402198) (lf 1532051) (lf 1532051)) (lf 14295916693) (lf 3178801) (lf 1144008871808172072)) (node (node (lf 10920940888539839889416) (lf 101166210138144) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 15369781412) (lf 3506539) (lf 125355869110316)) (node (lf 101167352135846) (lf 62129856897103) (lf 774702702281457688) (lf 116560447045686))) (node (node (node (lf 3288604689) (lf 126458870415456) (lf 3288604689) (lf 3288604689)) (lf 114912724082829) (lf 17114783983) (lf 100066027552796)) (node (node (lf 1335331) (lf 9150666050922397696102) (lf 1335331) (lf 1335331)) (lf 2040021) (lf 3178821) (lf 15033172008)) (node (node (lf 97318390292621) (lf 936849888569327652) (lf 97318390292621) (lf 97318390292621)) (lf 131407143297191) (lf 3506553) (lf 963872580610506804)) (node (lf 483373) (lf 1974385) (lf 119856968712216) (lf 9371909859828724056118))))))
set_option maxRecDepth 524288 in
private def p17949 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x25c050861c8f5317b433c80990f512b2e2bb854706a52b2621f84669417109c0e744e786660d4a211c39d0846152c1aa841f084e11a450581ce8847139c2be81cf084611a2274c123039e139c274854b0a4e0d5421282d886af109416a8356957b0cf455e432d865a0a12563c31b06152b161ea8339077d2b0e0338186958304dc4cb4abf8122073a55ec3ad06b52aee12c89d895730e844f64ab786660d5255ac39f06a92ace12c830a93fb113c4fe4a3b84b20f1224bc4970b19157600f804914761572558c49b05b1045608681408227044c08a8438955f276418b85310a7a0ca202ac055031a12e2556c105028101b60bf806c95570ccc4f64aa9873a0d64553c9eb08d12a96199835695471024523c4990af913ee523823889bb13ec26e4aa1807602ca260c0410981135e1a3845f087106a60c681a909ae058a11dc29506ca08ea54fc3c1153b05840fd4a9b952a0c7c28f8a9993c611e254bc33106a92a5615982d8943f0cc450f40b78a82163a058c0b7001e02c2549c31b06512a46290854706a6109416b4a8f8566148416b4a8d85860b82545c3b306b52a2603380f4950f11841774a8588c2078a541c31f06512a062ab83c494ff0f5c1e14a7d867e0f3253dc261062929e629e8326861f0c6c1874a778afe11aa501ca030a6529d62bb846a94e702b41704a7186860d0400d4a6f85b2024407a4a6d85860c52535c16b079d29a619f835c94cf05ac0fd4a6580ae014c52f4a6380ae015452c4a618af2156a52fc29f04f5297651c8a5b8a6615e42354a5986660f1252bc2b5062112a622c848081d7009c020807300b6293425e84a880b703ac02d4a4b868a0f32523c133009100c6018806a89c30d342704a3d802e0224045824306ef0ddc1be84388b131524299830a8b0b0ad41854583803e09dc0248581947601722bdc33f06b515ce10a82388ae30cfc1e8456f84ee01722b5c01902611336266813a898f13f4263451989fa14622b4c4a30095159610a823a83cf0cc44f641df83be10c40f3456380fa0a922b0c053147915760298a4a809700fc025404d807e0132024c03f0091017e029805e82cb01540b2423b808a08ea02dc05300b5096e02b825a8473011411c413b808604ea05ec041017902ee02080ba80bb014c02e4279853e09e22a4c57b0add14ae2bd852a89e315ec27845438af61522289c5850a2512ee2b984ba89fb160452344eb89fa13aa26ac4fd09a915062a185408a6f150c29b452d8a8614b2293c5430a4d145e2a185168aaf15a42ae45558ad2155228ac5690a29152e2b4854a8927162424945518b12154227dc4fb0ac914e627d85568a3b13ec28e450589f61412280c5390ac5132e2b084ca801b160c00644f38b061402215c5710855124e2b5842a841313cc104400d8926003252ac03100a103ee26480fa94a70d0411044e18696006a26bc4e109ad13e629c84f88ed70c7c3b54a51806a0142527c2ab0501293604280c1017512de07680fc8963048c4f6406f896e01ba099c507093d000e01f806f0962160424f804b000604ca260c06f098202f2525c01f00bd12d625a806e8a33146415344b5896a128c0254a49807e031405e4a47896201ba099c133027515b62c2856d0855138e25184e2948b00fc012804889ef158427b4a15801a01bc50a849289b714e426d45038ae6140a521c1311483041c0c3450f89f6143a51fc0390302041c09644b3896601ba51ec03f00e2016c0248a3b894612b251cc2b9146f0c5c1864a35862e23d2514c2b505ad058e02a8162903b28a440e4a3383fa2072518c51d09f612ba517c183035901a60c18068941b0ad4506449b8936149a516c8b1065128ae21e8468945307f43cb45318b0a14c2513c329116211aa2bcc57b0af112e625c806e944b14b42a1858e8a4316142904a23888e0c7c23e4a21872627b2251c573094512ae2c184aa943f0d542acc42b0ab21512034c03900d128760188068943712d40374a1980de08ec25a850b8ae6142a270c58309c1285e0198050898313042b984b4897b160425e45078b02141a50ac5830965131e26380fc942701fc508c0fb00de284426345598b1215aa268c58b092b16142ac413389a201bc24a84b8825f04bc008813289bf06a403784df142316042584567820a04fa24cc4990acd27964f28466941f0a6414049e7887a279a088c10f022210e2506c2d90b0f149c235849b893615fa24ec49d0b0d282e2bb84e58b0a139224ec49d0aea11aa504c43d08d5281e085801a940b0ca4159853f1407148c16c4a01889211f2276c58909d927fe15a82d893fb02e40eb456f8ade10aa291c57b0a45131624d84c48a5f162429749fb8a5e16242ba4497892e13c40eb49f9885614cc2bd856e93ef147c294c5890a5127d622789f381720baa248c22b001a13fc2c08490916b119c459c327116315e42bd853e915f0acc16b48ad84360992454c21b04d9229e45388a907220e7445a48a9916e0e4c45948a7916222bc1cb88ac8e1b1c3445483a1114d13360d584cd0b02137a4f8c50d09871584261410b8212042c21c49ef821a05ba4f6c46906aa27ae2bb85478b0a151a4f4c437085e078a4f3c46908f711ec4f2c57513c716242c349e1888211aa4efc433085e04fc1c449dd888611aa4edc2c5058e006a0a3c10d028d276618b82b90615) (ReplayFast.packedGroup 6 0xce421f8af6962f03c40b082570f3a1e6c58b879507530cf41d4835a8abf048c54b435786ae0b5a078c0dd161203c40b08b8b01ba095c5a582050d4e1a7452c855b0a862a94291c1230ca9145e11388ae81e3095c5c580dd02c22c243c487930ce61e5c1138a590ab6157c291851705ba03c413e4b9188ba0e0a5c7c3a10ca52e3610d8266971703744fcc9f901c609b410f8a8a93f312344fc8b08970f07ec21882ee93f3038c242848904ae2e1c4fc4b89856a0acc4694b87970e2c624fdc1bd03f527e607183c3090a122412b81fb036a06f43cb879113f60ccc3cd878f0f3a10f415a89f9168127ee3dc87c50f8e27ec3bc4b87840a2d143578a5b0d452e1613f841b030d2e0e0328186970315dc29889d896ff27643194b2781aa2c9a5bcc0a700352c2e033816716f22b6c20d8b0a96fb02bc1704b0d961a1a9a458c3291162119a593c167164e2dd65bc89db164e2de45ba4b7b863e234a5bcc01304d92dde04380ae96eb2dd404382e096eb0b8418080ae87872c9c1e1853496e711942474b7183fa207a53cc53114f12dbe15a806716db29bc236482583fa20925b5c1fd102d2da60fe882096cf07f44114b65891222721e1c0d507852d8e0db81ce941b02745064af795ee0f12597c067165e0d6c10f826c96c3036400d4a6f8aee14845374b5f856a2d04299852314dd280e5018b3381222a221e1c3c315a5247e19c843f123d2a0622d84808a9b149c2a64a7f88ae0e32355c21f06b514d60b983c7803209b21e1cb2702c2095c29a8b3315020f0c5848b4714ae0f1c3558b4514fe10f457b4b5d887e2bdc5624a5b887a0f2652d8b40878f295c3cb879d14fe10f42ad85790f1e0f1c3ca833d0791295e5ab879a8a6f0e5c5a88b1b0b1912a61cb8ac8878f14dc1e343c988ce0e3c1ad43c384ae121c5a58a57040a2c6458486af0d460ad41e18481095210ec22d84570d4219fc35489d9036e0ce44fc43c382c2095c1e983c907860cf42ad857906b60e3c2364b5b82320d7a214c42905b1295e5a58b0902c2095c3cc878f0a6e2b141e1879507a62d6229bc55f0a6e295a5acc45709012a065998535164e2a025abc2050d5d2d561ce8408968f2d1c3cc4a0396820ad45014a8182c2095c54086ab040a1ab435786a706660e741e2855b0af211b25a9c57708d92a0612b8a810f2d2b965a2879c87570eac5724b51888a0f7423c4b4f86662ad2599cb270a6a2ccc13f826d043e2d3c237835a969f09b40098167026206c40c54b33915209b4009846f16652d3644d83dd11252d2e3558796969308143514b47840a1ab25a2c2050d6122e618d831f11712d0e1eb83e30f912d0615a8ac696571e3c3c587910f361e7415a8ac7087a2caa59fc17f05092cf61d0865496771ac432a8333087a12c246dc32111b52ce65488576966f028404e85be966b08143534b3384aa0c140284b31840a19fa4fdc2b513ba27ec56345358a6a05fc59644b1874212c2596c2ab050914d6593826d043e059c29a818b165a0d6c597c41505092cb61368b29802604c2540ca810f1514d6593826d043e058412b818106be2ca4242848d0d56081458c86a30d621a9c29a830e965727ec2344b2982c21e5c5848a818f1e1e4c52b853586662a0429a4b2781ae2c52592c58705b92c8e3c581fd10212c861558ada878f0ce41f183c6963f0f5c4f34b1d82560d7a58dc57914551b6636c80a111a12c6610286a48d8b08143624b17887a0f8c19c8af7078d2c560718ad2962729845644b11887a27b2587c57708cd2b4e3458ad2961b03dc3014b0b8262062a584c78b0d3f081434f482b849a20aa583c10d02e520ae12283868f0f07f441547818f0e080433e45bd83fa16f233bc677040a07f434a46778f02080433b468f83fa0814347468b840a07f434546ab840a1aaa582c3a10dc12b4e33982010ef92b2e1c98aca800b01f40024a9b87362b0202fc447153500a6014805e8adf031c569405b80ee15ba013c02700b5160e03b85828ac3007c2b04b0387222a5a526c04114992c0614f832695ff2b3424dc49b13c12bf60de81e0956b048c55a4afb802a003c0984af9820a050a57bca6108d50fe621a838887930f241fc4af583fa17aa05ac03b01692bce40882010d3d20be1ce8397105d2a961138aa49203112c220844712012bc61a4801a93cb10f44f2847895df0d2c12f83cc95db05ac0c24acb887e0cc45658468893b127423c44db9546119a0b1c3f1070d04b6096835e80ab058c26d805494ef0b9c05e452d88820ba42968a7695d711840f44ae988660b82573ca47080d017e0bd805e95cb0cf41ad4ae38afa11b250dc49b05ad247e23384930ae9001e286850b0986286c00380bc9237247c48d440d881a0ff21c5c33d06bd0e1e1c5842d070d2b864aa80c512c92b7e21e847895bb09841e64adb80ce0a1256cc5410651156627984a089c706dc2ac41ab89c606aa2acc331152e11342ac4ad789e608aa56ac0c1121124ee56a80c5018e24ea56ac93d15a7030c4a54a99818a25b229dca990a75247e0a4891e959f2b3c4fa4ad1867a0e22567c5290a7527de1598acd13ee27d2566c09d15290016252850d0472001402443cb87920f2c1c145698202067409d451b8ad2146a288c5030a211ea6088813e8d67087c21c461d8aae14d22e0c7a90c3a170404e86b28c3b)) (q (ReplayFast.packedGroup 6 0x2f4e0b0825707892f4619983be93e70c844f94bcf9016119a54eca9d17712f3622f838497970e843834bc9856a0acc42f49f3857227ca512c447144a11e245ec2b5057222f2578c34715e12f1e190830c8e5f0e843974a25944a0baa5e2c2b506192f0e040851895c72b8c1aa4bc18322020c26f4a3184ae0c2a152ca3105492efe242879895c7152c57149eb93d611b25dec3d3090101560c680548dcb110c3724a1b8aee2c5a4fcc1cd15550c362bb8531061927ae4f58ab68e9b089c50d45158a2a1e42274c39f09d11b7e36f820313f11b7e36f874c97770ccc2eecab50bb92ede5db87988a7714ec194476b86361daa311c31b063e188a53ac31b14e92ee619983c08b9304842e44bb784061d925dac339089a0f545d9c13706dd2ec6008801501652ebe10e826c8c3b18741df475f8ebe1e4a5c5cb8b0f2d176609185d88a9b089c514854d06b12eb601b80b288f711ec2354a5d88822972567cacf064d2eae11f8382941f095c5074ba9859210e25d3c3d70f752e9612b8280804f01cc255802697470c7c5a849f585720c5c4fa4ba184b22b125cfc75d034a1bfa5cec6dd148e12a25c9c57d0aaa0dba5c8cabd0f292e1604e89fe970309045c84b7b836e075a5bcc29f07ae101a52dc25914b52dd657b878a8feb110c21f87f496cb06943dd41c3838607ea5afc1b7088607525abcb1b03f52d0618f89f6901710f4221843f101529e651c831714f11ef619c83d507811eb63d687bd062e1ed23d6c31f06361eb259ec3a307361f2259dc3b3165f0d6c595c43306860d04593c2e1014e02b400d4b1b8386071400d4b1788d62c4e22184410fc12c2e136828295cf088400d4ab987ae2b7a553c31714f22762552cae714552a7e19c83e3153d2a8e21e831b116722cc2354a75863e217a46ec43306860d045bc82e091530c8456f47bb954628aa36ec3dd072e101a268c31f13c90f1e246805916ca0164440848500b20f1c43a8059113e095c21e846b0af20c3a1e3c0dd16960166244805884d30c6c5bd421f824a048c36e405981c609a410f879b078e1eec26880588f77087c2a1476988be0d2421c43c7843e2d5a13ec3210636237210fc0e304d2038c1e380e3043e09f40338b2f050a2c2c5c2427d80b2038c5ba421f80b2087c15583c913b609f21e4c063050909f614280f305c1087e10f80e304d212141e4805901c6081459d84d11152095c13e87bb05560a1439183af0d4709541808a54879312342428059040a038c35183c909a32c9c5c28ada87931d7c12b83a904fa0f2428a831b040613443b046a38d461a9c35886a506360ea435487690caa16341cd8b1a94b30c8446c4a03886a07ea4fcc1210dd921ee08f87288f730b0c299c03b05c10c3e299830e81e306f422a843880b31ee40788269055601623e2c8b31455016602c8b0904062b6c3ab47c1954e139a3ddcb3d07262c4a3dcc0590f15134659e84d10ed1016624280588f4f0acc46b46618cc2087a3d1c12502461b6a10fc21f0ce5198610286608cd7081433547a19702119a391c2030ec10166244848d00b104b604e82d880b303c402c825710ea220444f8a5b11390166244848d01e20164391812d04d91da61f1844508f11c8e02c872301e21da2391c72313f11da61358019002e2c5a391c0f1165d1b960db856d14e90f0e1138a9080b3016407883c28a87080c3b3451584061d721e1c25705ae0f0c1e482030eba296c3b343c984061d6a1e1c79316562c143cd42d78f3a09f6101876880b303c413e82d700b22c844fc43bb87421c8a02cc25700b222144478879168214cc2a1884907762a9202cc3c310de0ad443e8059107d0f0e21e83c910e20ccc41e822717260e8437e42d784fa03c412b82d713f20f0c3dd8a030f810f0e21e80f104ae27e41e18067031204643728b5f0f7e145437346e58f721b9428ac33315710b5e12b85150f8a1e9c16b87ba8a2b14543df87a305ae1eda28ac43d0a2a0ccc1e487a1044e2e4c1d086e48a2b10f41e487b884fb03c428a88a501e227e4033889110f61c2c15a827c8a2b095c448887b10960b5e15a805884fb0e845b64059844e0b5c292854b0a2a155c552827d14b2046402c816103111b7e09186de97330c7c23c4679840e19e2510c331087e28825cac1b7089a124a5c3c76704061e6a3afc2030ebd1ace5cc879c8cc3080c330421d843a1aca096c019002604b259ec33907c60efa57bc2030ead19ae101866a81e32bdc0788b8716792e2e1018762970f080c06e8660967b03743394af781e22b26102821f840e1d0a096c21f0259267601c806a81e312240788af68777048c38440f1890a03c2189c393159103c607880dd167a123435240f181ba2d2c0788b8b01ba0c4c5c68b3d0d621abc339843d08d615d44fd867f03d606dc1dd8b870d410eee4f1843d05660c7c2498adf0776267259ec0f1167a2e5410286e113f61dcc0f583b3157a0d843ca8af915352e6e1cd879497330f8c3ca4b97840a1e4259ec0dd1696037459e8a56972b08143cd4b3d9716037459e82050f3a1e4c3c48333044e2c145c94b3d8d4e1ac434e8333044e2cf45c9c35313d628aa078c48501e11aee10286ba81e312240784af781ba2c22078c0f115ed2c5e1d9835b06c2087c095801a95ef03745a540f181e22c5c0b080dd04ae0ea410286af0d52) (ReplayFast.packedGroup 6 0x150454a88af05d60214193802d0182028c04084bb01f5083e10581b9041d2ff609e811697f706e44fe4147828e07ea12ec25d05052fe619f8a8a879b0ff41e64bb587322ed25fbc95f129e031448c4be582322882573c1b90ad91416015822b0a0a017241aca43025d1f3641a87cc949302b4573455985661104524400185120002117c43506b505661ba8144809b05641a8804d0ab208ba01fc19b029600fa4f3c03700d514fe295853f13cd14ee18d853a91ef09f447b4bdf803205ba56cc4471732289402f858f01822b625e3c16b03112f0614f84069417151c2728a0b06a92ece47e88c1115a0f2a568c3f1092d0d4e11383528843108416c48e984822b4233ec8e90132027433e48e98d72025c3d548d591aa0c7c4744af585722f1a413caf5104d2c2e13183cc95eb07f43d74ae195b60aac247472f8e5e23d2522c16b07a115964ed82e08a1f10d421681e089fb0a2c27e44dd817e02c448343ed8be2183410585f480af0ef402b404b8702009428784a700950446088814087030a242b2437b867e0d7a046c08d011f023c143c37b070210e2002c0050471044e0898172807f01f401f404b80fa012a02bc19902ca13741f6400380ae0a1c00149e58ea207fc3be48d78fce082c40c48a591ae22923a8c20303fa1d424bac84f107223fc426497195ea17d248acae11245146e03e851b1229245e10a823a80eb01d41bf801904851576038855c922b09c44f247bb87e21eea260c4c1000a002e0058238922324444c18997029624a2488c91102a60534489491192e6056448c48bb97be22ea3dfc7bf0b9921ee08c8aec8f7f1bfc07b86548e7b245443d87bf0e7a245443d87bf1221243e37087a30e0121ee48a815702b2053448b473d82a2243a30ec29f065514e612c861d06150e9e21884350705007e00f83a70e7a14e425347bf82a6056c0ac897087f310c41fc476d88ae0d144ba474787ae13ea2b8c6730d5a2ad432a40e5802e05ac2b880e504c91b9e0b5806b031117ce1a1812906bd17a60338adb01ba2c2c1268bee8b7717a42f980a10b75087e37387bf02421d1a10cc21f10f61db2099c133043106ae0e681aa919f04cc02644ff8a0e13fa466c3311729232603e8a44918f23244688391119d230e1cb839d118518f646383931199188e3118be50c792c3e1a283ce956711345d94a91932e256c0e989b493130d141fa83ce8a7b068429e497995222c3a4bac3f50705246e22b83f5070924564ba891b122925d64ba814f029625e24bac97502aa2622523c01116ad1b4e1ce86d2916b0c6c56f451188820c5c45a425b842e096c288822c91ff0ae455948c1868a230247ec3f1149523ee4d68369131523e612e82208e83226440d820b0fd11cf6038804a8e771cd44c189a70292265a39ac73502ae05344c3473592ee05444b947318e6223ec39a874107221cf2399ca4708151cc647c873b0e660e5c398473b87260e7439d48f987360e841d188f891f723fc47e839911f523fe1ca839f11fd07760a2814103ba044200ac015015d1b3600f80488a0b14142574683806a0d6c09846598d06196409b86cc8ad3043409f4033806602ca269c21b04850e961b3856909a614e41d24887910e183407b86b095330a5c14683268083010402181d883cf148456641ab887e079a03dc07b0356012a4f3c3170651126e24d88ae93cb0a1c15347bb868a0e122abc28b17810c56131831480ab0f5c21e83391456279c4f284fb0aee15f424a855509320f041b6804503ee015229ec3330a96155c3dd835488f314f42c58327080211e225ac36b06ce270216dc5470a420d640e682da807f00fc25a4219851e086411c4959867e0f3a24bc34514d5083e2238497144501be03784f7041d021604282bd05d504e609c836e924f256454c8926841f07f41074bc584ae0f325b2c2b305d12ba618d8bc495630e745aa8a47948e11a2524cab108cd1eee5dc811902c2061236ecae906bd0a46535816b140501561ee843f158a0ce41e086dd0f760a441b7810300a913ee1d18b6480ab020c02a407586fe0502014c0670505001e03a8028800b01040034001818a00142618a490016000427d4bf5806a281a5f9c54706b12fc618d8a0097df0d041ad4bed886a10b40f14ba988be0e22475c34302520d7245cc0f5010e2a8213ec27d117223aa480c4611751238648088e095ab05cc0c4493b86360c32483c93b121a2b544834beb858a0b82460c3f1079d05c60fe881280b700ac02d4107820e05c205ec08501790eae19f83aa917b0f4c1e747a7917a1e9c4604be988be2f9c21c4be197c21bba23bc477138d2f9e0df8be687570eac1e74be78382006a416c1fd10592f8610586f288f710f423d449d887a127246bc82104161fba45cc31f11ad189645c86248d671acc3cb4477939611dc4d848bb9252269c0a789968597118416581c1087118c65f086e08c4b22ec19088be8c47188c31883210c492f9631d83170c5d2d9e5b4879a89e32d9c3ce408b89e21632044c089011610e25efcbdf130e054c48e440d94ea205a1d5c33f06b62f9420683ab0752123a239c47313752f962468abd07f92f8e3c783210f19238621f88e0906b07f441a4be183fa1bca5efc15102b624625eec77304161df25edc2b906212f660b589fa97af1fac30380b910cd2f561c9839d0f91))) (q (q (ReplayFast.packedGroup 6 0x18fa143c8f511cd07861cd88f2838322d417541ad8ba614ec2ea416f8cbe081437640e7858610e203ac71d07422362035c06b060201d2047c3bb11cd01d6610808f07e201ac179845f071e039c1bc807502de06b41618a6d0872070406b8b7d0026099c12a8a55050906b6610845f00d61194179808f091a07cc61783f307a630dc0d68c3482df3084207808e81cf119403581f308be0e3c0f08afd07f208fc6148c32811f11940f9845f071e023c068c3a703c5023e035823f08be11940f9808f185e30ca05dc9db17d1023e61481e2811b034412a4085951e162a035cc21090a023c61682fb091a02fc0e8806b017613c2035c0d7011e3084042873d027a117c1c7806b11820fc45d9816f167e1072035c085011e023403580e7002e09b4140408d80d63084047873d160e30b417d84850e420214246846b0aee148409e8287011a0f4c61b81ad0e322a545998514835b209c24e408d871e107404681ac850f117c5d7828080d7023c39e8c21091a12143a28287027a039c0078afb00d62b52143cc21090a30b417d848d011e1d1439e813d160e117c0698287011a0f4c206408d871e0e9c5c9808c850f2c1c0ca828708220e3c1c18b9315e1023e07181bd010a1cf46108c2d05f6117c1c782d10c4a0d141f88383011e0a1a312c3c705010bae38d88d285a33084616808505f61214390848d08d615dc298852105a21a4c38c872f147222ac28b88ec85a330841c7845f090a06f461682fb091a1cf406a80df05a20f4c143838315e2013c12a40859842121461a8c21185a0bec24282ad0556074422f80bf05320bac04280d701771c8461b862501760c7c33b4625938a19da042c485071e2ecc278872108ca11ac2ba85290aee14c429086250ed6209c45980850e2e1c3447f88be904f08b4190831f10591dae4138aa3116609a438dc3a10e351896390846b0aea278c61b849d11522714416822c85d7308415582ad185a0bec24280bf03a203540718ae50e420b4461b80bb06420c7c43740bb88d615d429485770a422c24042ca95056622bc04282e905d602ec4f8891685a31c84235857513c615dc2908625186e2ffc28b8c3c850f08fc16882868e7b30b422f838f0e7a013c3b581e88e7b30841c7873d1196104460548cb88be07a239ecc21071e117c3dd8c3b184e1da4089873c8ed70fe411f8be68a2b0b5c4f285150ed61272206c4f1093a08b40fe840c8e331c641d088ca9877117c612473d832a04bc39e8c398ea21b82312c62515bd1d1616b875113ca2e2c3c485150f1e296c3a24c2d985a1194183824108be30ec61c4c3d90fa22d44384c3b886e0bba61cc46503e62a12390c43d0e4130ce3458c32986f1bec1d08862986b1c2c1d0889098671b841d087928e431104349c8df07421c82348c69106421a4a618c957018a2492617c1bd03c506560c28195030d30b62468c209857281c1704a59873a2962610cc21073a119452c4c29886e29cc5f34c2788be10dc0f44c25837a07a25d4c13d17513086610888c88f30c7c54a852108f1308e053856498430e8c3804c1f840a1e4a4e2c31f093926ee1eb853c9373061c0858194926b02e44ad48cd85722332240c45707ea120213ac275126724d41398271126524d64dc8277126909d649b89c504ea26ea513ca2715b530760d88184983709c44594c19862e03ea60bc39d16a53056212835289c7048c1ca84e2862300a412b83109827019c0c4453d893214f42044b5387862d4a608c16b1406291218ac2cf062a006a5e6c3f5092d2e4e030818916bf00ec07a4a61827a2f3250cc215045508e6144823889b70e5c21f83d509b51ffe18b8b008f6f019c0c547af86622e4a368c3d5080d1afe1fa8a7e8cf31194183466b8cd619e43a444ff886a10c421b87a90711130608a8afc877f0f541df840686bb026454a4343826e2d7a10fc343020a0d7210cc219043d0e0636386bf06421b42075c0eb12d508b63d687af0f6d002613b802b042a0e0427f822c800b130400480048d070e6c50c44bf897e13cc116429588821ffa068c25314a20a5457c810501a21a0a50cc83303fa1f22341cbed0d050a561298a60808b011414a8a18981f0ae44274bcb88822aaa167c2cf059a006a530c105006a04c419e8682811b08fc046801a94b322345e588a090f70ed42bd44218a4210820cac039026105960d0887a8207040c0ca81648f870d340b483ce8007054c00147af8f860c843d748f594b223d21dfc271077d1ef62548a610f7919d61e38a6c8bdf02e433a44b593a212d44cb45c58cfa171405085ee981b06cc4d248cf8ae600944674c078766301a605c431086a0e12604c29f0815301e1ad8a7102560d82602c95b129a0d444aa4c03886a078a600c0f70d4d2ffe3c482050d392e661f1849c91af235c44847818f0207f410286988eff2e643bf82010ce92e6610281fd0d212e0e242880c8fff110c21e87fe91e309f44784b39888e2e6258dc2890ae527960ba89e492370d1448d46cd80e21b32470c46511c127ce22389f291c310f44704769837e1da202cc3b900b1281e01d8a0692f302b40538af0918b089c4bc47178e2e0e84462430b864e283c1854a6f967211b2516c2b314dd289e0d08299081512ee0fc8b831635083e05c820e81f728b44f040a3856611042358a270aee15d42bf85210a52) (ReplayFast.packedGroup 6 0xb7c5244023804600fa026c023009901561cd805482df080c3a7416798262f4c014414d8ce617ac07b8790827716fc10385e2821f16fc10085f4820328ac4dd857c80af0af402b40df981e2132001c00307462af406f40ff90660e4c418407780ee206206fc0031841023e5b88798810720640fe879280ef0804353407587ae2ce202bc4ed017227f40ec8101033604ec267800d06760aec2494053868e08fc16688f8806b00d41cb86d2806b1b5c1c986d480631e5410286a8803b23ac09f86da802f0e745a3400f983e1a9a001c003001e005c1f98378801f005c1dd838f003a000c01a8c070602003c5f782f300a2077200ec4850836014c155806b08ca07ac018899d002e2be41568003077605d41ff810f18660c0409587bf00a22584496890d12be2594015801c80a70eec01a80df180d00d600b8378806301ac00b880b055a0a64001838f06c20c040f0401d831e01ea00bc3bb050e2af4242836300d611940f5801d002e1c540184017803a0f4c00183bb157a014c035801705e60e3c1438485011e104402b83c90069015e41a81310302070a01ac48d052a11940f58061006a1ee41e388bb08d615d44f182750e1a1c4a00ec053002e0eec143846500d607ac55e848501aa1c5400e4053802e0eec143846500d607ac55e848506c6035438a805300631044018405380d6121400b80d508ca07ac55e871512f60ffc4db8053131605341d283511355014e03583bb050e005c23281eb157a15a46098056806326c40ba83ff134605fc1778083131603fc0c78268803b26c41c783ff083a1ba44db8a2f02fa159c14689311336262c02980770332010c28c826f04ee09cc5c689d2802f005c55e8c32802f0eec035838f0062005c2b38075003a302a00bc0310822005a00ec4110061005e0d68287071e0eec035800307f2123423281eb157a0ffc02b838703f62e340b3801d01be005a00ec01d0602092448887bf12d225ac486851b12c900c61dd828700062af4242806b02fe00c40d6838f083a0f4c246816f133a20d20b7c46500d607ac1c7803500761ee41798301117605ba018c06b07760a1c1c7841d02fe000c246846503d612140c581850e6a059c01881ad878e293a018c3d3071e00c400b89db038a0ddc35140318062119403581eb006e0bcc1808a8d02df0a540b787bf120e06b21fcc43708621ea46054287877601ac20d840f02fe20aa134c1510999005e18080af0ac9000e001801716420eea0e0c269050d000e1dd8017000606760698c06821f01ac1cd8741131605444d1400386f2000c1dd8c0701a6005a047c569027e043c0fd400380060f4c242808f002d05fe2b4813f020a0612001c46500d605fc0f58017071e12141b18057070e2e3406a8715136226bc4c589b704920674490807d0005015e1dd848506c605d41ff806b0ad204fc087801901fe07ec1338715136226bc4db899b051a015a0bfc41b071e0eec0e088eb00d6005c60380db055a0ea40a1848501b201ac23281eb071e091412788bb093a23ec0bf84f083830de420d83bb002e07041e98485011f035404742ef82e606520e0c1c1007204c4082882a838301ac0c28569105503860fe881a811f1c5423d8c34802f121400b407582fa07ea00bc2ef077601d4603808f01be2b940358295071e0eec246846b0aea278c23281eb180e005c12188eb028605fc23e88fb07f20384603417f80d61d041cd8be0811f0ea403ac379091a0bbc61a8c3300d60a54235857513c605fc22e83d3038201d4454808e88bb0e3c22e41c195be038c0e0445d8e1e091420e417f882230cc035838f0e1e09140bf408f81c6023a0bfcc3315ca0e3c035870f047e05fc2b48a47027d05fe1c783bb08ca01ac0f58c0b03f60f1c23b817f050224cc5ff42ef890a0eec17782fb00d611940f78c07001e2af402884dd0cf50bbe1dd82fb06f201ac1c78241091a1bac27f845d03f6059c4ef82ee8e1f0e9c1c3856903f51bae035846503de02c438a896312861efc1d085c08cd70e4c3134651887e1c3a1f9ca8b07e623721fcc8d50636236a1ddc65101aa0fe21bcc37907751946335839b0dd6194410186528cd719ac2ea43f987f219ae349866a83830c7c0e046e98ace0e1a0ffc6e90f0607fc3a44715986a01ac5f083a111ad19ae1d4866a8db71174474466b8e2a19ac1d086da8e2b080c3358207171d1c3e22084430ff1061e0c381848bab1c8c2ea470d95be29d437f40cf819e0b82376c6e1040a1952375c2070db51ba60fe82030ea51a4e06a86838ea227943a1403980722d7a33dc5cd073618122e9c01b14e2240228acb3d0ba50e8e1d185148cef0274214465f865e0d6a312c1bd153d17563a581ff040e1e1406a867a885311ac2bb852109ca10a40e745d38dd20e5c37545158a2a1c1a29dcbed06b5127639f87390e1e1c943958a5b0e29103624e840d0a2b0e5c38143a387460e6c44a449d87461a0a206c6eb040a196a1f9c00f07e60e3c5f7835b086610b461543f998721d445cd41dd84860952035c06b071e0fe4117835b086610b45f681dd03d105c60b8878c87f32af40354187933a061a1f9c38f06c10b4644888891732222a035c06b077601ac1bc41e188d615fc2a0837905a20784600832a877722241cd870086f30e4c1d0870285d70c7c45941e183c21ca2168c5d70736)) (q (ReplayFast.packedGroup 6 0x1bb45da8abd0061012e0658b47003b007402585e3040617aa025c01d0096000c22184670afa15542e68bb50c0a164c2c880e9008a15d44f1849908ca07c402b8323090e183458f83d7174e2ae41068407034e0a2c26383ad12dd015e00e85930b22173402580e90006110c233857f0a8215f424c860100ae102c20381a3034e0f64508832a80af0a6414f8adb0bf5012e00e80cb0c11007600e80570196012c5db80c901f6015c02586e10193110c1018757141a1a0c06e875a809700740018487009603240ba80e90886119c2ba89e30afa12642d386e10b4a1e7458f83d7174e2ae4105820d080e069c27e82088193012c06587988097032c022801d00ae000c09c80c905ea110c233857d0aaa2ed40a7857f098a15d429484ed0aee13941c5811903fa19dc0258810829f215457f88648097121c0258b63013a0374426885d13e6213a064c44308ce15d44f1857d0932032200ec14f00ae01140658003003a0662134c1a50eb1007622184670afa15543cc86e1176a19e400e8794829f09a402b80450006066422184670afa15542bb8521029e2ed433c801d01c2037414a401d875a007214ac855170a21ca0a7c6f9029e07f406e86f284d3032c02b81398886216414a80dd011d03ee3a18747090e1e7202bc2fd00ad012e0db84430232073402580b907162192064c5a10b461b8410182cd090e1c2a02bc057008a000c22184670afa155407d8bb517220664001844308ce15f42aa80fb176a15fc262857509da15dc27280c9157a0382064c0c902722d8c04886dc827306dc0e6804b01720bcc093cabd10c903ee001844308ce15fc2a0857d09321bfc37085a30b42066410181fd04d21bcc2f486f680af032c3cc808f008a032c38380030886119c2bb84e504061d94232857f098a15d427681f100ae032608c812902562d8c5b0809117d5015e0db82f310d202e44a681cd009703240a581d8808b011402b8126808b015c001844308ce15dc2a38ab70096011429082ed068e0bd43c6405785fa0112025c04500960bf4093404b8006011422184670aee151c55b81190666125415d81670096048c3c483c305fa1e2a025c44305fa0af2022c465000607c406580450096110c23385770a8e04e4232800303e2032c022804b0886119c2bb854700ae03ea13ac1ad0b8224f207dc0b1168e003c1ae83330ae22d3c07b878b013224f202bc0030196011402b404b8f7e25bc1db8253049a091c1b1890d12d62594025896680af119422184670aee151c0f8800f0dda0ccc2b8835d01ee0bcc07d81e0808b032c001844308ce15dc2a38057008a04e63018609169e17aa022c00301960114001844308ce15dc2a382bb092a19e4093823705a1049e13a8852808b110c23385770a8e015c1ae82bb08ca15f424c81f1024e0edc1b182f302720ddc1b68bc107a60f5c5ac844308ce15dc2a382bb008a22421bbc24d15b50db64208b4f0f110d76441887d169e1e4209cc869111a04e43cc412785e6256c05c886910c62d3c3c640578886119c2bb8547057615f424c84950aea173438385a30e021b841998ab709ce08dc09382d10dee0efc02b433b966e2c22065c48d0676000c06583b308ca07c44b787bf031e2af423281f115f22a6c018433b891a066423280cb0006063c15b81f107660c1c00e8af915210ade1d9818f180e23ac0958c22847303646034155826e1e520a7c5cd0dc2283437e411b829e268a03dc15500f503ee05c894a8197000c22184670aee1254290854708ca07c4065800f14c62adc27380fb005e0b8c17980b105da1b8433985eb0b4a1e2c08d8099044a0b644a482b7049a091c0068947128a142411c40fb8006110c2338577019607842908547156e0cec07d83478ce617ac1ae878a8677123422180cb03c2000c23385770a8e2adc1768673029a1e441008c190efa19d43c742ed840a148a065c0030886119c2bb85470576032c176827505e6214a176c44308ce15dc2a382bb092a0ccc55b811902ce0b46199844305e60af42588789118a1e2a15ec6f9118a1bda15dc75f156e04863d1890f02421d0a065c48d019507163c687890a2e1e2a07dc123039a1be454a86fa8197000c06585fd0bd6180c09c85cc819711940f88003090a032c1b180fb10c6011443040fb81720ebc4ad40458886119c2ba852913c615dc24a854714c62adc2738237005e015c3c6879d0f1202e418f8b391446088c176819f01f603e40224057866613b422181b70dca12c402080570df5032e00180cb0e06219444487950273048c5e540cb8006110c233857f0a8215f42aa8339038a0af415d88b10656032c431831f1121032e22184670afe131409c81ab00fa032a15ec6ff096221f215dc443000603e409c886311220c7c16841c58dc21acc55941398aee151c55b84e7005e1254531857d0aaa04e419c857502462e5408e85a10df60af415d81c514290bbe51387b6859b0f5c5d38b1f1572155c2034269853e2f0430e840b1532064c13442ad8b8a19f431042958c12283443b428783721df213ac0030886119c2bb85210c061e4c007809d13fe020c06e887084e70f545e0426981f2137a11bcaab066604640b341e18f1a077610286a0838b0ce41f2823706d904e619c83e7027106b6586887c83331a4c330400180f200020c7c3b306c105fe1a48a60807f) (q (ReplayFast.packedGroup 6 0x15dc2898278861725ec4c58149134509e613c8bc104ae0c2a195c11518390c761b988ad14f90c2e1e98a7c85e304540fd42db871e29a400142d180a22442167c3f1118223f42b488ad070d0ade15b8708822f10e408b89da856f0adc45042cd8cd2199c2888664857b212444e825910f10aee38086f716a61be215bc1a50ecd0a8e1fa8569161d087e0a18159043d0a861c7857b00050806357820110410a5e104801a852b1b9c01b8bc684130b3c104420d89c2083400d428789c22c2c00d427d8da2283c5ae40fb880e0a6407d426d90120e5c40340ff905e03fa11bc3f1068a2e020e9c60b03a61aba105c7dd0416203a112c25f05520a02106cbdf03750826131822083bb086c1e641d78c7a23420e9c0f71109071651a88ec8377097c1e841a9925225bc062895a834709f447b88f1062e23920cdc9571362074c4c941278bb6049c37841598ad205644ac419183220d9c1b489c28323263c1b2899882df27244de82771271053e1fe83ce828f187c32086370a9a185209cc9d713420ef44ea412781721c7a089c71104b21c9a07dc495174a2f4206fc4d715e22fa2064c1131825007641f822710a1003600687eb0192007406f800d000606643b987df03fa08143e8867f01ba2dbc3f1401d803a003406f804b033202ac0148beb151a09b206fc00d0fca012c001800d003a11b42bb85310fba1dcc0fe87d101ba1f8c12c89d905f61f8204dc7d50fb22d4c3e9400d813600345c5409b813600345a540a3982a0b6a04dc01d05f6026a04fc29f178218742058a990145026e006886701360324440409b801a027c44d85b90b6e03a4221801d017e000c233857d0afe12642a080df108a019c516809b10ad03b636e85f30256159206fc61d053e2c045e0840b063a028e0c98a12813f007417d800d10ce12340068443003a000c233809f108a019c0518a2d10ad028e0558a88813f003400188810b7216dc074801d017e027c242889e813f110c233857f0a8215d44f1831f14462ce43e28329041a2a641508a10812b0ad4188405996921e3a027c78903fa203a006c00d05f6007201ec04f00790036064800c808b2f2406f400d8146110c00e8003008a11a42be85550932003404d8abd00b219cc3c8878d0f161e643ca82b3040e1b443de84db176a247c10082a3037606a202cc1b7161200c41028139123d0036221800308d215fc2a085770afa0c040a7819902de19cc3c8878d0b4e16943c9878b0f32027c24d809506660acc112856d01da06ec29e832b001a0f6c1ec82a309650116051801d000601641d983010886119c2bb846501f61e343c58127036a01141d48147006207ac56086e081f7110c0db869f024e077202cc0a30886000c07d82ab0136119c2bb814f02de19cc100877d00b20a020b7c16f1669053e290800f0666053c0db82050ada2c2409cc2b30d4103ee0518443003a000c18084670aee148409c819101f6003a0c8c44313f22cd20b7c547039a2ada07dc0fb0d3d049e159865f0ad9028e05180c986060072051c0c90136028c42888610566000c3c881b7123e2af443f40a38192028c04d801d02de2a240cc40a38192026c001844308ce0644051878d036e07f440980dd1792247c09340a385662af405181b70336247c42140a3856603a40518795062e247c3c780dd0089066e55e844308ce15fc2a081b703fa1b9448f832f10362a2c06e88950ffe21ca0c8c5770a6221343c581fd10220374427831712e905be001844308ce15f42aa85770a42024405480a5033205bc54a878d14e22d6c214416f94e2301c1ad88590df20eb45da88548193026c06480030886119c2bb885110c221f4159833315ce035440b40c98886026c06480030332119c2bb8495046e019c429886305662db20a7c78b152a1e32064c09b0006110c23385770a62053c431884101060374064414f8886119c2bb85210a8e0ccc55b81c5039a07f437280fb109a204415c80dd109d04e60e2879281f7119c2bb8521118a2a5441d40cb862e0c2a064cabb10e1026e180801c80af2e5c3524045836e0a1a00ec01d0fd600743038045003a2d2a022c01d1716011400e805711161e5c2218a3303fa026c42b8a0d01ba21d204dc7050006110c233857f0a8215d429484ed0afa12642f488450136121c17880dd113e219c4f988748137226c2dc85b700061194440848f0c3a0a7c5808bc108ea03e42058297034612e427c850104220d0c1f74057803a015c3cb406f884a2db202bc01d008a226c2dc85b70e0a000c22184670aea13b42bb852109ca151c0db8ab5024607f42128335066e2d8c09680910136024c42b800d05c22a3427a82c110ea2f5c43381d903ae2bd40cd8210808b0074022888b0f2e08e45194045803a000c22184670f2e1c142bb84e5088606dc2588123039e1094048809d10ae12342428a8d1102227c49d8874803b00742f88045003a05bc3b94045808a0074025cb310ee5011600e80030dde012c236857513c615f424c87ed0b5616a43b98045090e1fc458f83d7174e2ae40c88407034e0a2c0374045803a000c02580450fce11b42be84990fca1dcc3f681fd0fa217a43ee829f0da22af43f4404b803a000c02287e7056e1dcc3ef846d013a15dc21084290232063a022c6ef0ee60ccc0918ae2803b012c00e80450006110c233857d0aaa) (ReplayFast.packedGroup 6 0x14400183f1118201b405680a701ce037414381690d05039e0288003071e01ac02582ce80db10bc170405180da003422f8301090a014423282e1151a0b0424681f3075e27344ad89490c4603044b7407b8f2e048c3824051814e02b4036800d05be01443b4897900360ebc5d5405180da003405680a705be037c23280ab03e60d3c073801904e205cc05580ad07fe014420883af125226f44cf8983134e00940c6817700f5039e16f80ad12f22fa2036c345118201b422f816f02da06f421c80e713b6071415583c882df01b447e816f02fe098c0e2417f82de117c1a28c2901ce07120b7c3af11fa097c1a283f1070a05fc05480ba80db0ebc46083f108ca15a4025882b059e10741c0830100da07c4548816f0fb907161d78bb308be0b3a0e0c1c50382237a083c12f17f203540834235846a1a2406e83c285d308143444235840a1dea042c2b3088a0c7c59c8085144a162c2c6858f0a4214ac2a08a9505d20ca40168a4d046a12fa1e2c31f05662b620ddc33f02d62c740dd43c38fb607f43bd4371872a0cc41b843bf8aee15d429889e30329053e08a814e877b02c449e400b897a141c1738293001629da0e2c1c103890eee2f181a50c1109a637d826910d10ea6489835112450d5e2178356874b0d042308be703c50e6e18b8538871b2ab4534427d88ce15f424c827c870f0cfc0a740b7864e02dc5a8438588be23044f787ba865b2b6c0148299065909ae55681e4824b04942e381230bbd088610e826a83bb077412f8220870302b45464357886e079214bca8d015a029c2708296868f097c0144085810a2ce2196c257154d0a8e22d8afc824b04942e4422588b630ba06fc1bd01bd04861a7812081f72d0c3cb40a980c20d1a031c3d701f5012e03182ab00962b6c00b404b80c60aac00b800d0d060f24025825f0501018e00b806306e602a4151806705fa22e2031c0a9002e0894031832c844b02a400b800d044a012c34142a3860602a2121c169182502a6232834f14b202a20f6c25f003502a6006801708ca0d3c054835706e609c403381ed04de03a445c82d305e6123c56d824307ea0a8c4154243876e090c49c89bd1382093c10a892906f301c4282437383621eda1b4c0e10f2902a6232846d06ae00341b480a9179a123a054c57d0932003400b834f011e0bbc0d88ac3151205a4054813086d3119400b835700ce05d40f580bf04de0d3c1db893906d215744944369819a2a221abc68301aa005a16ec22706ae0b7218ac0db06290d8e1c682470709077611f81dc859b281c138c019165109862bf85410afa12642bb851314ca027a025c26116c1005e0258271002d012e0068057009619845698bcd06b22f9401841bb83762d5a025c057001a09c456982cd00950d660b58bc7037601945ab42cd95ca110c234857d093219845a3816b03760b3420481a10976299a166c66107a60f7424b803084e3198402b8ad3001a05ac0dd829114ce104425d426182da2d5a120c34507ea2624120856914fd065645a8363158d01661308a6c80af0d3c5ff8057040a2c1402b8205001a016402b801302321e745108ac915a62f343ca405980ae004c08c800d040a28ac51087950aee15f45648ad30a8e1264568849706b22d1c1e9822717822c2417e879080af015c0098119001a1ac451086a90cc22f345694057887a004c08c8057000628ac4f68577084a0ccc2a384e50a621e5c343835916c6028c04886b7151a0bcc17e86cb0d861b3c2888271158d015e00981191442015c1ce83a10cb61aa43308ad115a5015e0098119144210f423a8a2b13da15dc2be832f084a109c2a384e50a6212641ac82270ce607f410181cf0122015c54682fd05e601641b4819508ea28ac2bb853100b215fc2a082cd06e62914535825707a62b1c4e286bc86e71e043488b0086d31a5c33686c9148a095c5634195875e0b3a02cc6950cd21b1c1c08a311489015e101832f0cc61ad4347816b14d62b441e986b916aa07ec0d081090329004e01e800f17fe0da4569866100d60dcc0f0844106f22c240098b4b06660e1c02b84670aee14c424a89fb02c228e41e2805904ae29b21c3c06b06f20bf45844379888223121b9c36900d62d4c1798b08859b19a4166829f0cdd0db61a28be886d32ffc006866115a62bb40b5801303422c241138acb006226245878ad115ca0f4c5a3843d156109b6035826c837f0d240df4237875e08da0ddc34b037500fe053803e83570e4c0d5429588b63092009c16b0dce0a540098a8d14060d761328a448147151c051433582462fca16dc2050b7907a645a83d30521028e11380a2833b089c1ac403d871600f2069c1bd0d0500f60698199066a00f4195835f086a116c0f440d983e60d9a069c35d033a066201ec35d066a119406c835f085a0da41af803d01a629c201ec061015200f206cc68306f60d7419a82db08ca0db406c835f03e62fb206cc0d906be29c4054837286db06f41b6437381ea03640308a7086db0b5c2368577092a2e2c54f85d486c70f4c5e2435d95a60d741bd833516960d8c018436983e6300a1b3c45b098227ea1b2c3d315010d76242835c86c727ec0b087bd168d0d7619a837b05b611b42bb849516962b94569862500610d1e05680f4868707f410185e0837f06fc5fe431d867e0c7435f433586f6003213cc57d0932))))) (q (q (q (ReplayFast.packedGroup 6 0x110405e80ef01e6181c180800308ce15f424c85eb03fa101c1028299020e17ec18080fc820f17ac10185e101aa04ea07ecadb04fa170a079c301017a181c1ea860481df000c22084670bd6181c2be849917820f54102859904c102f6001844108ce15dc02e82ff06022af405e864f0c8a17ac2a38bba817b17ac07780bd146503be2f580030882119c2bb80bd03fa17ac2a385f7169e172a05ec00d017707cc112405d860211d421e805d017a119c2ba89e3017603bc079807517462af432340f385e60c04307862b157a09f431440ef817610f405e84670aea278c23a805d060215ec1d680ef067e13445d183d30c262b74034863481df11d417e82f30602183c31480590c4614da05dc2f3060217f4077843d017a119c2ba89e308ea01741808075017603cc54680910bd6176421140f3860201642fd40bb887a02f4233857513c613441e98ba300ea0c7c07785770a6211d402e83010bf628e431b8635068a0c04577804b08be0d8c09e80bb01e609341e4828500ca04ea079c45f139a0e0c0ed823308720ac429640ef887a02f4233857513c615dc298847500ba0bcc18086110c4e134403a8ba307a6190431f8a4b00b2095c5bf40bd88ea017421e82f30602000c1cb839d0542184431f8059068a18cc23583bf0572189a02ec43d05fa0bcc180829f00ba02f41ce82eb0c4d02f614f843d08ce1f142bb857d0afe188c18f85130932150453685970b2a187412b827b01de027a02ec29f173a0bcc18082a10f8a017418f862b017a18a2072c3430bd5033654687b916ed02f61d6857a816b046c49040af832212d204bc6df0e6e1dbc08f87c6808f04940234081846a200203ec099012e1dd203cc33f148a04a409580e504c6006a039c2b5077d01c63cb80030f8101a622082a10a22283c3d0405d87ae2a9201bc037010e03cc057404d826e002a024c1a50dc1011e2f285ed023e175a015c94d122603144ae4021914a258a00fc5730a1a130c05e400b92be002c4c98081005624fc0bd8995064a12dc4c6817b0992128c464891904be2634264850b132a011c58d400b92be091400f898f02f6008424f89950016253a010c079005624fc010817b0091011e173894e8057001c0158303054900ae03e898d005601cc4af402b81d2001c191802b049e09244c9898f05120a1a015c0e9064605ec48c895f01fa132425186cc800f05ec066898d00d2001c074804704de09fc497802b003e1b340388580808f001c07480cd02f60abc023892f009a094420c8919130e05e42b0404d932e03341578047125e001c074898d02f609144c78215049e24643668561093e05d4283823b1332104c0838986808f03cc003c069019a001c13f89e6800f0334003801f849e2462003c92f019a001c00f8415055d007e0bd86cd094212ac038898d005609bc02e855c800f021c023804d000e02d44884007819a263402680b5132e24bc0bd86cd094212ac4b98351003e09bc155855d000e05d40d78986803f0abc00983ff003d01a6066824d129e26444c680cd02f6093c1228919131e0a3c086813300d2233a086c0cd048a0c4c4c740cd93260434066895f123226344ca817b1192129c28e84a509960204192828b01fa158c074821280d324bc45d891101e601a2086c99302c604340e2421384de09dc4f3892e838b0134058410d82f62634074858300fb03cc497404d809a264c16982df131a0c04179810d04de01f40b1ca17123101f60bd807d004a232425084a709e6147450c822b0462263c1098217048e26444cb84d3038a0d444cc8973147a0df4503410d931a01344c982d302f6058c4c7821504ce0a3448c8025021a2322146c301142d099e133898c82c70bfc180898d05a605ec12482471232265c03e80251192128425384f30a3a058c133c277125e03cc4f3416382f6186411881c500060e4c1ce89990c260fc430b410d95ae1282026c04d051a0c04179824d05fe265c08682670af6058a133c99102f6000c30c864d04b229b431c4163932e121448d8730821b29b4167404d851a05ec157830105e6093412282ff021a265c4c7804d04ce058c153894f06270b9c4ca404d849e24640bd82d3131a0a341268997048a263c10a804d12e600ec157810d0ad50b3e0bd8623132904ce09986cc851b09bc146895e854f18a4335862c851b0b4c1278919131a01e4012817b048a01244c784a109e628620bdc28d12bd05e60ba810782f205ec4c2810712e50a9617e80b0851b02fc1468919129e030450b893e851b011c5fb428784ee0a9402d425f8492263a0e2c28d038909761fb89d0848701840c5421d8cae1b8c04b85ce83f3081432e406d80da1822073c0e70c0905b6590825f050e2a24043824300ce0a9c0b6825d005208740fc8534854f1edc59081b0850f10b41af8b2104be2a24043824300ce05b412e802901aa14d212fc1b11585090e1a3833f163a05b4121801a8437229402588d6840f0ae41cd4015887e1ebc1894011802200520e2c401054d0176103805c831b02b44ed417f85720c842c4408b889207540458a0082ef109c55a416f80062c420b6c12b0252006a086ca8b06820cfc13340f781ea00ce043803281cf1aa407b887e80db1ab407b888280a301441c7800300d60d1446088fd07e201b43dd8383021a086c073804b1765039e1618b2680db) (ReplayFast.packedGroup 6 0x116c0f58145009904760fe87d7009a1bd205ecb03026e02f2081c3950abd03860b58386815302a42cf82050b4d02be26980ae815303542d781fd0b4d011604c85ea804705e42e6401b858e0b0c16280190152006a00ec01d008a008c025801701c2013c07cc0dd14ba20f2070c01702f6038440880dd14ba213a070c1fd0f15008e00e8045009620fc0bd8850803b007458b804b0466008c41f875501c2013a011c01d162e15dc2988045001a005c11980230eba1e440fe88171822037412b8bdb10dd008e00b80450466008c06e80e114ba1d6a070c01701ba15d4022830114ba1f8c2ff801708ca003418081f1003a05ac06e81f50a5213b40228b13077208cc05c89f512a21e3c0db813d03b2065c081829109b20f4c27b89c50421008e022800d002e008c3be86830aea14a42768465060207c43b98971017227d45fd878f03ee0e044a881690629008e2ba852909da15dc2728045003a2c4c23281fd0fa216bc18081b703e225c44fe80b913ea076440a813501c2256c1298a8d049a2424048819b039e0a6c01140e183fa005c1c9839d01c2014440f4045803a005c022885f01ba05c2022c01d009620ec18480f9109a01143a68b1681f3007443087e104661d6400689dd0f1a15d40fe89e3102603e40f4886c81f30074006804b04661d6418085fd10c220ec3f089dd0afe1504589878d03fa204c0d580f90afa12640db85750b6616d45e6848510ca21a41988393159628845808bc1092608a4111811d06320f8415f8a14835718745498869090a21b20bdc4410b0e145a00ec2f303560074006817b10ba2d4c1c9839d113208dc451417b801a0714428817b038a10f4006823710aa0cc41c9804b069e1e2c25882ba838b10f40d5800d044e2b2c60b8a090aee2c942a3852105ba07343cc82370f2906ae00e804b002e212c41f87dd05e620e4504857513c605941058bf101ae20f20b2c0dd15d220f200ec04b001a09041798165003a2b2c43f4165801a08ec24282f3048206ac11e81fd090a05945a98393073a22520b2c00d069e11943fa8859038a204442a829f14420594399423d97aa2d4c3c541ab80961e2402587dd05e611941a7800d0482012c24288a7002e110c23485770a4207f441c880f1086037441e81ab13fd08ee02582330eaa003412085d507262d4c1798b74846b0e841ce8706846705d40cc4231977a101a10ec94112a6030c48e4217801a2d9a109c1f112de074c00b81ac841326e40c2418b9482062a0edca57031f005c007401980320d340b4818e83af003410041a792ca25bc1a8895c833f14cc098418f84ca0f420aec1ad073e01b2069c0d3031e0e2c17d848303e606641af832b0a1d034e17d80d30906066409581f30749034e0ae812b09060bec0f980d31509057e0b68ad282bb057411e82c9150d05761658be70036041457540b7816e0e541cc8642816f18fc1cf864880fb16ec03e8681013a19c2002c137036e11341988123156a15142a784ed0aa2135427581d503b20dbc1b8815d02be2d8c0cf83df034e030c0024085863e2d441ee80b70b160a7c2a38085039a2c0a0e2c1d71186231a0d7c79700062ada0d2c2050b7d06562a88370832317ac09185cc82f7216437c839f145615dc2ba85470a62278c3c58b2316122ad406e832f084a06544274179843a026404e865282c71104233857f0a8215d44f18a8309a22e8c18f83eb07d22f0c193413d88862dea09dc4410f4104ce0e8804a824b0d245d4411f888e11e208dc0190411043e18e891a821b076c178410796d61e4204ac531012903f6241825c81e707ac02640ef80d611b203cc07906f503961dd85cc817b0764276854481770cec339405d85fe21e407282ff00ae0bcc180805d017a02ec5b340bd90d614fc05e40e585fe1e6c242805705fa0bcc17f830100ba03940e988a110d60ae418b832d10920a7c5b48aa7159e0af45ec87ee81cb0bfc5c340bd90d627d43f7405d85fe0bf4442405786020bfc305830100ba182402b82a1060202f4301839300a2181205ec057054201ac18080170c05015e05e805715162af421a842d01ca0bc461240e5860225c202bc30100ae180a05ec057060200345fc860280af0bcc18080bd0096015c028846d0aea17ac07285f10bfa181446685fe81cb03744b840bd860202f40778a4f01ca17ac1e382da81cb03bc155830115b6035407240ef817a11b4179830101e625c424285fd01de1832079c46d0aee151c0098119156e181a05ec301017a121430640bd88da0c0405e897105e60c042fe80ef95ea03742ff40bd821e06f4533813a80bb0c0417e860105fe0c04077805d017a2ab430281f312e203cc00585f1026e1732079c1f3054502f607e830105fe17ac07780bd05e600f408385770afa1264086839d01e50436180803d0c0503ce0fe85471606080c07985f8820f11b44f082a681fb046401e83010c060c042f5812306021732079c5e715da0d640d08c090c250176077805d0602192c25485770a8e03cc32283310bba17aa079c05d060203bc32584a9072e0bcc317859b017a17ac079861b040a0982079c05900d218ea077c3ff05fa0bfc2478481017b0bcc1808003017a18ac2f580ef0c522af431389eb02461742077c30105e602f4315800309520f545ae857d04ae12643688bc105320a0430740bd8602)) (q (ReplayFast.packedGroup 6 0xa1402b82ff15b6004452a81f3120d00be5468301006e0a12012c025005e242a050c09d084210a204fc43d08861fc204dc90712e101be06e8178805b00b4048830105c225c400d826f00dd024e0e8818e80df027404981aa806b0f5c2ad8a9c80330ecc2bd8216800b0064002806f001a00d45698367021a3092037c01908ca01bc00c8ad30136121400c809f037606c40c3409f8032198204dc01902d6198201acabd006901be02181da806b006401a800d01de15dc24a8b4b001e2b4c19989fb02c20d941e04035803200d4021c0270cc100d623281db003303542438035003a020c00c80350d0600340e2803d02520c5200cc06f006a0034341816d003204fc087846503d6002c243848501d208dc021803d0232026c0838103088611ac2bf85410afa12642bb84e5036e073c1d1808f009e027404f409b8ee602560fe87d080df121c01a801d010500d6242803500de01fe5ec819880df01fc0af8b2300fe01bc08c80ef0afa1264035868305de023a037c0ef0aee151c03580830d060d54033806e80ff013c2438107000a03bc2be849900d6023c020c29f046100d62428041033205b401a80bf01d201fc243808f009e02540fb82e302c5025607781fd0afe15042be849900d6041c047804f0b5a027a03fc041033200f4094800502f501060cc848501aa0102024c08300d62c8c5a9804e806b06642428465006a012455e80d8809308dc243806b01de15dc01a80dd13f605842be8499092a001402487910f321e5c118829f02f202543d2836517710126290854702f20ad44ff8095025a07343018ab7028d00d601a8041811e03bc2be849900d62c8c0418c1700820464177804e808303bc2bb854700d606bc55b8a32806b119424380d3060d009e5ec8ad2800b121c11b845b000a00740138793000a116c00e802710fa001422d801d0196009c21d846b0aee14c42908459006a03cc5144035800a116c00e8027040a07f422c803511a620a406e86c0806b001422d801d004e0814089843b08d6032c42081fd07fe2bfc0bc80350082026c06e8684808315d427681b70082098201ac45701fe037401a40278876115c002811308d6032c22d845901421e440068049004e1e22024c3ff0a29009e2bf85410c3a15f424c85770a42144c5e08c0907a62a640c9807f14fa16943c6825703362a5452f8049004d028606580050876115c089846b0aea13b42bb852108b6003422c8431027a0b6409680a1054205640fe8203039603e40cb804104c2041c533875c81f320fc34e80f9101d065e2d482610fc90566430883b0b66098209ec03d02320acc4328429072e0b5443082791075044e22c8bbf02260acc242886882270014089845b08b2286c29082d90142121443b86ad03fa037440f411388b212140ac888281e72104431831718362762065c45b000a007422c843b022603cc09e846b0aee15fc298854110fa0ad4065413d800a044c07982b508b210ec242879908d615dc29082d9014204f40acca5d10d103ce22d800d01e6065a089c45b000a0034079801d08b210ec089846b0aee15fc298854102b22e240fc80cb8196218a0fcc45b000a007443841598226116c002800d01e609bc1dc801d08b210ec15084670aee1484298815903f22a54457802d02f214444ec829d04b507e642f82a108ce15dc29882b50f1a1a8410183110eb105662bb8531040a05e451c878c8227001422d87910226081409ec451000a116c00684570af605640f5800b020e035432c4113803a21f2079c42f14f50016228879b08a2116c0028805027a1cb2002c00508a22e1a002c45108b607e4002845116d1001600280f308a2115c44b845b08b210ec2188a6701ba1e9c44e83d5067207ec0db85490ada156c2a98ac5176a044a0fdc7fd1002081c3f9400588a2150c002845b08a205b40fcc2e9027a07e2079c45101e6121446840f3800a114422b889708b6116421d8431090a203447181b7056608ec079890306721524215855b0a4e0b6410186d90ee207ec06e816d02c223bc51d88b681e7114422d880d0e0e115c44b821f01e508ee22887cc800b0014228888e800b001411d845108ae225c22c84e30f4e08f406e86bb05661b1211ec45108ae225c271823d0566209211ec45108b21e1a002c00508a2116c5c1400588a2116c3f7845108ae225c002823b88a21c2211cc05d060d02be0578a7c842f044410b423382222b4a010c1d3004104461d9835b085a08e419e8433022208cc2448a5684673094006419581de2f3a081c1550dc100c62bb849500622b9454f8b4a81b7081434d40bd81b6301a002c1b70722113409b80050246040c50f80bd0a8a0b940ca416f846605ba11bcb2301aa2c220b7c16f0912216a0b7c16f14422152119c1230f1505be242878b02de215c5918ad115ed05be1dc885d0f162af44298333091208cc0b7885a8467048c37c415582aa1dca114c777026e1ec2108c2c514a5082e21b81b5157e0b820afc15f0d0507de3c880ef00d6119456980e90b4a098405f830680eb01d45bc879e83d306ec56941c5825600f20b1c0d30f1902a60548162835702a4248409f8152027a0cdc0a90965065e242887682f72af40a08c2482f31e3c0bc881501aa2d220bcc1fd0f1d047e04e811e82e305c44d48405139505c62008403134904f622b8451112e) (ReplayFast.packedGroup 6 0x8411280350082048c05380ad01be238400b80dd02f200740e480290e160ccc12c817e808300b41798007004e00ec0098015015611940f98021044a03bc2bb85310af2005c3cb82fd0f2203740bc87ad04b223fc18787b4804300b4013803b0026001c01a82f301de15d44f1857d093201ac00b804b05fa041c010805108b61214020879880a31e5c016802709e201d459c808f00a21aca025c1230c610056170802c800f00b4170802d05fa066401d802700262f640778107005a119405680a709c202ac0f9804b0afa12640358017069e18c402e836900c6005400382d10292052c12984171239005609a8115117a0052031c631076e023c1958c0903421cea02ec04b033200ec013801317b218c409180ef020e00b417980ad014e13842bf8541002e01441b6808f047e046c3c6805d1601012e0cc803b004e004c5ec802d01de15dc2a3806b002e119454b830103e60bf40838983049a0da44bf8051053e023a01dc02d069e119401d404986ba2b4a01dc301033e07cc08281de806b01ac07785770a8e00b417081af0122282a00ec0ef0aea1e5c0e4801d146610fc19880dd10ce124c15c8178803b28cc06f8892802f01240138199002e0e7400e800d01de06f42be8579007600d442583650a7900ee0138845003b00b417e819917b2007200bc0270332012401d8017002601ac07781190aee151c55b804a8077009c423802d05e6018c013848d00a200a401d884b108620fc2d880a880c7009c2428846807700b4035802e805b00ec00e848d046a08dc031803b002e0664006801d000a009c425809f145615dc298802d01ba30443c4817904ae28342c283210bf60bdc41d402d80c6009c01d87dd000a00b437b4063846e00ec1138a6f003a123411a403b80d608dc5a9803b00fe0126013804e8077009c01d80ef046e01242bc804f037a2114423803500c5012607785770a8e01ac1a9841f0091018e002803b046e009c4518c1710950126077857700d6089c0518070807701ac07785770a8e00ec08c8027046e067403580ef0aee151c55b8199069e0124025cbd9108900ee246802700260d3c02481f500c603bc035834f046e0aec01d804a80c7001411b803b1095012e0b7883f02ca203a01dc06b16a5009e03181990076009c025406380c600ec02580ef0aee151c0358067956e2d2a031c03b05da00ec0318043009500ee0cc834f00ce01a42468373151206c401d8a4280d30664232806915c1018e0258797033201ac031879902021e74034c0110009018e2428063009603bc2bb8547035e046424a879703320ccc0b38b1508ca1e44077817915a606f4572803115d20c6c22f8b09061a30bc15880cf03e5018e02580ef0aee151c0d78119092a1e5c0cc833300d6059c2be8063091a1e62031c4870932018c5724065891a2eda016c1d1003a04cc221848d005a07f43cc806502322aa43c4822705fa2c8a032c1d1003a123423281fd0372110c1d084690aea13b40f5879d17ba075409a8064805b074400e848d103e110c1d081d1002e003423485770a8e0664099880f0b5a1df419a8ab50146048c1118337164600b4211406583620c2a02ec31702f1016614f8a7902f2015e06e800e806f0044429402f85fa0072014c78d03c207f406a881280431e3409186fa80230bfc179802102f200a401782fd006e01940084037805e00a4100401185fa00bc014801100ee0802017c2fd005e0b84219803706be2cbc02b801105e60c040f78253157a2be4005816d167600a401081790366087415b8269020601a45b54037805200bc00880f500ce0202017c3010052008400882f3006e00bc02c805c805f00dc179802f00222af4595835f08c6042416f8438806f1214017803700ce032a01bc0290d0500be010802f006d016602c81a2805f019c01480ad014e08340c68011038e019c01480c9002200bc21c8b2b01010326180802100220bcc0068238805f019c00882f30052118c55e802f157a00841798011060200a40d1805d83e2086c4d94059803a0702014c0d5005100de05680a700222cb414181ed091e003402e402985fa00841798029002200dc0d1830103e2074c4b6405381261f9a01bc011003a00840bc82f3006e293c12b800d17f20c0404981ad10062abc3fb4037891e00a6010817900220bcc2438029003a003401b81bb179a1214608809304da095c401813b0fed00de2438029090a00dc14283010022003400e8245049a15ec109876d00a500de0088a1d0602015c0f88037120d014e049826c80530174010c0290042037455e801103b5008602c802900420044006845700a62a3416180cd014e281c0648b86819b016400881d68043016417e830100220334071802080ef007403b40cd85fa2b8417e80dd00522af40088081970e00be00e81fe80530164014824d005d008600681f1004100a65468301006e0c04040828500522cbc066408180220c040f78b2d05e60c24398895b001a049c44b8145009a0202008c011033100a612683608023004415582a906020b4c137824f05fe091412681f30a76034c07980e900ce00a4247845b01b21cc449489bd138224e410a837881b304940d880d9158503ce0f980d315a503661e5817281a7089424740cb8362062a032c10700d21dfa008c199050a0c040328011006e1592008c3010332))) (q (q (ReplayFast.packedGroup 6 0x23400183b1157a09c457d800f060a17344e4845300160e240a9843317ea2492006c0111392255c02089c700060ed457d82ff048e00c41298aa1137e24944a3829305ce0032020c30500050046001800f071e010422a83050b9a02dc5f68011045e10e2020caf900160104021c1b113490106001800f02a200fe18285cc807b000c00784890079003e0078c3112d5003e00180bf05fe003c0198946807b0394606403b88de000a01bca3900dd00861568020804f14942a58026805b04bc015802d124d00c6001824d08e500be2418002805b025c18d8218804f05dc274402180da0ef200bc003071e120c00b801b003a0be40108895072a22340168361003e2be4013804d0ff5007e0018455003d00b6001838f09061eac3e787c9072a0be444687b3078a0f4c07d838d015d008600182f90006007400d8017090600843cc8029004f08dc4518b410fd900863cc800308a6007e0fe8c2f103d007617f80028037000c17f800305f20e6400b8483003621943ca8399046e047c44c401b80060be41cf8483157a1e4c1cf8863073e08dc08f8890802f220c1cc839f10fe2af443e40158912000a009c2f900050016245800380060012008c43306b5000e06a8002801f255c060896a801b030c00f400786960772001c00316cd001652b8003800e0bf4001800508ca005c00e4007800e004c5914007802a001c077857d093201ac00e8011001e05b401e8129000607140028013001a006c3c4836909e214dc18a802117c5006e00380ef0aee007401e81190026006c05089708037001c077857709ca003c00e8011007a04640018005075606040358129038a03d404880a5039e15640da85d3005100560098015091a023a00ac003003a0cfc00a8a8b0f31005600e801300060cfc00281fd002a2a2c41b4015800e03bc00e8013001e041c001833f00e6002606b8178800f0074006803d155a11940f5800b002a001c09b8013012a0552003c00300220074006803d155a11940f5800b000a0eac0c0817d002600540038741016a268c4988151136a094412589ab136200244d6401180261a0a002c0130d06003c0028013001a000c00a846505e61214243802703d600440a2800b0602006c539802d006200f41508b2f025200bc0768577048e14c40838297007e05e412b89d906d204741144031876e0b440cf87c308fe042a016c33f069a0edc016402781de15dc29884e508b6003c001800505e6004c008801b14e600c419f803d165e10e408c80271852082c123811b042205e412b89d90f1900c6002800f090a000c008801b14e6119418081f308b6003400a83b70362082408a8169005b04c416840198ad2070c0a1401381aa003e007800317f2000c330800d001e004c17e800501c21a2c00c4013805a003c00c80030cc2004c1798ad300f205e41028b1914ba1a82017c0ef0ca211a2009c02d00260464007801900061984006800501c200bc018819503fa205c06d8205087a167434686990cee0982018c0030cc20034007800501c21032017c0030cc20034007800501c22bca016c003001e07a4330402187ba2f0417a87908033006402180028033001c0108ad300060cfc0168661001a119403c835d148a05e412b86ab003203841c7800d005a004c57c801508ca001417981eb090e002c3c8813b045100b63308003005a06ec0af402d800e00860498778801b00340018021005a00bc55e800706b2299c57d843708620b345448052805f000c016834515a205ac60e8007157a09c402b835c805b001c55e80828043000c0cc8abd000e2f64041400d957a00b2001c00d0042000c00e802f033204440b684f1009e041c40e8b3b1646296c05e8178805f003400e8233033100360108b73000700bc0068003003a00840b68ae4801b0084006800315ca0374278400d801a0074001848d00422af4425817901de15dc24a88a311322e8444f402f8006008416b4003805e2b4c006801d005e000c5158021037a2af4018402f85fa0c0c017803594aa03da017c01d005e11940f9800d007a04ac01a8087016500d600e803d01ea28fc48389fb12e100be00e848d002a01940178abd0e8e2d3427d402f8ec6019400e801500aa2af43b0401d803a003a016c0070ebd007606a801c804300b40108487000e21f2016c487001a2af4010802d020d009e243810680431214002800d00422af4008802d004e023a016c1bd05e20a52013c00d01de15f424c8003103a009c0fe878904e61e52013c81b04e6203a010c005000e12143c9802103fa2062010c88d05e6218c1698059006e2102007c007001d00760038082802f2fe424740158dc218c410280d50ca9001e0cc8027005a001c21982c50586005c024801500d603bc2bb8547004e005c009811900cd005e00e8119000e06640168017085e009c16184370036088400a806b058210cc0c28189003a01844ed8117037e0cac242848d082e10440108797045a04e2010c015000e01ac158812303921c0c48f8704802f058400e8017002a03bc0168007058605e40cc8027003615dc24a857505820ac4010833300f5008651d8797039200a42208492803b001c01682c10332009c00d801501de15dc298854700d60b0c0bc82b1156e0bf40148a3711010056017802c800f00b4017802d05e6001c013803b00260054055846503e6) (ReplayFast.packedGroup 5 0xddc5d88089175a050400d892a8003000c00e8015003209340068253048e007c2f585cd024625f4489800105ce260200fc01d0016010c00a8019049a00341298bed018a1374483891500562ec40448121175a0ddc0a0890500370d5c13b8049009d00661a78c05034e006c06280c1003200d4019803080370d3c2f585cd024602dc4c14019875224a2007c02900be08da001c01b0052003c00a8003112a009c30480150016007400c801f0f9d009e005803d045e0054021833f029e079200cc23711360f8c1e24003803a006c0148015000600640138237078a0f5c5a64027803a002c0e885eb0c0a08dc1ee808500bd000e306800f007a006c0148015004e1f2c025879707aa000c00b870a804f007411b81fd159a147c2978823006e2d1200dc7910016010c0fe8c2f102d0066025800f90c6003c448831f10f9003e4488889002a22341ee83fd139d002e002800f0016005400c8041003a00fc55e86ff006a006c01388bb1222060c45c40278ad2159c60e401b910606cc0978219173e25da00cc00b002a006437787730fda0104009801d0be200a411b8abd159a027401340198032007411b40198016006400a8041002600fc2e68609005200bc55e860d0c060c7c1cf89cc8033006c0058015000a004c00c8029005e005c5a0870a8037002c002801b008217aa00dc6e1002a1e6400d8019802600fc49a8028801700140208013003a011402a8029046e002c02885eb0dc21e54023804d041e00643be4051801606dc4fb85cd0c0a0144026813708ea00641f6808a80171fa42f88773089607f456687d10a3e00644f1852900162d941b58b3900a50116002804500ab1e4443f86ff0fca07f40268019102d0116009804500aa00bc3854055803a01040098029046e0144029c02f0fe1009e01387e680a3011c028802f0c1901460db844f0172079c277802f03b204dc44c4047805e1e72022c31f0051003e00e800e807704bc02380e512ed003e002800f0dda0054020803d0162008455e803b129224f41cc80e680770104022400f800a005401d8041002602c40108023006217041cf833b12b6003c3c54031929200c449e40238162008c3df893c808b0cec05d8045046d000e07e8002809721ec001404981e2000a021c455000500fe1d88002807b0ed4001403182ba1efa008c4710005003e2f580990bde01f2006c003001e00344bf8011076a01042f585cd0246180a008c003001e272401f8015001a25fc0ab8042801b000c2448003001e00341d88305157a27242e6803d05fe2bec0ba89571542251c0088249124a056c0a989a50016060c2b3893703a203aa008c0030762)) (q (ReplayFast.packedGroup 3 0x1c5f380390f6e0032009c0010016000c0ef837506fe0952007c171002e1c1a006c02d0075000e0018041003a00d2001c001002a010455e8013003a00fc1278021016200340018019029a221c58c833b12921004007401994a2069a001c0b104e9000600980410016010c001834f003a00041388afb04d62a8421b81bd17ea026a000c00b17da010c00a801d00060064129824d048e0034000894b12ca24344ae8967004a064410a82890ade137448380e901122eb4496827700b612b4257850b0a06147458d822b0ac60b9c5024001800600740058043002a0064126800d04a62fb40008955129a04840c884dd120e) (q (ReplayFast.packedGroup 2 0x400a8abd003a00fc0588023001200c400b8929018e25ba004c5eb034a001e0008007007e002c021804103c60e9c00a8003157a002411f8be7036200e4121803b001e06a2004c03f0016010c12280d0800f00540098009000e0aba004c01507f5001e0058001002a06c455e80410006010c00489e903c6) (ReplayFast.packedGroup 0 0x11005e001402080070006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17949 : (runProg 6 (evenMask 217) (s17949,get4 s17949 0) p17949).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4013 := (m.poolC true [11, 42] [2] 0 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4029 := (m.poolC true [11, 50] [2] 0 0 (by decide))
  have Z4045 := (m.poolC true [11, 62] [2] 0 0 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4433 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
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
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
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
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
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
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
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
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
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
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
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
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h32 h64 h69 h77 h79 h84 h90 h96 h98 h100 h108 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u87 := (R u79 (R u71 Z330 71) 79)
  have u103 := (R u79 (R u71 Z331 71) 79)
  have u13 := (R u77 Z599 77)
  have u15 := (R u79 Z705 79)
  have u80 := (R u79 (R u77 (R u71 Z733 71) 77) 79)
  have u75 := (R u79 (R u77 (R u71 Z742 71) 77) 79)
  have u95 := (R u79 (R u77 (R u71 Z745 71) 77) 79)
  have u111 := (R u79 (R u77 (R u71 Z746 71) 77) 79)
  have u94 := (R u30 Z1500 30)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have good : Claims4 f s17949 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z5486,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u62 (R u30 Z1510 30) 62),Z2884,(R (R Z4831 u32 32) u96 96)⟩,⟨⟨(R u7 Z343 7),(R (R Z5634 u32 32) u96 96),(R u7 Z343 7),(R u7 Z343 7)⟩,(R (R (R Z1971 u98 98) u110 110) u118 118),(R (R (R Z3263 u95 95) u111 111) u125 125),Z4956⟩,⟨⟨(R u1 Z814 1),Z5868,(R u1 Z814 1),(R u1 Z814 1)⟩,(R u108 (R u100 Z2283 100) 108),Z3633,(R (R (R Z5121 u32 32) u84 84) u96 96)⟩,⟨⟨Z1108,(R (R Z7528 u28 28) u111 111),Z1108,Z1108⟩,Z2659,Z3866,(R Z5333 u90 90)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5519 u32 32) u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z1706 u98 98),(R u57 Z2940 57),Z4865⟩,⟨⟨Z459,(R (R Z5650 u32 32) u96 96),Z459,Z459⟩,Z2045,Z3352,(R (R Z4982 u32 32) u96 96)⟩,⟨⟨Z877,(R (R Z6839 u28 28) u95 95),Z877,Z877⟩,Z2413,Z3708,(R Z5164 u84 84)⟩,⟨⟨Z1182,(R Z7685 u111 111),Z1182,Z1182⟩,Z2681,(R (R (R Z4137 u32 32) u84 84) u96 96),(R Z5365 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5602 u32 32) u96 96),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u100 Z1799 100),(R u57 Z3021 57),Z4890⟩,⟨⟨Z547,Z5766,Z547,Z547⟩,(R u121 Z2112 121),Z3425,Z5023⟩,⟨⟨(R (R (R Z966 u67 67) u84 84) u87 87),(R Z7118 u28 28),(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,(R u121 Z2541 121),Z3762,(R Z5190 u84 84)⟩,⟨⟨(R u121 Z1277 121),(R Z7752 u28 28),(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R (R Z2741 u54 54) u61 61),Z4745,(R Z5401 u90 90)⟩⟩,⟨⟨⟨Z290,(R (R Z5618 u32 32) u96 96),Z290,Z290⟩,Z1905,(R u121 Z3060 121),(R (R Z4924 u32 32) u96 96)⟩,⟨⟨(R u79 (R u77 Z638 77) 79),Z5810,(R u79 (R u77 Z638 77) 79),(R u79 (R u77 Z638 77) 79)⟩,(R (R (R Z2187 u98 98) u110 110) u122 122),Z3546,(R (R (R (R Z5075 u32 32) u84 84) u90 90) u96 96)⟩,⟨⟨Z1023,(R (R Z7434 u28 28) u80 80),Z1023,Z1023⟩,(R (R (R Z2612 u98 98) u118 118) u122 122),Z3823,(R (R Z5242 u32 32) u96 96)⟩,⟨(R Z1389 u95 95),Z2832,Z4770,(R (R Z5434 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z5496,(R u1 Z14 1),(R u1 Z14 1)⟩,(R (R u30 Z1521 30) u32 32),(R (R Z2900 u54 54) u64 64),(R (R Z4835 u32 32) u96 96)⟩,⟨⟨(R u65 Z421 65),(R (R Z5638 u32 32) u96 96),(R u65 Z421 65),(R u65 Z421 65)⟩,(R u7 Z1984 7),(R u128 (R u126 Z3301 126) 128),Z4964⟩,⟨⟨(R u65 Z845 65),(R (R Z6754 u28 28) u75 75),(R u65 Z845 65),(R u65 Z845 65)⟩,Z2295,Z3644,(R (R (R Z5125 u32 32) u84 84) u96 96)⟩,⟨⟨(R (R Z1127 u94 94) u118 118),Z7586,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,Z2663,Z3881,(R (R (R Z5341 u32 32) u90 90) u96 96)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5553,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1731,(R u57 Z2947 57),Z4871⟩,⟨⟨Z477,Z5715,Z477,Z477⟩,(R u100 Z2067 100),Z3372,(R (R Z4986 u32 32) u96 96)⟩,⟨⟨Z897,(R Z6846 u28 28),Z897,Z897⟩,(R (R (R Z2477 u44 44) u46 46) u64 64),Z3716,(R Z5172 u84 84)⟩,⟨⟨(R Z1203 u32 32),(R Z7696 u28 28),(R Z1203 u32 32),(R Z1203 u32 32)⟩,Z2693,(R (R Z4317 u32 32) u96 96),(R Z5376 u90 90)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z5606 u32 32) u96 96),(R Z163 u36 36),(R Z163 u36 36)⟩,(R u108 (R u100 Z1853 100) 108),(R u57 Z3031 57),Z4895⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z5777,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,(R u121 Z2123 121),Z3471,Z5031⟩,⟨⟨Z971,(R Z7135 u28 28),Z971,Z971⟩,(R u121 Z2548 121),Z3778,(R Z5202 u90 90)⟩,⟨⟨(R u30 Z1293 30),(R Z7761 u28 28),(R u30 Z1293 30),(R u30 Z1293 30)⟩,Z2761,(R (R Z4752 u84 84) u90 90),(R Z5409 u90 90)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R (R Z5622 u32 32) u96 96),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,(R (R Z1921 u69 69) u103 103),(R (R (R Z3093 u28 28) u58 58) u64 64),Z4930⟩,⟨⟨Z652,Z5818,Z652,Z652⟩,(R Z2210 u44 44),Z3569,(R (R Z5083 u84 84) u90 90)⟩,⟨⟨Z1056,(R (R Z7447 u28 28) u80 80),Z1056,Z1056⟩,Z2623,Z3830,(R (R Z5246 u32 32) u96 96)⟩,⟨(R (R Z1393 u75 75) u95 95),Z2842,(R Z4784 u90 90),(R (R Z5438 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5511 u32 32) u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R Z1577 u15 15) u32 32),(R u128 Z2913 128),Z4853⟩,⟨⟨Z440,(R (R Z5642 u32 32) u96 96),Z440,Z440⟩,(R u7 Z1992 7),Z3317,Z4970⟩,⟨⟨(R u65 Z853 65),Z6795,(R u65 Z853 65),(R u65 Z853 65)⟩,(R (R (R Z2320 u13 13) u46 46) u61 61),Z3665,(R Z5146 u84 84)⟩,⟨⟨(R u7 Z1137 7),(R Z7591 u28 28),(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2667,(R (R Z3997 u32 32) u96 96),(R (R (R Z5345 u32 32) u90 90) u96 96)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5574,(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z1738 u36 36),(R u121 Z2957 121),Z4876⟩,⟨⟨(R Z489 u90 90),Z5741,(R Z489 u90 90),(R Z489 u90 90)⟩,Z2083,Z3382,(R (R Z4990 u32 32) u96 96)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z6992 u28 28) u95 95),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,(R u57 Z2509 57),Z3735,(R Z5178 u84 84)⟩,⟨⟨(R (R (R (R Z1233 u72 72) u84 84) u87 87) u96 96),(R (R Z7736 u28 28) u95 95),(R (R (R (R Z1233 u72 72) u84 84) u87 87) u96 96),(R (R (R (R Z1233 u72 72) u84 84) u87 87) u96 96)⟩,(R u100 Z2700 100),(R (R Z4425 u32 32) u96 96),(R Z5385 u90 90)⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u72 72) u84 84),(R (R Z5610 u32 32) u96 96),(R (R (R Z188 u67 67) u72 72) u84 84),(R (R (R Z188 u67 67) u72 72) u84 84)⟩,(R u100 Z1863 100),(R u121 Z3045 121),(R Z4904 u84 84)⟩,⟨⟨(R u108 Z592 108),Z5786,(R u108 Z592 108),(R u108 Z592 108)⟩,Z2131,Z3505,Z5041⟩,⟨⟨Z977,(R (R Z7228 u28 28) u75 75),Z977,Z977⟩,Z2576,Z3784,(R (R Z5222 u32 32) u96 96)⟩,⟨⟨Z1341,(R Z7768 u28 28),Z1341,Z1341⟩,(R (R Z2770 u118 118) u125 125),(R Z4759 u84 84),(R (R Z5418 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u7 Z335 7),(R (R Z5626 u32 32) u96 96),(R u7 Z335 7),(R u7 Z335 7)⟩,Z1925,(R u128 (R u108 Z3116 108) 128),(R Z4937 u90 90)⟩,⟨⟨(R u30 Z669 30),Z5837,(R u30 Z669 30),(R u30 Z669 30)⟩,(R u108 Z2269 108),Z3575,(R Z5100 u84 84)⟩,⟨⟨(R Z1074 u69 69),Z7490,(R Z1074 u69 69),(R Z1074 u69 69)⟩,Z2637,Z3840,Z5310⟩,⟨(R (R Z1445 u84 84) u96 96),Z2852,(R (R Z4800 u32 32) u96 96),(R (R Z5442 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z5515 u32 32) u96 96),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u1 Z1672 1),Z2923,Z4857⟩,⟨⟨Z453,(R (R Z5646 u32 32) u96 96),Z453,Z453⟩,Z2030,Z3335,Z4976⟩,⟨⟨Z864,(R Z6808 u28 28),Z864,Z864⟩,Z2403,Z3689,(R Z5156 u84 84)⟩,⟨⟨(R u7 Z1145 7),(R Z7596 u28 28),(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2673,Z4029,(R (R (R Z5349 u32 32) u90 90) u96 96)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5598 u32 32) u96 96),(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1787 u36 36),(R (R (R u121 Z2964 121) u122 122) u125 125),Z4881⟩,⟨⟨Z503,Z5753,Z503,Z503⟩,(R u57 Z2095 57),Z3388,Z5018⟩,⟨⟨Z935,(R Z6999 u28 28),Z935,Z935⟩,(R u57 Z2518 57),Z3756,(R Z5183 u84 84)⟩,⟨⟨(R u57 Z1248 57),(R (R Z7742 u28 28) u98 98),(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2719,(R (R Z4455 u32 32) u96 96),(R Z5391 u90 90)⟩⟩,⟨⟨⟨Z247,(R (R Z5614 u32 32) u96 96),Z247,Z247⟩,Z1879,(R u121 Z3056 121),(R Z4914 u84 84)⟩,⟨⟨(R u77 Z631 77),Z5796,(R u77 Z631 77),(R u77 Z631 77)⟩,(R (R (R Z2159 u44 44) u46 46) u58 58),Z3522,Z5054⟩,⟨⟨Z986,(R (R (R Z7254 u28 28) u75 75) u111 111),Z986,Z986⟩,(R (R Z2586 u54 54) u58 58),Z3803,(R (R Z5238 u32 32) u96 96)⟩,⟨(R Z1365 u28 28),Z2828,(R Z4764 u84 84),Z5425⟩⟩,⟨⟨⟨(R u7 Z339 7),(R (R Z5630 u32 32) u96 96),(R u7 Z339 7),(R u7 Z339 7)⟩,(R (R Z1945 u46 46) u54 54),(R (R Z3232 u61 61) u64 64),(R Z4946 u90 90)⟩,⟨⟨Z776,Z5854,Z776,Z776⟩,(R u108 (R u100 Z2276 100) 108),Z3611,(R (R (R Z5117 u32 32) u84 84) u96 96)⟩,⟨⟨Z1079,Z7520,Z1079,Z1079⟩,Z2652,Z3860,(R Z5321 u90 90)⟩,⟨(R u77 Z1490 77),(R (R Z2874 u87 87) u103 103),Z4821,Z5476⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5488,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u62 (R u30 Z1518 30) 62),Z2885,(R (R Z4832 u32 32) u96 96)⟩,⟨⟨(R u7 Z344 7),(R (R Z5635 u32 32) u96 96),(R u7 Z344 7),(R u7 Z344 7)⟩,(R (R (R Z1975 u98 98) u110 110) u118 118),(R u128 (R u126 Z3291 126) 128),Z4959⟩,⟨⟨(R u1 Z823 1),Z5869,(R u1 Z823 1),(R u1 Z823 1)⟩,(R u108 (R u100 Z2286 100) 108),Z3635,(R (R (R Z5122 u32 32) u84 84) u96 96)⟩,⟨⟨Z1114,(R Z7529 u28 28),Z1114,Z1114⟩,Z2660,Z3868,(R Z5334 u90 90)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5520 u32 32) u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1718,(R u57 Z2941 57),Z4868⟩,⟨⟨Z461,(R (R Z5651 u32 32) u96 96),Z461,Z461⟩,Z2050,Z3353,(R (R Z4983 u32 32) u96 96)⟩,⟨⟨Z879,(R (R Z6840 u28 28) u98 98),Z879,Z879⟩,Z2454,Z3710,(R Z5165 u84 84)⟩,⟨⟨Z1189,(R (R Z7688 u28 28) u95 95),Z1189,Z1189⟩,Z2684,(R (R (R Z4139 u32 32) u84 84) u96 96),(R Z5366 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5603 u32 32) u96 96),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R (R Z1817 u67 67) u103 103),(R u57 Z3022 57),Z4891⟩,⟨⟨Z548,Z5774,Z548,Z548⟩,(R u121 Z2115 121),Z3427,Z5025⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R (R Z7128 u28 28) u95 95),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,(R u121 Z2542 121),Z3763,(R (R (R Z5195 u32 32) u90 90) u96 96)⟩,⟨⟨(R u121 Z1279 121),(R Z7753 u28 28),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R (R Z2743 u54 54) u61 61),Z4746,(R Z5402 u90 90)⟩⟩,⟨⟨⟨Z291,(R (R Z5619 u32 32) u96 96),Z291,Z291⟩,Z1914,Z3069,Z4927⟩,⟨⟨(R u79 (R u77 Z641 77) 79),Z5814,(R u79 (R u77 Z641 77) 79),(R u79 (R u77 Z641 77) 79)⟩,Z2189,Z3547,(R (R Z5078 u84 84) u90 90)⟩,⟨⟨Z1044,(R (R (R Z7444 u28 28) u80 80) u95 95),Z1044,Z1044⟩,Z2613,Z3824,(R (R Z5243 u32 32) u96 96)⟩,⟨(R (R Z1390 u75 75) u95 95),Z2836,(R (R Z4771 u32 32) u96 96),(R (R Z5435 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5502,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1566,(R (R Z2904 u54 54) u64 64),(R (R Z4836 u32 32) u96 96)⟩,⟨⟨(R u65 Z422 65),(R (R Z5639 u32 32) u96 96),(R u65 Z422 65),(R u65 Z422 65)⟩,(R u7 Z1986 7),(R u128 (R u126 Z3302 126) 128),(R (R Z4966 u32 32) u96 96)⟩,⟨⟨(R u65 Z847 65),(R Z6779 u80 80),(R u65 Z847 65),(R u65 Z847 65)⟩,(R (R Z2316 u46 46) u61 61),Z3645,(R (R (R Z5126 u32 32) u84 84) u96 96)⟩,⟨⟨(R (R Z1128 u94 94) u118 118),(R (R Z7588 u28 28) u95 95),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,Z2664,Z3882,(R (R (R Z5342 u32 32) u90 90) u96 96)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5557,(R u1 Z42 1),(R u1 Z42 1)⟩,(R Z1734 u36 36),(R (R (R u57 Z2948 57) u58 58) u61 61),Z4872⟩,⟨⟨Z479,Z5731,Z479,Z479⟩,(R u100 Z2068 100),Z3373,(R (R Z4987 u32 32) u96 96)⟩,⟨⟨Z909,(R (R Z6907 u28 28) u75 75),Z909,Z909⟩,(R (R (R Z2480 u44 44) u46 46) u64 64),Z3719,(R Z5173 u84 84)⟩,⟨⟨Z1205,(R (R (R Z7733 u28 28) u95 95) u98 98),Z1205,Z1205⟩,Z2694,(R (R Z4319 u32 32) u96 96),(R Z5379 u90 90)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z5607 u32 32) u96 96),(R Z164 u36 36),(R Z164 u36 36)⟩,(R u100 Z1854 100),(R u57 Z3032 57),Z4897⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z5778,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,(R u121 Z2125 121),Z3472,Z5032⟩,⟨⟨Z973,(R (R (R Z7192 u28 28) u75 75) u80 80),Z973,Z973⟩,(R u121 Z2550 121),Z3780,(R Z5203 u90 90)⟩,⟨⟨(R u30 Z1294 30),(R Z7762 u28 28),(R u30 Z1294 30),(R u30 Z1294 30)⟩,Z2764,(R Z4754 u84 84),(R Z5411 u90 90)⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),(R (R Z5623 u32 32) u96 96),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,(R Z1922 u69 69),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z4931⟩,⟨⟨Z663,Z5821,Z663,Z663⟩,(R Z2212 u44 44),Z3570,(R (R Z5085 u84 84) u90 90)⟩,⟨⟨Z1058,(R (R Z7448 u28 28) u80 80),Z1058,Z1058⟩,Z2632,Z3833,Z5277⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),Z2843,(R (R (R Z4786 u32 32) u90 90) u96 96),(R (R Z5439 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5512 u32 32) u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1659,Z2914,Z4854⟩,⟨⟨Z443,(R (R Z5643 u32 32) u96 96),Z443,Z443⟩,(R u7 Z1995 7),Z3319,Z4971⟩,⟨⟨(R u65 Z854 65),(R Z6796 u28 28),(R u65 Z854 65),(R u65 Z854 65)⟩,(R u77 Z2339 77),Z3672,(R Z5147 u84 84)⟩,⟨⟨(R u7 Z1139 7),(R Z7592 u28 28),(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2668,(R (R Z3999 u32 32) u96 96),(R (R (R Z5346 u32 32) u90 90) u96 96)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5578,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1765,(R u121 Z2961 121),Z4877⟩,⟨⟨(R Z490 u90 90),Z5744,(R Z490 u90 90),(R Z490 u90 90)⟩,(R u57 Z2086 57),Z3384,Z5015⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z6993 u28 28) u98 98),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,(R u57 Z2512 57),Z3737,(R Z5180 u84 84)⟩,⟨⟨(R (R (R Z1234 u72 72) u84 84) u96 96),(R (R (R Z7738 u28 28) u95 95) u111 111),(R (R (R Z1234 u72 72) u84 84) u96 96),(R (R (R Z1234 u72 72) u84 84) u96 96)⟩,(R u100 Z2704 100),(R (R Z4433 u32 32) u96 96),(R Z5387 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5611 u32 32) u96 96),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R u108 (R u100 Z1864 100) 108),(R u121 Z3046 121),(R (R Z4905 u84 84) u90 90)⟩,⟨⟨(R u79 (R u77 Z626 77) 79),Z5790,(R u79 (R u77 Z626 77) 79),(R u79 (R u77 Z626 77) 79)⟩,Z2136,Z3506,Z5042⟩,⟨⟨Z980,(R (R Z7238 u28 28) u75 75),Z980,Z980⟩,(R (R Z2581 u54 54) u58 58),Z3786,Z5229⟩,⟨⟨Z1358,(R (R Z7770 u95 95) u98 98),Z1358,Z1358⟩,Z2825,(R Z4760 u84 84),Z5420⟩⟩,⟨⟨⟨(R u7 Z336 7),(R (R Z5627 u32 32) u96 96),(R u7 Z336 7),(R u7 Z336 7)⟩,Z1928,(R u108 Z3117 108),(R (R (R Z4939 u32 32) u90 90) u96 96)⟩,⟨⟨(R u77 Z683 77),Z5838,(R u77 Z683 77),(R u77 Z683 77)⟩,(R u108 (R u100 Z2270 100) 108),Z3598,(R (R (R Z5102 u32 32) u84 84) u96 96)⟩,⟨⟨(R (R Z1075 u69 69) u87 87),(R Z7491 u28 28),(R (R Z1075 u69 69) u87 87),(R (R Z1075 u69 69) u87 87)⟩,Z2645,Z3854,(R (R (R Z5314 u32 32) u90 90) u96 96)⟩,⟨(R (R (R Z1446 u84 84) u90 90) u96 96),Z2856,Z4803,Z5462⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z5516 u32 32) u96 96),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,(R u65 Z1698 65),(R u128 Z2924 128),Z4858⟩,⟨⟨Z454,(R (R Z5647 u32 32) u96 96),Z454,Z454⟩,Z2032,Z3337,Z4978⟩,⟨⟨Z868,Z6816,Z868,Z868⟩,Z2404,Z3691,(R Z5157 u84 84)⟩,⟨⟨(R u7 Z1146 7),(R (R Z7643 u28 28) u95 95),(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2675,Z4045,(R (R (R Z5350 u32 32) u90 90) u96 96)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5599 u32 32) u96 96),(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1788 u36 36),Z3018,Z4882⟩,⟨⟨(R Z514 u15 15),Z5754,(R Z514 u15 15),(R Z514 u15 15)⟩,(R u57 Z2097 57),Z3415,Z5019⟩,⟨⟨Z940,(R (R Z7043 u28 28) u75 75),Z940,Z940⟩,(R u57 Z2524 57),Z3758,(R Z5184 u84 84)⟩,⟨⟨(R u57 Z1250 57),(R (R Z7743 u28 28) u98 98),(R u57 Z1250 57),(R u57 Z1250 57)⟩,Z2732,Z4736,(R Z5395 u90 90)⟩⟩,⟨⟨⟨Z268,(R (R Z5615 u32 32) u96 96),Z268,Z268⟩,Z1894,(R u121 Z3057 121),(R Z4918 u84 84)⟩,⟨⟨(R u77 Z632 77),Z5797,(R u77 Z632 77),(R u77 Z632 77)⟩,(R (R Z2161 u46 46) u58 58),Z3524,(R (R (R Z5060 u32 32) u84 84) u96 96)⟩,⟨⟨Z989,(R (R Z7255 u28 28) u75 75),Z989,Z989⟩,(R (R (R Z2607 u98 98) u118 118) u122 122),Z3805,(R (R Z5239 u32 32) u96 96)⟩,⟨Z1369,Z2829,(R Z4766 u84 84),Z5429⟩⟩,⟨⟨⟨(R u7 Z340 7),(R (R Z5631 u32 32) u96 96),(R u7 Z340 7),(R u7 Z340 7)⟩,(R (R Z1948 u46 46) u54 54),(R (R Z3233 u61 61) u64 64),(R Z4947 u90 90)⟩,⟨⟨(R (R Z779 u15 15) u32 32),Z5855,(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,(R u108 (R u100 Z2277 100) 108),Z3613,(R (R (R Z5118 u32 32) u84 84) u96 96)⟩,⟨⟨Z1088,(R (R Z7522 u28 28) u95 95),Z1088,Z1088⟩,Z2655,Z3861,(R Z5325 u90 90)⟩,⟨(R (R (R Z1495 u94 94) u95 95) u125 125),(R (R Z2875 u87 87) u103 103),(R (R Z4827 u32 32) u96 96),Z5478⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5492,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u62 (R u30 Z1519 30) 62),Z2897,(R (R Z4833 u32 32) u96 96)⟩,⟨⟨(R u1 Z389 1),(R (R Z5636 u32 32) u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,(R (R (R Z1976 u98 98) u110 110) u118 118),(R u128 (R u126 Z3292 126) 128),Z4960⟩,⟨⟨(R u65 Z840 65),(R Z6721 u28 28),(R u65 Z840 65),(R u65 Z840 65)⟩,(R u108 (R u100 Z2288 100) 108),Z3641,(R (R (R Z5123 u32 32) u84 84) u96 96)⟩,⟨⟨(R (R Z1124 u94 94) u118 118),(R Z7568 u28 28),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,Z2661,Z3875,(R Z5335 u90 90)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5549,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1720,(R u57 Z2945 57),Z4869⟩,⟨⟨Z467,(R (R Z5652 u32 32) u96 96),Z467,Z467⟩,(R Z2052 u36 36),Z3355,(R (R Z4984 u32 32) u96 96)⟩,⟨⟨Z882,(R Z6843 u28 28),Z882,Z882⟩,Z2463,Z3712,(R Z5167 u84 84)⟩,⟨⟨Z1195,(R Z7692 u28 28),Z1195,Z1195⟩,(R Z2689 u36 36),(R (R (R Z4261 u32 32) u90 90) u96 96),(R Z5367 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5604 u32 32) u96 96),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u108 (R u100 Z1849 100) 108),(R u57 Z3029 57),Z4893⟩,⟨⟨Z551,Z5775,Z551,Z551⟩,(R u121 Z2117 121),Z3437,Z5027⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u87 87),(R Z7130 u28 28),(R (R (R Z968 u67 67) u84 84) u87 87),(R (R (R Z968 u67 67) u84 84) u87 87)⟩,(R u121 Z2544 121),Z3775,(R Z5198 u90 90)⟩,⟨⟨(R u121 Z1280 121),(R Z7754 u28 28),(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R (R Z2744 u54 54) u61 61),Z4748,(R Z5406 u90 90)⟩⟩,⟨⟨⟨Z292,(R (R Z5620 u32 32) u96 96),Z292,Z292⟩,(R (R Z1919 u69 69) u103 103),Z3071,Z4928⟩,⟨⟨(R u77 Z644 77),Z5816,(R u77 Z644 77),(R u77 Z644 77)⟩,Z2204,Z3564,(R (R Z5080 u84 84) u90 90)⟩,⟨⟨Z1046,(R (R (R Z7445 u28 28) u80 80) u98 98),Z1046,Z1046⟩,Z2619,Z3825,(R (R Z5244 u32 32) u96 96)⟩,⟨(R Z1391 u75 75),Z2837,Z4778,(R (R Z5436 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5506,(R u1 Z18 1),(R u1 Z18 1)⟩,Z1571,(R u128 Z2909 128),(R (R Z4837 u32 32) u96 96)⟩,⟨⟨(R u77 (R u65 Z430 65) 77),(R (R Z5640 u32 32) u96 96),(R u77 (R u65 Z430 65) 77),(R u77 (R u65 Z430 65) 77)⟩,(R u7 Z1987 7),(R u128 (R u126 Z3304 126) 128),Z4968⟩,⟨⟨(R u65 Z849 65),(R (R Z6783 u28 28) u80 80),(R u65 Z849 65),(R u65 Z849 65)⟩,(R (R (R Z2318 u13 13) u46 46) u61 61),Z3647,(R Z5138 u84 84)⟩,⟨⟨(R u7 Z1132 7),(R (R Z7589 u28 28) u98 98),(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2665,Z3883,(R (R (R Z5343 u32 32) u90 90) u96 96)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5559,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z1735 u36 36),(R u121 Z2955 121),Z4874⟩,⟨⟨Z484,Z5738,Z484,Z484⟩,(R u100 Z2073 100),Z3375,(R (R Z4988 u32 32) u96 96)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z6936 u28 28) u80 80),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,(R u128 (R u108 Z2497 108) 128),Z3722,(R Z5176 u84 84)⟩,⟨⟨(R (R (R (R Z1229 u72 72) u84 84) u87 87) u96 96),(R (R Z7734 u28 28) u95 95),(R (R (R (R Z1229 u72 72) u84 84) u87 87) u96 96),(R (R (R (R Z1229 u72 72) u84 84) u87 87) u96 96)⟩,(R u100 Z2695 100),(R (R Z4369 u32 32) u96 96),(R Z5382 u90 90)⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R Z5608 u32 32) u96 96),(R Z165 u36 36),(R Z165 u36 36)⟩,(R u108 (R u100 Z1861 100) 108),(R u57 Z3033 57),Z4899⟩,⟨⟨(R u108 Z587 108),Z5780,(R u108 Z587 108),(R u108 Z587 108)⟩,(R u121 Z2126 121),Z3498,Z5037⟩,⟨⟨Z974,(R (R Z7205 u28 28) u75 75),Z974,Z974⟩,(R u121 Z2551 121),Z3782,(R Z5207 u90 90)⟩,⟨⟨(R u30 Z1305 30),(R (R Z7766 u28 28) u111 111),(R u30 Z1305 30),(R u30 Z1305 30)⟩,(R (R Z2766 u118 118) u125 125),(R (R (R Z4755 u32 32) u84 84) u96 96),(R Z5415 u90 90)⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),(R (R Z5624 u32 32) u96 96),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,(R (R Z1923 u69 69) u103 103),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z4932⟩,⟨⟨(R u30 Z664 30),Z5827,(R u30 Z664 30),(R u30 Z664 30)⟩,(R Z2214 u44 44),Z3572,(R (R Z5087 u84 84) u90 90)⟩,⟨⟨Z1067,(R (R (R Z7450 u28 28) u80 80) u111 111),Z1067,Z1067⟩,Z2634,Z3835,Z5292⟩,⟨(R (R Z1443 u90 90) u96 96),Z2848,(R Z4793 u90 90),(R (R Z5440 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5513 u32 32) u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u1 Z1663 1),(R u128 Z2921 128),Z4855⟩,⟨⟨Z447,(R (R Z5644 u32 32) u96 96),Z447,Z447⟩,(R u7 Z1996 7),Z3326,Z4972⟩,⟨⟨(R u65 Z856 65),Z6804,(R u65 Z856 65),(R u65 Z856 65)⟩,(R (R (R Z2342 u110 110) u111 111) u125 125),Z3675,(R Z5152 u84 84)⟩,⟨⟨(R u7 Z1141 7),(R (R Z7594 u28 28) u111 111),(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2670,Z4013,(R (R (R Z5347 u32 32) u90 90) u96 96)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5584,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1779,(R u121 Z2962 121),Z4878⟩,⟨⟨(R Z491 u90 90),Z5745,(R Z491 u90 90),(R Z491 u90 90)⟩,(R u57 Z2089 57),Z3385,Z5016⟩,⟨⟨Z917,(R Z6995 u28 28),Z917,Z917⟩,(R u57 Z2515 57),Z3738,(R Z5181 u84 84)⟩,⟨⟨Z1235,(R (R Z7739 u28 28) u95 95),Z1235,Z1235⟩,(R u100 Z2706 100),(R (R Z4435 u32 32) u96 96),(R Z5389 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5612 u32 32) u96 96),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R u100 (R Z1867 u98 98) 100),(R u121 Z3048 121),(R (R (R Z4908 u32 32) u84 84) u96 96)⟩,⟨⟨(R u79 (R u77 Z628 77) 79),Z5791,(R u79 (R u77 Z628 77) 79),(R u79 (R u77 Z628 77) 79)⟩,Z2145,Z3515,Z5044⟩,⟨⟨Z982,(R (R (R Z7249 u28 28) u75 75) u98 98),Z982,Z982⟩,(R (R Z2582 u54 54) u58 58),Z3789,(R (R Z5236 u32 32) u96 96)⟩,⟨⟨(R Z1363 u28 28),(R Z7840 u111 111),(R Z1363 u28 28),(R Z1363 u28 28)⟩,Z2826,(R Z4761 u84 84),Z5421⟩⟩,⟨⟨⟨(R u7 Z337 7),(R (R Z5628 u32 32) u96 96),(R u7 Z337 7),(R u7 Z337 7)⟩,Z1931,Z3211,(R Z4943 u90 90)⟩,⟨⟨(R (R (R Z704 u80 80) u94 94) u110 110),Z5842,(R (R (R Z704 u80 80) u94 94) u110 110),(R (R (R Z704 u80 80) u94 94) u110 110)⟩,(R u108 (R u100 Z2273 100) 108),Z3608,(R Z5106 u84 84)⟩,⟨⟨Z1076,Z7499,Z1076,Z1076⟩,Z2646,Z3858,(R Z5317 u90 90)⟩,⟨Z1447,Z2862,(R (R Z4813 u32 32) u96 96),Z5468⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5517 u32 32) u96 96),Z35,Z35⟩,(R u65 Z1703 65),(R Z2927 u118 118),Z4862⟩,⟨⟨Z456,(R (R Z5648 u32 32) u96 96),Z456,Z456⟩,Z2038,Z3341,(R (R Z4980 u32 32) u96 96)⟩,⟨⟨Z873,(R Z6829 u28 28),Z873,Z873⟩,Z2406,Z3696,(R Z5158 u84 84)⟩,⟨⟨(R u7 Z1148 7),(R (R Z7649 u28 28) u111 111),(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2677,Z4065,(R (R (R Z5351 u32 32) u90 90) u96 96)⟩⟩,⟨⟨⟨(R Z87 u98 98),(R (R Z5600 u32 32) u96 96),(R Z87 u98 98),(R Z87 u98 98)⟩,(R u100 Z1793 100),(R u57 Z3019 57),Z4888⟩,⟨⟨(R Z515 u15 15),Z5759,(R Z515 u15 15),(R Z515 u15 15)⟩,(R u57 Z2099 57),Z3422,Z5021⟩,⟨⟨Z958,(R (R Z7072 u28 28) u80 80),Z958,Z958⟩,(R u121 Z2535 121),Z3759,(R Z5185 u84 84)⟩,⟨⟨(R u121 Z1274 121),(R (R Z7746 u28 28) u98 98),(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2735,Z4737,(R Z5396 u90 90)⟩⟩,⟨⟨⟨Z269,(R (R Z5616 u32 32) u96 96),Z269,Z269⟩,Z1902,(R u121 Z3058 121),(R Z4919 u84 84)⟩,⟨⟨(R u77 Z635 77),Z5800,(R u77 Z635 77),(R u77 Z635 77)⟩,(R (R (R Z2162 u44 44) u46 46) u58 58),Z3525,(R Z5066 u84 84)⟩,⟨⟨(R Z992 u28 28),(R (R Z7401 u28 28) u80 80),(R Z992 u28 28),(R Z992 u28 28)⟩,(R (R Z2608 u118 118) u122 122),Z3806,(R (R Z5240 u32 32) u96 96)⟩,⟨Z1376,Z2830,(R Z4767 u84 84),(R (R Z5432 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u7 Z341 7),(R (R Z5632 u32 32) u96 96),(R u7 Z341 7),(R u7 Z341 7)⟩,(R (R Z1949 u46 46) u54 54),(R (R Z3234 u61 61) u64 64),(R Z4949 u90 90)⟩,⟨⟨(R Z780 u15 15),Z5860,(R Z780 u15 15),(R Z780 u15 15)⟩,(R u108 (R u100 Z2279 100) 108),Z3620,(R (R (R Z5119 u32 32) u84 84) u96 96)⟩,⟨⟨Z1103,(R Z7524 u28 28),Z1103,Z1103⟩,Z2656,Z3862,(R (R (R Z5327 u32 32) u90 90) u96 96)⟩,⟨(R u62 (R u30 Z1507 30) 62),(R (R Z2876 u87 87) u103 103),(R (R Z4829 u32 32) u96 96),Z5479⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z5494,(R u1 Z12 1),(R u1 Z12 1)⟩,(R u62 (R u30 Z1520 30) 62),(R (R Z2899 u54 54) u64 64),(R (R Z4834 u32 32) u96 96)⟩,⟨⟨(R u77 (R u65 Z418 65) 77),(R (R Z5637 u32 32) u96 96),(R u77 (R u65 Z418 65) 77),(R u77 (R u65 Z418 65) 77)⟩,(R u7 Z1981 7),(R u128 (R u126 Z3293 126) 128),Z4962⟩,⟨⟨(R u65 Z843 65),(R Z6738 u28 28),(R u65 Z843 65),(R u65 Z843 65)⟩,(R u108 Z2291 108),Z3642,(R (R (R Z5124 u32 32) u84 84) u96 96)⟩,⟨⟨(R (R Z1126 u94 94) u118 118),(R Z7578 u28 28),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,Z2662,Z3880,(R Z5337 u90 90)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5552,(R u1 Z40 1),(R u1 Z40 1)⟩,Z1729,(R u57 Z2946 57),Z4870⟩,⟨⟨Z473,Z5711,Z473,Z473⟩,(R Z2053 u36 36),Z3359,(R (R Z4985 u32 32) u96 96)⟩,⟨⟨Z884,(R (R Z6845 u28 28) u111 111),Z884,Z884⟩,(R (R (R Z2475 u44 44) u46 46) u64 64),Z3713,(R Z5170 u84 84)⟩,⟨⟨Z1201,(R Z7695 u28 28),Z1201,Z1201⟩,(R Z2692 u36 36),(R (R (R Z4263 u32 32) u90 90) u96 96),(R Z5371 u90 90)⟩⟩,⟨⟨⟨Z141,(R (R Z5605 u32 32) u96 96),Z141,Z141⟩,(R u108 (R u100 Z1852 100) 108),(R u57 Z3030 57),Z4894⟩,⟨⟨Z557,Z5776,Z557,Z557⟩,(R u121 Z2119 121),Z3469,Z5029⟩,⟨⟨(R (R Z969 u67 67) u87 87),(R Z7132 u28 28),(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,(R u121 Z2547 121),Z3776,(R Z5201 u90 90)⟩,⟨⟨(R Z1282 u90 90),(R (R Z7760 u28 28) u111 111),(R Z1282 u90 90),(R Z1282 u90 90)⟩,(R Z2745 u61 61),(R Z4751 u84 84),(R Z5407 u90 90)⟩⟩,⟨⟨⟨Z293,(R (R Z5621 u32 32) u96 96),Z293,Z293⟩,(R (R Z1920 u69 69) u103 103),(R (R (R Z3092 u44 44) u58 58) u64 64),Z4929⟩,⟨⟨(R u77 (R Z650 u69 69) 77),Z5817,(R u77 (R Z650 u69 69) 77),(R u77 (R Z650 u69 69) 77)⟩,Z2207,Z3568,(R (R Z5081 u84 84) u90 90)⟩,⟨⟨Z1054,(R (R Z7446 u28 28) u80 80),Z1054,Z1054⟩,Z2620,Z3829,(R (R Z5245 u32 32) u96 96)⟩,⟨(R (R Z1392 u75 75) u95 95),Z2838,Z4779,(R (R Z5437 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5510 u32 32) u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R Z1574 u15 15) u32 32),(R u128 Z2912 128),Z4850⟩,⟨⟨(R u77 (R u65 Z431 65) 77),(R (R Z5641 u32 32) u96 96),(R u77 (R u65 Z431 65) 77),(R u77 (R u65 Z431 65) 77)⟩,(R u7 Z1990 7),(R u128 (R Z3315 u96 96) 128),Z4969⟩,⟨⟨(R u65 Z851 65),Z6793,(R u65 Z851 65),(R u65 Z851 65)⟩,(R (R (R Z2319 u13 13) u46 46) u61 61),Z3651,(R Z5143 u84 84)⟩,⟨⟨(R u7 Z1135 7),(R Z7590 u28 28),(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2666,Z3885,(R (R (R Z5344 u32 32) u90 90) u96 96)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5572,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1736 u36 36),(R u121 Z2956 121),Z4875⟩,⟨⟨(R Z487 u90 90),Z5740,(R Z487 u90 90),(R Z487 u90 90)⟩,(R (R Z2080 u72 72) u103 103),Z3380,(R (R Z4989 u32 32) u96 96)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z6961 u28 28),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,Z2507,Z3733,(R Z5177 u84 84)⟩,⟨⟨(R (R (R Z1231 u72 72) u84 84) u87 87),(R (R Z7735 u28 28) u95 95),(R (R (R Z1231 u72 72) u84 84) u87 87),(R (R (R Z1231 u72 72) u84 84) u87 87)⟩,(R u100 Z2698 100),(R (R Z4371 u32 32) u96 96),(R Z5383 u90 90)⟩⟩,⟨⟨⟨(R u100 Z182 100),(R (R Z5609 u32 32) u96 96),(R u100 Z182 100),(R u100 Z182 100)⟩,(R u108 (R u100 Z1862 100) 108),(R u57 Z3034 57),Z4900⟩,⟨⟨(R u108 Z588 108),Z5781,(R u108 Z588 108),(R u108 Z588 108)⟩,(R u121 Z2128 121),Z3500,Z5038⟩,⟨⟨Z976,(R (R Z7217 u28 28) u75 75),Z976,Z976⟩,Z2560,Z3783,(R (R Z5209 u32 32) u96 96)⟩,⟨⟨(R (R Z1312 u28 28) u58 58),(R (R Z7767 u28 28) u111 111),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,(R (R Z2767 u118 118) u125 125),(R Z4758 u84 84),(R Z5416 u90 90)⟩⟩,⟨⟨⟨(R (R u7 Z317 7) u15 15),(R (R Z5625 u32 32) u96 96),(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,Z1924,(R u128 (R u108 Z3114 108) 128),Z4934⟩,⟨⟨(R u30 Z666 30),Z5835,(R u30 Z666 30),(R u30 Z666 30)⟩,(R (R Z2241 u75 75) u111 111),Z3574,(R (R (R Z5089 u32 32) u84 84) u96 96)⟩,⟨⟨(R (R Z1070 u69 69) u87 87),(R (R Z7451 u28 28) u80 80),(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,Z2635,Z3837,Z5302⟩,⟨(R (R Z1444 u84 84) u90 90),Z2851,(R Z4796 u90 90),(R (R Z5441 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5514 u32 32) u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u1 Z1666 1),(R u128 Z2922 128),Z4856⟩,⟨⟨Z452,(R (R Z5645 u32 32) u96 96),Z452,Z452⟩,(R u7 Z1997 7),Z3333,Z4974⟩,⟨⟨Z859,Z6807,Z859,Z859⟩,Z2402,Z3677,(R Z5153 u84 84)⟩,⟨⟨(R u7 Z1143 7),(R Z7595 u28 28),(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2671,Z4015,(R (R (R Z5348 u32 32) u90 90) u96 96)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5585,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1782,(R u121 Z2963 121),Z4879⟩,⟨⟨(R Z492 u90 90),Z5750,(R Z492 u90 90),(R Z492 u90 90)⟩,(R u57 Z2093 57),Z3386,Z5017⟩,⟨⟨Z926,(R Z6996 u28 28),Z926,Z926⟩,(R u57 Z2516 57),Z3739,(R Z5182 u84 84)⟩,⟨⟨(R u57 Z1239 57),(R (R Z7740 u28 28) u95 95),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R Z2714 u84 84),(R (R Z4453 u32 32) u96 96),(R Z5390 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5613 u32 32) u96 96),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,Z1871,(R u121 Z3055 121),(R Z4911 u84 84)⟩,⟨⟨(R u79 (R u77 Z629 77) 79),Z5794,(R u79 (R u77 Z629 77) 79),(R u79 (R u77 Z629 77) 79)⟩,(R (R (R Z2157 u44 44) u46 46) u58 58),Z3519,Z5048⟩,⟨⟨Z983,(R (R Z7252 u28 28) u75 75),Z983,Z983⟩,(R (R Z2585 u54 54) u58 58),Z3800,(R (R Z5237 u32 32) u96 96)⟩,⟨⟨(R Z1364 u28 28),(R Z7852 u111 111),(R Z1364 u28 28),(R Z1364 u28 28)⟩,Z2827,(R Z4762 u84 84),Z5422⟩⟩,⟨⟨⟨(R u7 Z338 7),(R (R Z5629 u32 32) u96 96),(R u7 Z338 7),(R u7 Z338 7)⟩,Z1937,Z3231,(R Z4945 u90 90)⟩,⟨⟨Z771,Z5852,Z771,Z771⟩,(R u108 Z2275 108),Z3610,(R (R (R Z5116 u32 32) u84 84) u96 96)⟩,⟨⟨Z1077,(R Z7512 u28 28),Z1077,Z1077⟩,Z2651,Z3859,(R Z5318 u90 90)⟩,⟨(R u30 Z1449 30),(R Z2872 u103 103),Z4820,Z5475⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5518 u32 32) u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,(R u65 Z1704 65),(R u57 Z2939 57),Z4864⟩,⟨⟨Z458,(R (R Z5649 u32 32) u96 96),Z458,Z458⟩,Z2044,Z3351,(R (R Z4981 u32 32) u96 96)⟩,⟨⟨Z875,Z6837,Z875,Z875⟩,Z2407,Z3707,(R Z5163 u84 84)⟩,⟨⟨(R u7 Z1149 7),(R Z7650 u28 28),(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2679,(R (R Z4071 u32 32) u96 96),(R Z5364 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5601 u32 32) u96 96),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u100 Z1794 100),(R u57 Z3020 57),Z4889⟩,⟨⟨Z546,Z5761,Z546,Z546⟩,(R u57 Z2102 57),Z3424,Z5022⟩,⟨⟨(R (R (R Z964 u67 67) u84 84) u87 87),(R Z7097 u28 28),(R (R (R Z964 u67 67) u84 84) u87 87),(R (R (R Z964 u67 67) u84 84) u87 87)⟩,(R u121 Z2538 121),Z3760,(R Z5186 u84 84)⟩,⟨⟨(R u121 Z1276 121),(R Z7749 u28 28),(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R (R Z2740 u54 54) u61 61),(R (R Z4738 u32 32) u96 96),(R Z5397 u90 90)⟩⟩,⟨⟨⟨Z270,(R (R Z5617 u32 32) u96 96),Z270,Z270⟩,Z1903,(R u121 Z3059 121),(R Z4920 u84 84)⟩,⟨⟨(R u79 (R u77 Z637 77) 79),Z5806,(R u79 (R u77 Z637 77) 79),(R u79 (R u77 Z637 77) 79)⟩,(R u108 Z2166 108),Z3545,(R Z5072 u84 84)⟩,⟨⟨(R Z994 u28 28),(R (R Z7413 u28 28) u80 80),(R Z994 u28 28),(R Z994 u28 28)⟩,(R (R (R Z2611 u98 98) u118 118) u122 122),Z3808,(R (R Z5241 u32 32) u96 96)⟩,⟨(R (R Z1388 u75 75) u95 95),Z2831,(R Z4768 u90 90),(R (R Z5433 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u7 Z342 7),(R (R Z5633 u32 32) u96 96),(R u7 Z342 7),(R u7 Z342 7)⟩,Z1954,(R u128 Z3242 128),(R (R Z4953 u32 32) u96 96)⟩,⟨⟨Z811,Z5866,Z811,Z811⟩,(R u108 (R u100 Z2282 100) 108),Z3632,(R (R (R Z5120 u32 32) u84 84) u96 96)⟩,⟨⟨Z1105,(R Z7526 u28 28),Z1105,Z1105⟩,Z2658,Z3863,(R Z5331 u90 90)⟩,⟨(R u62 (R u30 Z1509 30) 62),Z2878,(R (R Z4830 u32 32) u96 96),Z5480⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17949 ok17949)
