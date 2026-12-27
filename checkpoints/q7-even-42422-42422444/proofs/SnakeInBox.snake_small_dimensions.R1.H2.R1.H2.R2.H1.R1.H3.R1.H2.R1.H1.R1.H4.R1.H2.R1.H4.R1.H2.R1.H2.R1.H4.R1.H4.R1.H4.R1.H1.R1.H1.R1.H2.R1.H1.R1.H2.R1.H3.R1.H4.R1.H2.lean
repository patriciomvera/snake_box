import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1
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
private def s45723 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3244369) (lf 90117) (lf 90117)) (node (lf 35736342749209) (lf 1035913683047514136) (lf 35736342749209) (lf 35736342749209)) (node (lf 127008023060679) (lf 7822320312737077985344) (lf 127008023060679) (lf 127008023060679)) (node (lf 129757741858980) (lf 8781623033578455236620) (lf 129757741858980) (lf 129757741858980))) (node (node (lf 900799099506311300) (lf 3375485) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 57727649128485) (lf 1053968763756265496) (lf 57727649128485) (lf 57727649128485)) (node (lf 7315431437) (lf 8634058128869695373398) (lf 7315431437) (lf 7315431437)) (node (lf 15906726061) (lf 882806692101259286) (lf 15906726061) (lf 15906726061))) (node (node (lf 10805715085) (lf 105562176487464) (lf 10805715085) (lf 10805715085)) (node (lf 16040583343) (lf 9150620974244193681436) (lf 16040583343) (lf 16040583343)) (node (lf 65426780905495) (lf 828750301493461000) (lf 65426780905495) (lf 65426780905495)) (node (lf 1693419988130267224) (lf 999887085186564128) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 10330573015638421454856) (lf 1116998268757737483) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 12953575607) (lf 8412580083304722071596) (lf 12953575607) (lf 12953575607)) (node (lf 999920078253801626) (lf 7010429357724455305228) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3490077) (lf 882809992917844030) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1204359) (lf 3359067) (lf 1204359) (lf 1204359)) (node (lf 2885984291) (lf 900814488306286616) (lf 2885984291) (lf 2885984291)) (node (lf 44535120453641) (lf 8634040102376557953088) (lf 44535120453641) (lf 44535120453641)) (node (lf 135805726941351) (lf 828753600833699860) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 80999653353768227677749252) (lf 126452897726475) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 15771984035) (lf 7895981168451274506268) (lf 15771984035) (lf 15771984035)) (node (lf 14966972619) (lf 9150639029324633423974) (lf 14966972619) (lf 14966972619)) (node (lf 131407411994799) (lf 8781541974282720559126) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 945840594210685075) (lf 136348502523944) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 864788446912544912) (lf 1053942375476805672) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 122609976533143) (lf 7453232278088559411208) (lf 122609976533143) (lf 122609976533143)) (node (lf 210014640521278) (lf 882795693897973796) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 18143888236565) (lf 1026937272333533268) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115691323553) (lf 9150539918246993887276) (lf 106115691323553) (lf 106115691323553)) (node (lf 1826911) (lf 7453160222693544607756) (lf 1826911) (lf 1826911)) (node (lf 3408169) (lf 122058139566174) (lf 3408169) (lf 3408169)))) (node (node (node (lf 4630683653) (lf 3539301) (lf 4630683653) (lf 4630683653)) (node (lf 125905692565667) (lf 900825483422728216) (lf 125905692565667) (lf 125905692565667)) (node (lf 110514274869385) (lf 8634031099575349706824) (lf 110514274869385) (lf 110514274869385)) (node (lf 66527500738601) (lf 7969885233938512265236) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 385031) (lf 119855827861528) (lf 385031) (lf 385031)) (node (lf 95119232770189) (lf 7896071240443822080028) (lf 95119232770189) (lf 95119232770189)) (node (lf 14698602707) (lf 7305541231908302716936) (lf 14698602707) (lf 14698602707)) (node (lf 811059) (lf 101165405372442) (lf 811059) (lf 811059))) (node (node (lf 1237015) (lf 1116987274648551468) (lf 1237015) (lf 1237015)) (node (lf 135802505339063) (lf 1117002666804314152) (lf 135802505339063) (lf 135802505339063)) (node (lf 66526426865737) (lf 101164197216264) (lf 66526426865737) (lf 66526426865737)) (node (lf 3178765) (lf 999900283486847014) (lf 3178765) (lf 3178765))) (node (node (lf 121506572230805) (lf 1053959969877868630) (lf 121506572230805) (lf 121506572230805)) (node (lf 15235342531) (lf 7379562420672666271798) (lf 15235342531) (lf 15235342531)) (node (lf 14967054497) (lf 7969732107153134878732) (lf 14967054497) (lf 14967054497)) (node (lf 3244337) (lf 909835981749305414) (lf 3244337) (lf 3244337)))) (node (node (node (lf 319495) (lf 3285391) (lf 319495) (lf 319495)) (node (lf 88859811120685952419553286) (lf 981901273039798296) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1053962173398212746) (lf 8412679184486756958292) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 131407411765419) (lf 7231862349700968775702) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1433759) (lf 864776899422322716) (lf 1433759) (lf 1433759)) (node (lf 7449485359) (lf 8486457122796149047324) (lf 7449485359) (lf 7449485359)) (node (lf 121510330785989) (lf 5903633718300100444168) (lf 121510330785989) (lf 121510330785989)) (node (lf 974935) (lf 882806692772347936) (lf 974935) (lf 974935))) (node (node (lf 963857191810515078) (lf 900825487919087680) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 136352328261814) (lf 1053967664244621352) (lf 136352328261814) (lf 136352328261814)) (node (lf 1117012018962530504) (lf 8781541966586139164680) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3277079) (lf 1071947978162110502) (lf 3277079) (lf 3277079))) (node (node (lf 4228112407) (lf 1117018061242564708) (lf 4228112407) (lf 4228112407)) (node (lf 1026930679425286276) (lf 8486457137089800208438) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15772475619) (lf 7969786150348663422988) (lf 15772475619) (lf 15772475619)) (lf 3522881)))) (node (node (node (node (lf 155659) (lf 3375445) (lf 155659) (lf 155659)) (node (lf 10625612834976808796176) (lf 100059182333976) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 7896134315035445444742) (lf 8486403099391829803072) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1892455) (lf 6493929535256949604372) (lf 1892455) (lf 1892455))) (node (node (lf 109960827576452) (lf 3473789) (lf 109960827576452) (lf 109960827576452)) (node (lf 10920940888539839889416) (lf 819740897712603164) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 1695823) (lf 9150611998930776129622) (lf 1695823) (lf 1695823)) (node (lf 1957999) (lf 101165136936982) (lf 1957999) (lf 1957999))) (node (node (lf 11879587985) (lf 116557292929064) (lf 11879587985) (lf 11879587985)) (node (lf 26941055115281) (lf 954857684640038952) (lf 26941055115281) (lf 26941055115281)) (node (lf 119311441748167) (lf 720650714149552136) (lf 119311441748167) (lf 119311441748167)) (node (lf 136905708208312) (lf 8191102056431446442020) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 85232590831888008332066826) (lf 963880280480464968) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12819292335) (lf 7822320301741961707564) (lf 12819292335) (lf 12819292335)) (node (lf 6241869909) (lf 666609716033650700) (lf 6241869909) (lf 6241869909)) (node (lf 3244321) (lf 891820490707484740) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1335435) (lf 3490139) (lf 1335435) (lf 1335435)) (node (lf 11208532131) (lf 1026915279751708696) (lf 11208532131) (lf 11208532131)) (node (lf 48933703852101) (lf 8634058116775067467840) (lf 48933703852101) (lf 48933703852101)) (node (lf 1108016365720846502) (lf 747678908983590932) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 6346382602072256233604) (lf 9328459800) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 26941055131661) (lf 8633850931400998748188) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040845519) (lf 792710508083281932) (lf 16040845519) (lf 16040845519)) (node (lf 15973843120) (lf 999881586957221910) (lf 15973843120) (lf 15973843120))) (node (node (lf 46731190542357) (lf 900814492534374444) (lf 46731190542357) (lf 46731190542357)) (node (lf 1507476) (lf 963875879145439272) (lf 1507476) (lf 1507476)) (node (lf 8191327264458147414166) (lf 747672311913824264) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3252619) (lf 972867686445547556) (lf 3252619) (lf 3252619))) (node (node (lf 18143888187405) (lf 1035944471856726100) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115624272032) (lf 8634040091381441675308) (lf 106115624272032) (lf 106115624272032)) (node (lf 6376054815) (lf 6125012663782550487052) (lf 6376054815) (lf 6376054815)) (node (lf 3195179) (lf 999903577860980798) (lf 3195179) (lf 3195179)))) (node (node (node (lf 11074084997) (lf 3457383) (lf 11074084997) (lf 11074084997)) (node (lf 125905692565637) (lf 1026926274868150296) (lf 125905692565637) (lf 125905692565637)) (node (lf 972888033719779464) (lf 8634040106774604464200) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 13282196222757367775272) (lf 999880487445594132) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 81605370723245044590002182) (lf 126450682494987) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 130304007577765) (lf 8633941003393546321948) (lf 130304007577765) (lf 130304007577765)) (node (lf 14698569875) (lf 630578721601978376) (lf 14698569875) (lf 14698569875)) (node (lf 2023635) (lf 6125057710773940551712) (lf 2023635) (lf 2023635))) (node (node (lf 47830836387863) (lf 900819990092513334) (lf 47830836387863) (lf 47830836387863)) (node (lf 105015642742935) (lf 1035944469373550632) (lf 105015642742935) (lf 105015642742935)) (node (lf 12691760790363645214744) (lf 7305766411889671651336) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3211535) (lf 7305793449980110340134) (lf 3211535) (lf 3211535))) (node (node (lf 990879889489084564) (lf 1026940571136852058) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 5704851525) (lf 8412580088802280210486) (lf 5704851525) (lf 5704851525)) (node (lf 14899970208) (lf 7305658327697637818380) (lf 14899970208) (lf 14899970208)) (node (lf 3359031) (lf 999907975236288582) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1368199) (lf 3359091) (lf 1368199) (lf 1368199)) (node (lf 819750800901554310) (lf 1117009263874179096) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 7315529803) (lf 8412697198885266473044) (lf 7315529803) (lf 7315529803)) (node (lf 1071986469458493610) (lf 7969732112650693017622) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1187857) (lf 954848888546885643) (lf 1187857) (lf 1187857)) (node (lf 4228243495) (lf 8412679153700431380508) (lf 4228243495) (lf 4228243495)) (node (lf 119311307415701) (lf 7010438362724686807048) (lf 119311307415701) (lf 119311307415701)) (node (lf 16712130791) (lf 101165808025632) (lf 16712130791) (lf 16712130791))) (node (node (lf 18143619768341) (lf 963875879145439243) (lf 18143619768341) (lf 18143619768341)) (node (lf 12752076954) (lf 7084369473998944649260) (lf 12752076954) (lf 12752076954)) (node (lf 12765570287955625001034) (lf 74773770665992) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3424537) (lf 891806190077001770) (lf 3424537) (lf 3424537))) (node (node (lf 10805829783) (lf 1117021359509012586) (lf 10805829783) (lf 10805829783)) (node (lf 1630279) (lf 8486466144289054965814) (lf 1630279) (lf 1630279)) (node (lf 15772442787) (lf 999900281742016524) (lf 15772442787) (lf 15772442787)) (lf 3227975)))) (node (node (node (node (lf 548883) (lf 3490133) (lf 548883) (lf 548883)) (node (lf 12953329823) (lf 117653515862040) (lf 12953329823) (lf 12953329823)) (node (lf 8486466157489704943750) (lf 8043735284817523802176) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 61029808136231) (lf 7969669061156398088212) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 352267) (lf 3383707) (lf 352267) (lf 352267)) (node (lf 90068884478223274941366282) (lf 981870486713860124) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7449747535) (lf 8486529214475047567450) (lf 7449747535) (lf 7449747535)) (node (lf 7449927727) (lf 7305793441184017317910) (lf 7449927727) (lf 7449927727))) (node (node (lf 1812111379) (lf 119852807553035) (lf 1812111379) (lf 1812111379)) (node (lf 11215908654132681310224) (lf 1053936877918584872) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 122610110881943) (lf 7969732104954111623176) (lf 122610110881943) (lf 122610110881943)) (node (lf 892989) (lf 828759099465662500) (lf 892989) (lf 892989))) (node (node (lf 10537361555) (lf 1026930675532202056) (lf 10537361555) (lf 10537361555)) (node (lf 35738356162593) (lf 8486403088396713525292) (lf 35738356162593) (lf 35738356162593)) (node (lf 6241820701) (lf 8781316788803793485836) (lf 6241820701) (lf 6241820701)) (node (lf 3227941) (lf 107764488405060) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1597603) (lf 3318163) (lf 1597603) (lf 1597603)) (node (lf 15235080355) (lf 864791188308672536) (lf 15235080355) (lf 15235080355)) (node (lf 48933166948361) (lf 9150611986836148224064) (lf 48933166948361) (lf 48933166948361)) (node (lf 9076870067985174806694) (lf 972878684514615316) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 774704907278172292) (lf 100059182202891) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 33538393350157) (lf 7822239228152575868956) (lf 33538393350157) (lf 33538393350157)) (node (lf 5839167571) (lf 5534653800828964536328) (lf 5839167571) (lf 5839167571)) (node (lf 974965) (lf 1071939182069088278) (lf 974965) (lf 974965))) (node (node (lf 10182981046451145187332) (lf 954857684640038923) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 1499191) (lf 1053947873035026472) (lf 1499191) (lf 1499191)) (node (lf 9076798001593970114710) (lf 828759097586614280) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3514795) (lf 7969786164642314584102) (lf 3514795) (lf 3514795))) (node (node (lf 85837127537679366701088780) (lf 1117009263874179083) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 4765294659) (lf 8634058105779951190060) (lf 4765294659) (lf 4765294659)) (node (lf 14967070879) (lf 7305604284502109274124) (lf 14967070879) (lf 14967070879)) (node (lf 3375405) (lf 8191246189211708604484) (lf 3375405) (lf 3375405)))) (node (node (node (lf 13221601413) (lf 3359083) (lf 13221601413) (lf 13221601413)) (node (lf 30239321546787) (lf 954873077803057176) (lf 30239321546787) (lf 30239321546787)) (node (lf 1663051) (lf 9150566955237920948296) (lf 1663051) (lf 1663051)) (node (lf 13355938164705535475754) (lf 7305604289999667413014) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 1433745) (lf 128652189450264) (lf 1433745) (lf 1433745)) (node (lf 1062946280693907620) (lf 8043681221830785957916) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 48933972254741) (lf 6493920521460625080328) (lf 48933972254741) (lf 48933972254741)) (node (lf 958565) (lf 828753601639006240) (lf 958565) (lf 958565))) (node (node (lf 84023517438318590189256710) (lf 981884783385329718) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1107989974287311014) (lf 1026938369496236072) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 136903762043093) (lf 882780299124572168) (lf 136903762043093) (lf 136903762043093)) (node (lf 3326223) (lf 7453376409769309945894) (lf 3326223) (lf 3326223))) (node (node (lf 1302559) (lf 1117012563415990362) (lf 1302559) (lf 1302559)) (node (lf 117111478853827) (lf 7896107283534492270646) (lf 117111478853827) (lf 117111478853827)) (node (lf 6913040483) (lf 747674510937079820) (lf 6913040483) (lf 6913040483)) (node (lf 3277119) (lf 8781650087062056714310) (lf 3277119) (lf 3277119)))) (node (node (node (lf 40134926016521) (lf 3408249) (lf 40134926016521) (lf 40134926016521)) (node (lf 8486322024707295297670) (lf 1053959967663112216) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5033730061) (lf 8486529211176512684116) (lf 5033730061) (lf 5033730061)) (node (lf 7315742821) (lf 7305658333195195957270) (lf 7315742821) (lf 7315742821))) (node (node (lf 5435957261) (lf 1026906486276390940) (lf 5435957261) (lf 5435957261)) (node (lf 11879702695) (lf 8412697168098940895260) (lf 11879702695) (lf 11879702695)) (node (lf 972894631594852500) (lf 675614717875765256) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 16577781943) (lf 882793493264105504) (lf 16577781943) (lf 16577781943))) (node (node (lf 48930482233367) (lf 1026926274868150283) (lf 48930482233367) (lf 48930482233367)) (node (lf 4362575901) (lf 8412535047308448284716) (lf 4362575901) (lf 4362575901)) (node (lf 12765570287405265141786) (lf 5534689831825006821388) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3195163) (lf 972878686393663536) (lf 3195163) (lf 3195163))) (node (node (lf 12819095707) (lf 774704900767711256) (lf 12819095707) (lf 12819095707)) (node (lf 98531217785703672605851654) (lf 8486484158687564480566) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 107598678076773038304280644) (lf 891789697402585100) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3490121)))) (node (node (node (node (lf 1138821) (lf 3424599) (lf 1138821) (lf 1138821)) (node (lf 12953329809) (lf 128649974317080) (lf 12953329809) (lf 12953329809)) (node (lf 57729259987013) (lf 9150539929242110165056) (lf 57729259987013) (lf 57729259987013)) (node (lf 131407143526599) (lf 828750302298767380) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1400971) (lf 3506559) (lf 1400971) (lf 1400971)) (node (lf 11611234467) (lf 1116978477548240924) (lf 11611234467) (lf 11611234467)) (node (lf 6375989319) (lf 9150639022727563657306) (lf 6375989319) (lf 6375989319)) (node (lf 16040943791) (lf 882787997316579350) (lf 16040943791) (lf 16040943791))) (node (node (lf 14161191059) (lf 126452897726504) (lf 14161191059) (lf 14161191059)) (node (lf 106114751766673) (lf 954863182198259752) (lf 106114751766673) (lf 106114751766673)) (node (lf 122609976631495) (lf 6494001586253917896712) (lf 122609976631495) (lf 122609976631495)) (node (lf 1933532) (lf 101166076461092) (lf 1933532) (lf 1933532))) (node (node (lf 14698143899) (lf 1053952271081603083) (lf 14698143899) (lf 14698143899)) (node (lf 1441187619047604256) (lf 8043735273822407524396) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 14832853149) (lf 6493929530858903093260) (lf 14832853149) (lf 14832853149)) (node (lf 3260711) (lf 111063023091786) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1409359877) (lf 3391845) (lf 1409359877) (lf 1409359877)) (node (lf 55528357437477) (lf 981884780365135896) (lf 55528357437477) (lf 55528357437477)) (node (lf 57729796874249) (lf 7896161336625625464904) (lf 57729796874249) (lf 57729796874249)) (node (lf 66527500755017) (lf 7453367392674450538516) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 647185) (lf 109960491499544) (lf 647185) (lf 647185)) (node (lf 90673421238057828838834188) (lf 8633895967397272535068) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14430150867) (lf 6272523563778688778248) (lf 14430150867) (lf 14430150867)) (node (lf 974947) (lf 828755800259641370) (lf 974947) (lf 974947))) (node (node (lf 10537312389) (lf 1026915279751708683) (lf 10537312389) (lf 10537312389)) (node (lf 11437512784544503578646) (lf 981894675969933352) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 48934106603545) (lf 855785093397463048) (lf 48934106603545) (lf 48934106603545)) (node (lf 3227913) (lf 891813892429758502) (lf 3227913) (lf 3227913))) (node (node (lf 85837127663781805736230924) (lf 1035945571099918422) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 14161584323) (lf 9150611975841031946284) (lf 14161584323) (lf 14161584323)) (node (lf 122610245099679) (lf 7969714092754625363980) (lf 122610245099679) (lf 122610245099679)) (node (lf 3506477) (lf 972885277557784644) (lf 3506477) (lf 3506477)))) (node (node (node (lf 7231862348606289805445) (lf 3506539) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 56628540203047) (lf 1035937872303685656) (lf 56628540203047) (lf 56628540203047)) (node (lf 99740291233317385788735498) (lf 8634112164368642523208) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 131407546245291) (lf 7305631311597431685142) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 1695883) (lf 85770966990876) (lf 1695883) (lf 1695883)) (node (lf 1433647) (lf 9150485866255372320796) (lf 1433647) (lf 1433647)) (node (lf 102762974726246480931749908) (lf 666607517010395144) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 8121147495) (lf 747685506053357600) (lf 8121147495) (lf 8121147495))) (node (node (lf 100615985488019) (lf 1116992772206690358) (lf 100615985488019) (lf 100615985488019)) (node (lf 12953526455) (lf 1035947767908483112) (lf 12953526455) (lf 12953526455)) (node (lf 14564368585) (lf 891787498379329544) (lf 14564368585) (lf 14564368585)) (node (lf 3326229) (lf 8191264187117543702566) (lf 3326229) (lf 3326229))) (node (node (lf 6375612447) (lf 1053967664244621323) (lf 6375612447) (lf 6375612447)) (node (lf 117111478853765) (lf 9150485880549023481910) (lf 117111478853765) (lf 117111478853765)) (node (lf 15504023779) (lf 7969759128750899150860) (lf 15504023779) (lf 15504023779)) (node (lf 3408193) (lf 122052770775120) (lf 3408193) (lf 3408193)))) (node (node (node (lf 79791760605864921497911300) (lf 3506553) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 26940786663433) (lf 1117012562409111576) (lf 26940786663433) (lf 26940786663433)) (node (lf 5436383245) (lf 9150621005030519259220) (lf 5436383245) (lf 5436383245)) (node (lf 7315693613) (lf 828759098526138390) (lf 7315693613) (lf 7315693613))) (node (node (lf 3288604689) (lf 1116978477548142603) (lf 3288604689) (lf 3288604689)) (node (lf 12819226795) (lf 8486529180390187106332) (lf 12819226795) (lf 12819226795)) (node (lf 52232775721031) (lf 7453178234893030866952) (lf 52232775721031) (lf 52232775721031)) (node (lf 66528440295513) (lf 909815092638990368) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 48929945329673) (lf 1035933476740448320) (lf 48929945329673) (lf 48929945329673)) (node (lf 4362592311) (lf 7379562415175108132908) (lf 4362592311) (lf 4362592311)) (node (lf 122610245066907) (lf 6124985642184786214924) (lf 122610245066907) (lf 122610245066907)) (node (lf 3326235) (lf 7969876242132420296752) (lf 3326235) (lf 3326235))) (node (node (lf 14966841503) (lf 954848888546885656) (lf 14966841503) (lf 14966841503)) (node (lf 118210990497987) (lf 9150611981338590085174) (lf 118210990497987) (lf 118210990497987)) (node (lf 107598678076773038304034852) (lf 7969903243938975268876) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3457357))))) (node (node (node (node (node (lf 155653) (lf 3260753) (lf 155653) (lf 155653)) (node (lf 35736342732825) (lf 1053928081825431576) (lf 35736342732825) (lf 35736342732825)) (node (lf 127007486173379) (lf 7896107289032050409536) (lf 127007486173379) (lf 127007486173379)) (node (lf 125909249589412) (lf 999876090070286348) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 900799099506311300) (lf 3391869) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 57727112224777) (lf 1117019159478976536) (lf 57727112224777) (lf 57727112224777)) (node (lf 12249124504285802479684) (lf 9150566962934502342742) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 1941733) (lf 891813891356016662) (lf 1941733) (lf 1941733))) (node (node (lf 11879456909) (lf 105557411561483) (lf 11879456909) (lf 11879456909)) (node (lf 1450033) (lf 9150638988642703196188) (lf 1450033) (lf 1450033)) (node (lf 103367511432038939215151174) (lf 7010483398720960593928) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 136905775325369) (lf 6494001601647080685604) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 10330573015638421438472) (lf 954873081225707592) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 12953575599) (lf 8486367059599694495788) (lf 12953575599) (lf 12953575599)) (node (lf 990912328639266970) (lf 7231790286609372577804) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3522845) (lf 891817192172601406) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1335431) (lf 3391835) (lf 1335431) (lf 1335431)) (node (lf 2886000675) (lf 954857684640038936) (lf 2886000675) (lf 2886000675)) (node (lf 57730333745223) (lf 9150548936441364922432) (lf 57730333745223) (lf 57730333745223)) (node (lf 131407143297191) (lf 7305658332095684329492) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 86321394720901) (lf 136348502523915) (lf 86321394720901) (lf 86321394720901)) (node (lf 8633859947400709554314) (lf 8043555121041219354652) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 16040714443) (lf 720650715021967368) (lf 16040714443) (lf 16040714443)) (node (lf 1076488969238724782) (lf 909809593470238742) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1220629) (lf 136347495235595) (lf 1220629) (lf 1220629)) (node (lf 1378131176212152338) (lf 1116992771199516712) (lf 1378131176212152338) (lf 1378131176212152338)) (node (lf 135804653068439) (lf 747672310303211528) (lf 135804653068439) (lf 135804653068439)) (node (lf 3187075) (lf 891802891542118436) (lf 3187075) (lf 3187075))) (node (node (lf 18143888236557) (lf 1026937269984591883) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115288670369) (lf 8043744281021662281772) (lf 106115288670369) (lf 106115288670369)) (node (lf 6376087639) (lf 675616915288408076) (lf 6376087639) (lf 6376087639)) (node (lf 3457321) (lf 130854232637544) (lf 3457321) (lf 3457321)))) (node (node (node (lf 4630814725) (lf 3359079) (lf 4630814725) (lf 4630814725)) (node (lf 15369281699) (lf 954868679756480536) (lf 15369281699) (lf 15369281699)) (node (lf 119310502125705) (lf 9150539933640156676168) (lf 119310502125705) (lf 119310502125705)) (node (lf 57731139051561) (lf 891794097059708948) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 385055) (lf 125353386082328) (lf 385055) (lf 385055)) (node (lf 130303739125925) (lf 8043645193033766928412) (lf 130303739125925) (lf 130303739125925)) (node (lf 14430134467) (lf 7453115184498247565320) (lf 14430134467) (lf 14430134467)) (node (lf 679987) (lf 7453367395972985421850) (lf 679987) (lf 679987))) (node (node (lf 30238247673875) (lf 1116987273641295883) (lf 30238247673875) (lf 30238247673875)) (node (lf 101717107859607) (lf 963886874261880872) (lf 101717107859607) (lf 101717107859607)) (node (lf 48933972287513) (lf 972878683709308936) (lf 48933972287513) (lf 48933972287513)) (node (lf 3195149) (lf 101166210678822) (lf 3195149) (lf 3195149))) (node (node (lf 88521223348365) (lf 1117010364392734806) (lf 88521223348365) (lf 88521223348365)) (node (lf 14161633475) (lf 7822284278442500816950) (lf 14161633475) (lf 14161633475)) (node (lf 14832836769) (lf 738667311682322444) (lf 14832836769) (lf 14832836769)) (node (lf 3309873) (lf 8191264204709729747014) (lf 3309873) (lf 3309873)))) (node (node (node (lf 581639) (lf 3309935) (lf 581639) (lf 581639)) (node (lf 88859811120685952352403462) (lf 1026937269984591896) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1053962173196812426) (lf 8486466160781729382484) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 129207851638955) (lf 7305649325995941199894) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1695903) (lf 864776894657298443) (lf 1695903) (lf 1695903)) (node (lf 3154468903) (lf 8634031075386093895708) (lf 3154468903) (lf 3154468903)) (node (lf 117112149942421) (lf 6124994647185017716744) (lf 117112149942421) (lf 117112149942421)) (node (lf 974903) (lf 891813892027105312) (lf 974903) (lf 974903))) (node (node (lf 963870385950048390) (lf 954868683179196480) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12819194011) (lf 1117018059967332392) (lf 12819194011) (lf 12819194011)) (node (lf 1794139) (lf 909801896888844296) (lf 1794139) (lf 1794139)) (node (lf 3293463) (lf 7305703380186586021930) (lf 3293463) (lf 3293463))) (node (node (lf 6375596055) (lf 1053968763756265483) (lf 6375596055) (lf 6375596055)) (node (lf 8412670170696942895236) (lf 8634031089679745056822) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15504007363) (lf 882806691430170636) (lf 15504007363) (lf 15504007363)) (lf 3547567)))) (node (node (node (node (lf 286731) (lf 3391829) (lf 286731) (lf 286731)) (node (lf 10625612834976808763408) (lf 105557411561496) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 8486430125394151096454) (lf 8633977051981774651456) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 61029942616135) (lf 828744804740546580) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1138699) (lf 3506557) (lf 1138699) (lf 1138699)) (node (lf 10920940892388331913224) (lf 900805692213231644) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 5436465227) (lf 8634112172065223917654) (lf 5436465227) (lf 5436465227)) (node (lf 7449960551) (lf 7305766419586253045782) (lf 7449960551) (lf 7449960551))) (node (node (lf 792721505079361672) (lf 116553870016523) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 91880723694654925561987088) (lf 981879282806915112) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 119311441748119) (lf 6125057697579801018376) (lf 119311441748119) (lf 119311441748119)) (node (lf 16711876792) (lf 747687705076613156) (lf 16711876792) (lf 16711876792))) (node (node (lf 10404368998033136959498) (lf 963880280748900424) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 12819292319) (lf 7896107278036934131756) (lf 12819292319) (lf 12819292319)) (node (lf 761947) (lf 7969660049559096819724) (lf 761947) (lf 761947)) (node (lf 3277089) (lf 909834889216999492) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1597579) (lf 3539291) (lf 1597579) (lf 1597579)) (node (lf 11476967587) (lf 1035922479140667416) (lf 11476967587) (lf 11476967587)) (node (lf 57729796874309) (lf 9150566950839874437184) (lf 57729796874309) (lf 57729796874309)) (node (lf 1071983720075411622) (lf 765693307493105684) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 702640716170477700) (lf 94567060045848) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 24741897609229) (lf 9150359765465805717532) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436465225) (lf 101164465954828) (lf 5436465225) (lf 5436465225)) (node (lf 15973843120) (lf 82470352060438) (lf 15973843120) (lf 15973843120))) (node (node (lf 46730922074117) (lf 900814488306286603) (lf 46730922074117) (lf 46730922074117)) (node (lf 12349374612) (lf 981890277923356712) (lf 12349374612) (lf 12349374612)) (node (lf 9076798002144061571222) (lf 8781397851398063046664) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3318163) (lf 1071946878650482724) (lf 3318163) (lf 3318163))) (node (node (lf 33537319477261) (lf 1053958868151468043) (lf 33537319477261) (lf 33537319477261)) (node (lf 106115624206496) (lf 9150548925446248644652) (lf 106115624206496) (lf 106115624206496)) (node (lf 12913148743045081579550) (lf 6272586616372495335436) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3244331) (lf 7453376426261984362564) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13221568645) (lf 3228009) (lf 13221568645) (lf 13221568645)) (node (lf 15369281669) (lf 1035933474257109016) (lf 15369281669) (lf 15369281669)) (node (lf 110514207752328) (lf 9150548940839411433544) (lf 110514207752328) (lf 110514207752328)) (node (lf 1925227) (lf 81370840432660) (lf 1925227) (lf 1925227))) (node (node (lf 1187979) (lf 128649974185991) (lf 1187979) (lf 1187979)) (node (lf 130304007577741) (lf 9150449837458353291292) (lf 130304007577741) (lf 130304007577741)) (node (lf 8043744303020015894674) (lf 5534689829625983565832) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1859795) (lf 7969732118148251156512) (lf 1859795) (lf 1859795))) (node (node (lf 47832447000599) (lf 954863185621057590) (lf 47832447000599) (lf 47832447000599)) (node (lf 135802505322647) (lf 1053958868151468072) (lf 135802505322647) (lf 135802505322647)) (node (lf 12691900403601361141784) (lf 7969849198544423469064) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 3244303) (lf 882796791798988838) (lf 3244303) (lf 3244303))) (node (node (lf 990879889489084556) (lf 1035947767908483083) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 6778593349) (lf 8486367065097252634678) (lf 6778593349) (lf 6778593349)) (node (lf 14899937440) (lf 7453232280287582666764) (lf 14899937440) (lf 14899937440)) (node (lf 3408183) (lf 108858631127110) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1630343) (lf 3391859) (lf 1630343) (lf 1630343)) (node (lf 1035923583015338118) (lf 981902372551442456) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5436432397) (lf 8486484175180238897236) (lf 5436432397) (lf 5436432397)) (node (lf 1062978719843958954) (lf 738672809240461334) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 1140957193) (lf 963856087935844363) (lf 1140957193) (lf 1140957193)) (node (lf 7449468967) (lf 8486466129995403804700) (lf 7449468967) (lf 7449468967)) (node (lf 121510330671253) (lf 7231799291609604079624) (lf 121510330671253) (lf 121510330671253)) (node (lf 16712130775) (lf 855771897110446112) (lf 16712130775) (lf 16712130775))) (node (node (lf 13745439023113) (lf 963875882702389312) (lf 13745439023113) (lf 13745439023113)) (node (lf 1392794) (lf 7379517379178834346028) (lf 1392794) (lf 1392794)) (node (lf 12765570287955625000986) (lf 972852293282758664) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3490073) (lf 909820590197129258) (lf 3490073) (lf 3490073))) (node (node (lf 12819112095) (lf 1117021358502264843) (lf 12819112095) (lf 12819112095)) (node (lf 56630687899719) (lf 8634040096878999814198) (lf 56630687899719) (lf 56630687899719)) (node (lf 8634112179769926238370) (lf 101164465848332) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3260743)))) (node (node (node (node (lf 548899) (lf 3539285) (lf 548899) (lf 548899)) (node (lf 106113677893777) (lf 119852807553048) (lf 106113677893777) (lf 106113677893777)) (node (lf 1646665) (lf 8412670166292385923136) (lf 1646665) (lf 1646665)) (node (lf 108203214782563847118798918) (lf 675621314945531924) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 614411) (lf 3408255) (lf 614411) (lf 614411)) (node (lf 10994736874783114616842) (lf 1026906483658653724) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 5302214727) (lf 8634103167064992415834) (lf 5302214727) (lf 5302214727)) (node (lf 13503516619794991923246) (lf 7453367393773962166294) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1812127763) (lf 125351036780551) (lf 1812127763) (lf 1812127763)) (node (lf 106114751783085) (lf 1116987273641295912) (lf 106114751783085) (lf 106114751783085)) (node (lf 135804250415303) (lf 8191093033839028895752) (lf 135804250415303) (lf 135804250415303)) (node (lf 761917) (lf 7969786163542802956324) (lf 761917) (lf 761917))) (node (node (lf 120407060603027) (lf 1035937874518523976) (lf 120407060603027) (lf 120407060603027)) (node (lf 1441187619047702576) (lf 8633977040986658373676) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 761885) (lf 5682272791614206427148) (lf 761885) (lf 761885)) (node (lf 3162407) (lf 108863999836230) (lf 3162407) (lf 3162407)))) (node (node (node (lf 7158066364012550996100) (lf 3342687) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15235113123) (lf 900819985864507416) (lf 15235113123) (lf 15235113123)) (node (lf 57729259970569) (lf 8634112159970596012096) (lf 57729259970569) (lf 57729259970569)) (node (lf 66527500755045) (lf 101165002719252) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 139275) (lf 105562176487448) (lf 139275) (lf 139275)) (node (lf 90671650296583557193433100) (lf 7896026204447548293148) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 6107603027) (lf 5682227753418909384712) (lf 6107603027) (lf 6107603027)) (node (lf 958563) (lf 828753601236353050) (lf 958563) (lf 958563))) (node (node (lf 10537312403) (lf 963864887317676076) (lf 10537312403) (lf 10537312403)) (node (lf 34638307581975) (lf 1116998268757737512) (lf 34638307581975) (lf 34638307581975)) (node (lf 1777753) (lf 7305703361494888349704) (lf 1777753) (lf 1777753)) (node (lf 3383707) (lf 792724800862027814) (lf 3383707) (lf 3383707))) (node (node (lf 85837127663781805736280084) (lf 1117009265149542484) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 5033746499) (lf 9150566939844758159404) (lf 5033746499) (lf 5033746499)) (node (lf 14967038159) (lf 7453178237092054122508) (lf 14967038159) (lf 14967038159)) (node (lf 3391789) (lf 891820485338775620) (lf 3391789) (lf 3391789)))) (node (node (node (lf 11074183301) (lf 3391851) (lf 11074183301) (lf 11074183301)) (node (lf 56628003282983) (lf 963880277192015896) (lf 56628003282983) (lf 56628003282983)) (node (lf 7181262915) (lf 8486529204579442917448) (lf 7181262915) (lf 7181262915)) (node (lf 13355938164705535279146) (lf 6125039690877872898070) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 1695889) (lf 136348502523928) (lf 1695889) (lf 1695889)) (node (lf 1062946280693907596) (lf 8412616103305648078876) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 102762974726248130400632900) (lf 828743704423596040) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 958549) (lf 7305658338692754096160) (lf 958549) (lf 958549))) (node (node (lf 84023517546404981246148614) (lf 1026920777309929483) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1107989974287310998) (lf 1035945568885194792) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 14564384969) (lf 7969876220142187741192) (lf 14564384969) (lf 14564384969)) (node (lf 3178773) (lf 891803991053746214) (lf 3178773) (lf 3178773))) (node (node (lf 2214846491) (lf 1117012562409111563) (lf 2214846491) (lf 2214846491)) (node (lf 125907571876035) (lf 8412616117599299239990) (lf 125907571876035) (lf 125907571876035)) (node (lf 7181475939) (lf 6494019602851450667020) (lf 7181475939) (lf 7181475939)) (node (lf 3309887) (lf 999910174259544138) (lf 3309887) (lf 3309887)))) (node (node (node (lf 40134926082057) (lf 3424633) (lf 40134926082057) (lf 40134926082057)) (node (lf 26940786663461) (lf 1117010363385823256) (lf 26940786663461) (lf 26940786663461)) (node (lf 6241738765) (lf 8634103163766457532500) (lf 6241738765) (lf 6241738765)) (node (lf 893035) (lf 747680006884605974) (lf 893035) (lf 893035))) (node (node (lf 2214731785) (lf 1035913683047514123) (lf 2214731785) (lf 2214731785)) (node (lf 12819243183) (lf 8486484144393913319452) (lf 12819243183) (lf 12819243183)) (node (lf 990909030104334484) (lf 6272586614173472079880) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16577650871) (lf 882793494874718240) (lf 16577650871) (lf 16577650871))) (node (node (lf 48929945346057) (lf 1026926277485690944) (lf 48929945346057) (lf 48929945346057)) (node (lf 4094009373) (lf 8486322023603420708908) (lf 4094009373) (lf 4094009373)) (node (lf 122610379350219) (lf 5682263784414951669772) (lf 122610379350219) (lf 122610379350219)) (node (lf 3244315) (lf 101166881767472) (lf 3244315) (lf 3244315))) (node (node (lf 14966579355) (lf 819740897712504856) (lf 14966579355) (lf 14966579355)) (node (lf 98531217821732469624815622) (lf 8634058111277509328950) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 107598678076773038304280612) (lf 7969885229540465754124) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3342667)))) (node (node (node (node (lf 1204357) (lf 3490135) (lf 1204357) (lf 1204357)) (node (lf 864779649745649808) (lf 136347495235608) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 40136939708425) (lf 8043744292016778559552) (lf 40136939708425) (lf 40136939708425)) (node (lf 131407143526567) (lf 7969714097152671875092) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1663115) (lf 3539327) (lf 1663115) (lf 1663115)) (node (lf 129204227498147) (lf 6715389547731715719196) (lf 129204227498147) (lf 129204227498147)) (node (lf 7449731143) (lf 8634112179761805312100) (lf 7449731143) (lf 7449731143)) (node (lf 16040911055) (lf 891795194960723990) (lf 16040911055) (lf 16040911055))) (node (node (lf 10403111059) (lf 126450682626059) (lf 10403111059) (lf 10403111059)) (node (lf 12953460909) (lf 981884780365135912) (lf 12953460909) (lf 12953460909)) (node (lf 122609976631447) (lf 828753600028393480) (lf 122609976631447) (lf 122609976631447)) (node (lf 7449862207) (lf 7305793448880598712356) (lf 7449862207) (lf 7449862207))) (node (node (lf 14698111123) (lf 1117002667811340360) (lf 14698111123) (lf 14698111123)) (node (lf 1441187618913386528) (lf 8412670155297269645356) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 1810645) (lf 828744804203675660) (lf 1810645) (lf 1810645)) (node (lf 3309863) (lf 111063023288394) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2483101701) (lf 3424613) (lf 2483101701) (lf 2483101701)) (node (lf 10773096719422698307588) (lf 1026920777309929496) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 57730333745161) (lf 8043735289215570313288) (lf 57730333745161) (lf 57730333745161)) (node (lf 66527500754985) (lf 882786896194338836) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 253963) (lf 116557292929048) (lf 253963) (lf 253963)) (node (lf 90673421238059478307602444) (lf 9150404801462079504412) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14698586323) (lf 6493884492663606050824) (lf 14698586323) (lf 14698586323)) (node (lf 974931) (lf 7231889373497756303386) (lf 974931) (lf 974931))) (node (node (lf 14295474325) (lf 1026915282369413164) (lf 14295474325) (lf 14295474325)) (node (lf 11437512784544503480342) (lf 1026930672914726952) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 66526426882121) (lf 882806691161735176) (lf 66526426882121) (lf 66526426882121)) (node (lf 3260681) (lf 909828290939273254) (lf 3260681) (lf 3260681))) (node (node (lf 88521223397525) (lf 1035945568885194763) (lf 88521223397525) (lf 88521223397525)) (node (lf 15235326147) (lf 8634112148975479734316) (lf 15235326147) (lf 15235326147)) (node (lf 1004422578034032798) (lf 720652913172807692) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3522861) (lf 999906875724660804) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1105927) (lf 3539307) (lf 1105927) (lf 1105927)) (node (lf 88858040197222780681601030) (lf 1053952271081603096) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 129207314768067) (lf 9150620998433449492552) (lf 129207314768067) (lf 129207314768067)) (node (lf 130307900137643) (lf 7969714098252183502870) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 1302663) (lf 85764591550475) (lf 1302663) (lf 1302663)) (node (lf 3288719403) (lf 7896161312436369653788) (lf 3288719403) (lf 3288719403)) (node (lf 102762974726248130400518164) (lf 7969660047360073564168) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 8121147479) (lf 828759099197227040) (lf 8121147479) (lf 8121147479))) (node (node (lf 118209782145171) (lf 1116992772475125814) (lf 118209782145171) (lf 118209782145171)) (node (lf 16711622839) (lf 1053962166686400552) (lf 16711622839) (lf 16711622839)) (node (lf 16711885013) (lf 7969885227341442498568) (lf 16711885013) (lf 16711885013)) (node (lf 3162391) (lf 999890383050244134) (lf 3162391) (lf 3162391))) (node (node (lf 2080595991) (lf 1053967666459263076) (lf 2080595991) (lf 2080595991)) (node (lf 125907571875973) (lf 7896161326730020814902) (lf 125907571875973) (lf 125907571875973)) (node (lf 15772459235) (lf 7231916387398939181068) (lf 15772459235) (lf 15772459235)) (node (lf 3440961) (lf 1071978764487688286) (lf 3440961) (lf 3440961)))) (node (node (node (lf 79791760605869320014209030) (lf 3539321) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 57727649128487) (lf 1035953265466703896) (lf 57727649128487) (lf 57727649128487)) (node (lf 6241787917) (lf 9150639019429028773972) (lf 6241787917) (lf 6241787917)) (node (lf 892973) (lf 7305703369191469744150) (lf 892973) (lf 892973))) (node (node (lf 5436088337) (lf 94560953106443) (lf 5436088337) (lf 5436088337)) (node (lf 16040452267) (lf 8634103132980131954716) (lf 16040452267) (lf 16040452267)) (node (lf 52232775720983) (lf 6051252706886319079432) (lf 52232775720983) (lf 52232775720983)) (node (lf 13872496543863466164312) (lf 999887084515360800) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 48930482233353) (lf 1053947874981527616) (lf 48930482233353) (lf 48930482233353)) (node (lf 4228309039) (lf 7822284272944942678060) (lf 4228309039) (lf 4228309039)) (node (lf 122610245001371) (lf 6272559594774731063308) (lf 122610245001371) (lf 122610245001371)) (node (lf 3375389) (lf 891809488611885104) (lf 3375389) (lf 3375389))) (node (node (lf 8191210140627843104918) (lf 963856087935844376) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 127007083520195) (lf 8634112154473037873206) (lf 127007083520195) (lf 127007083520195)) (node (lf 125909316706469) (lf 909804097522712588) (lf 125909316706469) (lf 125909316706469)) (lf 3490125))))) (node (node (node (node (node (lf 286725) (lf 3293521) (lf 286725) (lf 286725)) (node (lf 35736342700049) (lf 1116978477548142616) (lf 35736342700049) (lf 35736342700049)) (node (lf 127008023044291) (lf 8043681241621995257920) (lf 127008023044291) (lf 127008023044291)) (node (lf 1062975421309026468) (lf 5903633724897170210836) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 109960357789828) (lf 3416479) (lf 109960357789828) (lf 109960357789828)) (node (lf 57727649128457) (lf 1117021358502264856) (lf 57727649128457) (lf 57727649128457)) (node (lf 12249124504285399777292) (lf 8486529212276024311894) (lf 12249124504285399777292) (lf 12249124504285399777292)) (node (lf 1941677) (lf 972878684648833046) (lf 1941677) (lf 1941677))) (node (node (lf 10805715081) (lf 109960223064104) (lf 10805715081) (lf 10805715081)) (node (lf 26941189365801) (lf 819749693805658152) (lf 26941189365801) (lf 26941189365801)) (node (lf 103367511432038939215151126) (lf 7305631303900850290696) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16712122584) (lf 828753601907441700) (lf 16712122584) (lf 16712122584))) (node (node (lf 1269787) (lf 954873077803057163) (lf 1269787) (lf 1269787)) (node (lf 12953575583) (lf 8633941012189639344172) (lf 12953575583) (lf 12953575583)) (node (lf 999919527894007962) (lf 7305577262904345001996) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3178785) (lf 972881985465417790) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1597575) (lf 3440987) (lf 1597575) (lf 1597575)) (node (lf 3422871587) (lf 963864884028997656) (lf 3422871587) (lf 3422871587)) (node (lf 48933166964745) (lf 8412697187890150195264) (lf 48933166964745) (lf 48933166964745)) (node (lf 135805189808295) (lf 7969741118750436147220) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 95117487743109) (lf 9060024344) (lf 95117487743109) (lf 95117487743109)) (node (lf 1417261) (lf 8412490002516081475612) (lf 1417261) (lf 1417261)) (node (lf 14966972615) (lf 666609718516678668) (lf 14966972615) (lf 14966972615)) (node (lf 16040960177) (lf 909809595080851478) (lf 16040960177) (lf 16040960177))) (node (node (lf 15944596496403) (lf 819749693805658123) (lf 15944596496403) (lf 15944596496403)) (node (lf 12416491669) (lf 900825483422728232) (lf 12416491669) (lf 12416491669)) (node (lf 135804116066455) (lf 7969741112153366380552) (lf 135804116066455) (lf 135804116066455)) (node (lf 3195139) (lf 909817291662245924) (lf 3195139) (lf 3195139))) (node (node (lf 15944730714125) (lf 1035944471588290644) (lf 15944730714125) (lf 15944730714125)) (node (lf 869299194036617376) (lf 8412679162496524402732) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 6376087631) (lf 7969669056758351577100) (lf 6376087631) (lf 6376087631)) (node (lf 3522857) (lf 891817185193279550) (lf 3522857) (lf 3522857)))) (node (node (node (lf 9463472261) (lf 3408231) (lf 9463472261) (lf 9463472261)) (node (lf 11611185285) (lf 963875879145439256) (lf 11611185285) (lf 11611185285)) (node (lf 119310502109321) (lf 8412679177889687191624) (lf 119310502109321) (lf 119310502109321)) (node (lf 66527500509225) (lf 909808493958610964) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 647199) (lf 125351036649483) (lf 647199) (lf 647199)) (node (lf 130303739125901) (lf 8412580074508629049372) (lf 130303739125901) (lf 130303739125901)) (node (lf 14430134419) (lf 630578719991365640) (lf 14430134419) (lf 14430134419)) (node (lf 13651122103079349665842) (lf 891797393983979546) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 47830433718291) (lf 1116987274916986924) (lf 47830433718291) (lf 47830433718291)) (node (lf 135802102669479) (lf 981901273039798312) (lf 135802102669479) (lf 135802102669479)) (node (lf 66526426865689) (lf 999900281473581064) (lf 66526426865689) (lf 66526426865689)) (node (lf 3244301) (lf 1071957877524906022) (lf 3244301) (lf 3244301))) (node (node (lf 121506840682645) (lf 1117010363385823243) (lf 121506840682645) (lf 121506840682645)) (node (lf 15235375299) (lf 7896071254737473241142) (lf 15235375299) (lf 15235375299)) (node (lf 14899970264) (lf 828753600296828940) (lf 14899970264) (lf 14899970264)) (node (lf 3326257) (lf 909835983359918150) (lf 3326257) (lf 3326257)))) (node (node (node (lf 1122439) (lf 3342703) (lf 1122439) (lf 1122439)) (node (lf 127005875298467) (lf 1035944469373550616) (lf 127005875298467) (lf 127005875298467)) (node (lf 8634058124478159274122) (lf 8634040113371674230868) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1071986469458690250) (lf 7453223278585886048278) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 1695919) (lf 900805696441352220) (lf 1695919) (lf 1695919)) (node (lf 4228243499) (lf 9150539909450900865052) (lf 4228243499) (lf 4228243499)) (node (lf 121510599237829) (lf 6493929528659879837704) (lf 121510599237829) (lf 121510599237829)) (node (lf 7986798647) (lf 972878685319921696) (lf 7986798647) (lf 7986798647))) (node (node (lf 963870386419851398) (lf 954868679756480523) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1556650) (lf 1117019159478976552) (lf 1556650) (lf 1556650)) (node (lf 52233044189259) (lf 909801898499457032) (lf 52233044189259) (lf 52233044189259)) (node (lf 3326231) (lf 7969786166841337839658) (lf 3326231) (lf 3326231))) (node (node (lf 6375858207) (lf 1117019159478976523) (lf 6375858207) (lf 6375858207)) (node (lf 1026937276495052932) (lf 9150539923744552026166) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15504007331) (lf 909828289194442764) (lf 15504007331) (lf 15504007331)) (lf 3162439)))) (node (node (node (node (lf 548875) (lf 3424597) (lf 548875) (lf 548875)) (node (lf 106113677910173) (lf 109955994943512) (lf 106113677910173) (lf 106113677910173)) (node (lf 8486466154191170060422) (lf 9150485886046581620800) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 61029942616103) (lf 7305586274501646270484) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 106507) (lf 3539325) (lf 106507) (lf 106507)) (node (lf 1400875) (lf 954848888546983964) (lf 1400875) (lf 1400875)) (node (lf 5436465223) (lf 9150621006130030886998) (lf 5436465223) (lf 5436465223)) (node (lf 7449960527) (lf 7969849206241004863510) (lf 7449960527) (lf 7449960527))) (node (node (lf 1204243) (lf 117656804573224) (lf 1204243) (lf 1204243)) (node (lf 11215841098488869093392) (lf 1026915279751708712) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 122610110881991) (lf 6493992579054663139336) (lf 122610110881991) (lf 122610110881991)) (node (lf 958573) (lf 8781397866791225835556) (lf 958573) (lf 958573))) (node (node (lf 10671595675) (lf 981894678989979720) (lf 10671595675) (lf 10671595675)) (node (lf 864796144030826654) (lf 8043681230626878980140) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 6241869853) (lf 8191020978444014092300) (lf 6241869853) (lf 6241869853)) (node (lf 3326241) (lf 107764488208452) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1335443) (lf 3244383) (lf 1335443) (lf 1335443)) (node (lf 15235063971) (lf 1053936877918584856) (lf 15235063971) (lf 15235063971)) (node (lf 44535120437257) (lf 8486529200181396406336) (lf 44535120437257) (lf 44535120437257)) (node (lf 1108012517094375590) (lf 7969786154746709934100) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 774698310208405636) (lf 94560952975371) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 33538124898317) (lf 7084369465202851627036) (lf 33538124898317) (lf 33538124898317)) (node (lf 1513254010252492816) (lf 101166210785318) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 1949872) (lf 972859989864153110) (lf 1949872) (lf 1949872))) (node (node (lf 10182728842672787832836) (lf 900814492802809900) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1343636) (lf 1026926274868150312) (lf 1343636) (lf 1343636)) (node (lf 9076770979996205891734) (lf 6494019600652427411464) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3350935) (lf 828755801064947750) (lf 3350935) (lf 3350935))) (node (node (lf 51129505521677) (lf 1053958870366240852) (lf 51129505521677) (lf 51129505521677)) (node (lf 106115221553312) (lf 8412697176895033917484) (lf 106115221553312) (lf 106115221553312)) (node (lf 14967070935) (lf 6493947545257412608012) (lf 14967070935) (lf 14967070935)) (node (lf 3309867) (lf 891820483728162884) (lf 3309867) (lf 3309867)))) (node (node (node (lf 10000375941) (lf 3309929) (lf 10000375941) (lf 10000375941)) (node (lf 1026915284114751620) (lf 1053947873035026456) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 118760746303624) (lf 8412697192288196706376) (lf 118760746303624) (lf 118760746303624)) (node (lf 61030076604459) (lf 972858890352525332) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1187975) (lf 128651921014808) (lf 1187975) (lf 1187975)) (node (lf 130303739076749) (lf 7822320292945868685340) (lf 130303739076749) (lf 130303739076749)) (node (lf 1744981) (lf 5903624711100845686792) (lf 1744981) (lf 1744981)) (node (lf 16510632146) (lf 738678306798600224) (lf 16510632146) (lf 16510632146))) (node (node (lf 47832447049751) (lf 954863182198259723) (lf 47832447049751) (lf 47832447049751)) (node (lf 135801968320663) (lf 1117009263874179112) (lf 135801968320663) (lf 135801968320663)) (node (lf 14564384981) (lf 7305793433487435923464) (lf 14564384981) (lf 14564384981)) (node (lf 3260687) (lf 7969876236634862157862) (lf 3260687) (lf 3260687))) (node (node (lf 990878240020267148) (lf 1053962166686400523) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 55531042054213) (lf 8633941017687197483062) (lf 55531042054213) (lf 55531042054213)) (node (lf 14765719712) (lf 7969741114352389636108) (lf 14765719712) (lf 14765719712)) (node (lf 3424567) (lf 972886378143219782) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1122313) (lf 3252619) (lf 1122313) (lf 1122313)) (node (lf 1035927981061849222) (lf 1026938369496236056) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 6241738821) (lf 8634058127770183745620) (lf 6241738821) (lf 6241738821)) (node (lf 1071985919098699946) (lf 828753600967917590) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 2214731789) (lf 981870486713761803) (lf 2214731789) (lf 2214731789)) (node (lf 7449600047) (lf 8634040082585348653084) (lf 7449600047) (lf 7449600047)) (node (lf 990910679573217476) (lf 7305586267904576503816) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 16712130743) (lf 7305793446681575456800) (lf 16712130743) (lf 16712130743))) (node (node (lf 48929945346069) (lf 981890277923356683) (lf 48929945346069) (lf 48929945346069)) (node (lf 12752076954) (lf 7822239236948668891180) (lf 12752076954) (lf 12752076954)) (node (lf 12765570287955624935450) (lf 999873891047030792) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3522841) (lf 855785096081817648) (lf 3522841) (lf 3522841))) (node (node (lf 14966595743) (lf 1117021359777448042) (lf 14966595743) (lf 14966595743)) (node (lf 56630687948871) (lf 9150548930943806783542) (lf 56630687948871) (lf 56630687948871)) (node (lf 1876069) (lf 855760901994168332) (lf 1876069) (lf 1876069)) (lf 3293511)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359063) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10805813393) (lf 125351036780568) (lf 10805813393) (lf 10805813393)) (node (lf 44535120453701) (lf 8486457142587358347328) (lf 44535120453701) (lf 44535120453701)) (node (lf 108203214782563847118798886) (lf 7453178241490100633620) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1155211) (lf 3441023) (lf 1155211) (lf 1155211)) (node (lf 10994736874783047434250) (lf 1035913683047612444) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 6375989323) (lf 9150612001129799385178) (lf 6375989323) (lf 6375989323)) (node (lf 16040943847) (lf 882787995705966614) (lf 16040943847) (lf 16040943847))) (node (node (lf 10134659219) (lf 125353386082344) (lf 10134659219) (lf 10134659219)) (node (lf 11879702701) (lf 864791188308672552) (lf 11879702701) (lf 11879702701)) (node (lf 119311441649815) (lf 738665112659066888) (lf 119311441649815) (lf 119311441649815)) (node (lf 1711431637323710524) (lf 792723701350400036) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 14698127515) (lf 1035937872303685643) (lf 14698127515) (lf 14698127515)) (node (lf 1441187619047702560) (lf 9150485875051465343020) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 1810651) (lf 6051207673089068548108) (lf 1810651) (lf 1810651)) (node (lf 3211559) (lf 108864000032838) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1089541) (lf 3514795) (lf 1089541) (lf 1089541)) (node (lf 1017906985415508131) (lf 954863182198259736) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 57730333810761) (lf 9150620994035402981440) (lf 57730333810761) (lf 57730333810761)) (node (lf 57731273498697) (lf 855765300040679444) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 253969) (lf 105557411430411) (lf 253969) (lf 253969)) (node (lf 90673421238059478307651620) (lf 8043600157037493141532) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 5704933443) (lf 6051162634893771505672) (lf 5704933443) (lf 5704933443)) (node (lf 958547) (lf 7305658335394219212826) (lf 958547) (lf 958547))) (node (node (lf 117108525670547) (lf 963864884028997643) (lf 117108525670547) (lf 117108525670547)) (node (lf 11437260579116744491030) (lf 954873077803057192) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 48934106603593) (lf 7969786148149640167432) (lf 48934106603593) (lf 48934106603593)) (node (lf 3178761) (lf 855785095410728998) (lf 3178761) (lf 3178761))) (node (node (lf 85837127663781805736280076) (lf 981902375571374166) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 13356277955) (lf 8486529189186280128556) (lf 13356277955) (lf 13356277955)) (node (lf 14967038111) (lf 7969687071156861091852) (lf 14967038111) (lf 14967038111)) (node (lf 3440941) (lf 909834882237677636) (lf 3440941) (lf 3440941)))) (node (node (node (lf 13221666949) (lf 3441003) (lf 13221666949) (lf 13221666949)) (node (lf 56628540153895) (lf 981894675969933336) (lf 56628540153895) (lf 56628540153895)) (node (lf 7181393995) (lf 8634103157169387765832) (lf 7181393995) (lf 7181393995)) (node (lf 13355929156955920744490) (lf 828750302432985110) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 1302667) (lf 136347495104523) (lf 1302667) (lf 1302667)) (node (lf 1062944631225090188) (lf 8486403079600620503068) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 102762974726248130400632852) (lf 7231790284410349322248) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2023543) (lf 747685504442744864) (lf 2023543) (lf 2023543))) (node (node (lf 84023517546408279848181766) (lf 1035927976698888203) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1107986675685179542) (lf 1117010363385823272) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 16711885015) (lf 882780300735184904) (lf 16711885015) (lf 16711885015)) (node (lf 3195157) (lf 7969885243834116915238) (lf 3195157) (lf 3195157))) (node (node (lf 2214846487) (lf 1117012563684425818) (lf 2214846487) (lf 2214846487)) (node (lf 125908377182403) (lf 8486403093894271664182) (lf 125908377182403) (lf 125908377182403)) (node (lf 7181492323) (lf 7231889365801174908940) (lf 7181492323) (lf 7181492323)) (node (lf 3350935) (lf 111057654382666) (lf 3350935) (lf 3350935)))) (node (node (node (lf 79790579942186610048679940) (lf 3449251) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 22542605918217) (lf 1026940568519524376) (lf 22542605918217) (lf 22542605918217)) (node (lf 6241787973) (lf 9150611997831264501844) (lf 6241787973) (lf 6241787973)) (node (lf 7315742765) (lf 7969741119849947774998) (lf 7315742765) (lf 7315742765))) (node (node (lf 3288473609) (lf 1053928081825431563) (lf 3288473609) (lf 3288473609)) (node (lf 16040468655) (lf 8634058096983858167836) (lf 16040468655) (lf 16040468655)) (node (lf 990910679573102740) (lf 828747002958528520) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 1117028512710705334) (lf 891800692518862880) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 18143619751945) (lf 1035933476472012864) (lf 18143619751945) (lf 18143619751945)) (node (lf 1564735) (lf 8633895976193365557292) (lf 1564735) (lf 1564735)) (node (lf 122610379350171) (lf 5903624713299868942348) (lf 122610379350171) (lf 122610379350171)) (node (lf 3277083) (lf 7305766433879904206896) (lf 3277083) (lf 3277083))) (node (node (lf 12819095703) (lf 864776894657298456) (lf 12819095703) (lf 12819095703)) (node (lf 98531217821735768226848774) (lf 9150566945342316298294) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 107598678058756990325784612) (lf 891789699013197836) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3375437)))) (node (node (node (node (lf 1335429) (lf 3178841) (lf 1335429) (lf 1335429)) (node (lf 1335331) (lf 819749693805658136) (lf 1335331) (lf 1335331)) (node (lf 48933703852103) (lf 8412679173491640680512) (lf 48933703852103) (lf 48933703852103)) (node (lf 127008828350631) (lf 720657311219318804) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1155085) (lf 9059893259) (lf 1155085) (lf 1155085)) (node (lf 15772000427) (lf 7379472334386467536924) (lf 15772000427) (lf 15772000427)) (node (lf 7449862223) (lf 9150621013826612281444) (lf 7449862223) (lf 7449862223)) (node (lf 16040911023) (lf 8191246163922941165590) (lf 16040911023) (lf 16040911023))) (node (node (lf 14161207443) (lf 128651921014824) (lf 14161207443) (lf 14161207443)) (node (lf 11879686289) (lf 1026920777309929512) (lf 11879686289) (lf 11879686289)) (node (lf 118211661586583) (lf 7231871349203642138632) (lf 118211661586583) (lf 118211661586583)) (node (lf 210014640652382) (lf 7453367401470543560740) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 8043492070650799079562) (lf 963886877550231636) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 106115691389105) (lf 8486457131592242069548) (lf 106115691389105) (lf 106115691389105)) (node (lf 1810589) (lf 7231799293808627335180) (lf 1810589) (lf 1810589)) (node (lf 3326247) (lf 12348883024) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4630585349) (lf 3457381) (lf 4630585349) (lf 4630585349)) (node (lf 10773348921001831055364) (lf 1053942375476805656) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 99135754527527676485861384) (lf 8412670170690432434248) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 57731273269289) (lf 7969876226739257507860) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 385035) (lf 116553869885451) (lf 385035) (lf 385035)) (node (lf 97318390292645) (lf 7379562406379015110684) (lf 97318390292645) (lf 97318390292645)) (node (lf 14295916739) (lf 828739306377019400) (lf 14295916739) (lf 14295916739)) (node (lf 974899) (lf 7969759136447480545306) (lf 974899) (lf 974899))) (node (node (lf 14295408773) (lf 1035922479140667403) (lf 14295408773) (lf 14295408773)) (node (lf 105015777091751) (lf 1035937872303685672) (lf 105015777091751) (lf 105015777091751)) (node (lf 48934106505241) (lf 891813890416492552) (lf 48934106505241) (lf 48934106505241)) (node (lf 3293449) (lf 101166210482214) (lf 3293449) (lf 3293449))) (node (node (lf 88521223397517) (lf 1035945571368353878) (lf 88521223397517) (lf 88521223397517)) (node (lf 13624729795) (lf 9150620983040286703660) (lf 13624729795) (lf 13624729795)) (node (lf 14967087321) (lf 6125057699778824273932) (lf 14967087321) (lf 14967087321)) (node (lf 3178801) (lf 107759119499332) (lf 3178801) (lf 3178801)))) (node (node (node (lf 73735) (lf 3162479) (lf 73735) (lf 73735)) (node (lf 88859811084653856798556166) (lf 1117002666804314136) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 981897982089117834) (lf 9150639012831959007304) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 131407411962059) (lf 720658410730946582) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1433735) (lf 774704900767711243) (lf 1433735) (lf 1433735)) (node (lf 3288719399) (lf 8043735265026314502172) (lf 3288719399) (lf 3288719399)) (node (lf 119311307530437) (lf 8191020976244990836744) (lf 119311307530437) (lf 119311307530437)) (node (lf 8121147447) (lf 792721502327144480) (lf 8121147447) (lf 8121147447))) (node (node (lf 118209782210711) (lf 900825487650652224) (lf 118209782210711) (lf 118209782210711)) (node (lf 136902151184567) (lf 1117012562409111592) (lf 136902151184567) (lf 136902151184567)) (node (lf 136903762026697) (lf 8191246156226359771144) (lf 136903762026697) (lf 136903762026697)) (node (lf 3211543) (lf 972868785957175334) (lf 3211543) (lf 3211543))) (node (node (lf 4228112411) (lf 1117018060974129252) (lf 4228112411) (lf 4228112411)) (node (lf 1026937276696404162) (lf 8043735279319965663286) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 15369789635) (lf 7305703363693911605260) (lf 15369789635) (lf 15369789635)) (lf 3473729))) (node (node (node (lf 110510650499205) (lf 3187075) (lf 110510650499205) (lf 110510650499205)) (node (lf 57727112241161) (lf 1053967664244621336) (lf 57727112241161) (lf 57727112241161)) (node (lf 7315529741) (lf 8412697199984778100822) (lf 7315529741) (lf 7315529741)) (node (lf 1941739) (lf 7969786155846221561878) (lf 1941739) (lf 1941739))) (node (node (lf 5436219409) (lf 100064618266664) (lf 5436219409) (lf 5436219409)) (node (lf 12819226791) (lf 9150611967044938924060) (lf 12819226791) (lf 12819226791)) (node (lf 48934106488855) (lf 6125039683181291503624) (lf 48934106488855) (lf 48934106488855)) (node (lf 1693419988264583272) (lf 87967910199328) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 10330573015638421454868) (lf 1053947873035026443) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 4228309023) (lf 7896071249239915102252) (lf 4228309023) (lf 4228309023)) (node (lf 999920078253867210) (lf 6493920523659648335884) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3391773) (lf 7969885249331675054128) (lf 3391773) (lf 3391773))) (node (node (lf 1318945) (lf 981870486713761816) (lf 1318945) (lf 1318945)) (node (lf 118211393167559) (lf 9150620988537844842550) (lf 118211393167559) (lf 118211393167559)) (node (lf 130307497435301) (lf 999876089399083020) (lf 130307497435301) (lf 130307497435301)) (lf 3539277))))) (node (node (node (node (node (lf 548869) (lf 3342673) (lf 548869) (lf 548869)) (node (lf 10625473221738958618640) (lf 94560953106456) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 127008023109831) (lf 8412616123096857378880) (lf 127008023109831) (lf 127008023109831)) (node (lf 129757741613220) (lf 6124994653782087483412) (lf 129757741613220) (lf 129757741613220))) (node (node (lf 109960827576454) (lf 3441021) (lf 109960827576454) (lf 109960827576454)) (node (lf 10920940892388331929636) (lf 774704900767809564) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 12249124504285802430476) (lf 8634103164865969160278) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 15906676909) (lf 999900282413105174) (lf 15906676909) (lf 15906676909))) (node (node (lf 11879456905) (lf 109955994943499) (lf 11879456905) (lf 11879456905)) (node (lf 35737416605737) (lf 900814488306286632) (lf 35737416605737) (lf 35737416605737)) (node (lf 122610110882003) (lf 7969714090555602108424) (lf 122610110882003) (lf 122610110882003)) (node (lf 16712122552) (lf 7969741127546529169444) (lf 16712122552) (lf 16712122552))) (node (node (lf 10404098780955983101962) (lf 963880277192015879) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 106115691372703) (lf 9150449846254446313516) (lf 106115691372703) (lf 106115691372703)) (node (lf 1810525) (lf 7453151215494289850380) (lf 1810525) (lf 1810525)) (node (lf 3211553) (lf 104465953521726) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1204363) (lf 3473755) (lf 1204363) (lf 1204363)) (node (lf 6644097059) (lf 981879282806915096) (lf 6644097059) (lf 6644097059)) (node (lf 57729259986953) (lf 8486484164185122619456) (lf 57729259986953) (lf 57729259986953)) (node (lf 1108016365720846534) (lf 8191102047635353419796) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 95118293082253) (lf 2684551179) (lf 95118293082253) (lf 95118293082253)) (node (lf 26941055131685) (lf 8486276978811053899804) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040714439) (lf 720652914045222924) (lf 16040714439) (lf 16040714439)) (node (lf 1949932) (lf 972859988790345750) (lf 1949932) (lf 1949932))) (node (node (lf 15944596496389) (lf 864785690750451723) (lf 15944596496389) (lf 15944596496389)) (node (lf 1507492) (lf 954868679756480552) (lf 1507492) (lf 1507492)) (node (lf 9076798002144061571270) (lf 8191102041038283653128) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3227907) (lf 90166933454884) (lf 3227907) (lf 3227907))) (node (node (lf 33537051025421) (lf 1035944469373550603) (lf 33537051025421) (lf 33537051025421)) (node (lf 106115624272048) (lf 8486466138791496826924) (lf 106115624272048) (lf 106115624272048)) (node (lf 6376054863) (lf 675616916899020812) (lf 6376054863) (lf 6376054863)) (node (lf 3162411) (lf 972881980096708670) (lf 3162411) (lf 3162411)))) (node (node (node (lf 10000343173) (lf 3424615) (lf 10000343173) (lf 10000343173)) (node (lf 15369347237) (lf 981890277923356696) (lf 15369347237) (lf 15369347237)) (node (lf 118760746303684) (lf 8486466154184659615816) (lf 118760746303684) (lf 118760746303684)) (node (lf 13282128667113555558440) (lf 909808495569223700) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 647215) (lf 126452897726488) (lf 647215) (lf 647215)) (node (lf 97318390243469) (lf 8486367050803601473564) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698569923) (lf 7969624018563054534664) (lf 14698569923) (lf 14698569923)) (node (lf 2023651) (lf 7969903251635556663322) (lf 2023651) (lf 2023651))) (node (node (lf 30238650343447) (lf 864791193073483830) (lf 30238650343447) (lf 30238650343447)) (node (lf 135802102669463) (lf 1026937269984591912) (lf 135802102669463) (lf 135802102669463)) (node (lf 66526426767385) (lf 101164197412872) (lf 66526426767385) (lf 66526426767385)) (node (lf 3162383) (lf 855775195645329446) (lf 3162383) (lf 3162383))) (node (node (lf 121506840682637) (lf 1026940568519524363) (lf 121506840682637) (lf 121506840682637)) (node (lf 1613893) (lf 8043645207327418089526) (lf 1613893) (lf 1613893)) (node (lf 122060556402848) (lf 7231871351402665394188) (lf 122060556402848) (lf 122060556402848)) (node (lf 3195187) (lf 972886377069412422) (lf 3195187) (lf 3195187)))) (node (node (node (lf 1237127) (lf 3482023) (lf 1237127) (lf 1237127)) (node (lf 127005875364007) (lf 1053958868151468056) (lf 127005875364007) (lf 127005875364007)) (node (lf 5436432453) (lf 9150548947436481200212) (lf 5436432453) (lf 5436432453)) (node (lf 1071986469458690218) (lf 738672807629848598) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 7600842271574581133446) (lf 954848888546885639) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 7449468971) (lf 8043744272225569259548) (lf 7449468971) (lf 7449468971)) (node (lf 121510599237781) (lf 828744803935240200) (lf 121510599237781) (lf 121510599237781)) (node (lf 7986667575) (lf 999900283084193824) (lf 7986667575) (lf 7986667575))) (node (node (lf 7896026205551422750854) (lf 963875882433953856) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1556634) (lf 1117021358502264872) (lf 1556634) (lf 1556634)) (node (lf 52232909840411) (lf 972852292208951304) (lf 52232909840411) (lf 52232909840411)) (node (lf 3408153) (lf 101166479114282) (lf 3408153) (lf 3408153))) (node (node (lf 10805829787) (lf 1117019160754192486) (lf 10805829787) (lf 10805829787)) (node (lf 1026937276696404100) (lf 8412679167994082541622) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 15772442819) (lf 101164465651724) (lf 15772442819) (lf 15772442819)) (lf 3211591)))) (node (node (node (node (lf 286739) (lf 3473749) (lf 286739) (lf 286739)) (node (lf 10805829789) (lf 116553870016536) (lf 10805829789) (lf 10805829789)) (node (lf 8486466157489772093574) (lf 7896161332227578953792) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 57731273252903) (lf 675621313334919188) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 221195) (lf 3359103) (lf 221195) (lf 221195)) (node (lf 10994466657705893576714) (lf 963856087935942684) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 6376005711) (lf 9150639020528540401750) (lf 6376005711) (lf 6376005711)) (node (lf 7449960495) (lf 855766399552307222) (lf 7449960495) (lf 7449960495))) (node (node (lf 1543675923) (lf 119852807553031) (lf 1543675923) (lf 1543675923)) (node (lf 11215908654132681342992) (lf 1035922479140667432) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 135804653084887) (lf 828752500516749320) (lf 135804653084887) (lf 135804653084887)) (node (lf 893021) (lf 7969759141945038684196) (lf 893021) (lf 893021))) (node (node (lf 120407194837147) (lf 1026930675263766600) (lf 120407194837147) (lf 120407194837147)) (node (lf 1581121) (lf 8412616112101741101100) (lf 1581121) (lf 1581121)) (node (lf 761941) (lf 666609717644263436) (lf 761941) (lf 761941)) (node (lf 3195173) (lf 972885284000301124) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1597587) (lf 3277151) (lf 1597587) (lf 1597587)) (node (lf 11476983971) (lf 1116987273641295896) (lf 11476983971) (lf 11476983971)) (node (lf 57730333745221) (lf 8634103152771341254720) (lf 57730333745221) (lf 57730333745221)) (node (lf 1108016365720617126) (lf 792714905257377812) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 774704907479523466) (lf 100064618266648) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 26941055082509) (lf 7379517370382741323804) (lf 26941055082509) (lf 26941055082509)) (node (lf 1728595) (lf 5460866824533992112136) (lf 1728595) (lf 1728595)) (node (lf 1933488) (lf 999881587628425238) (lf 1933488) (lf 1933488))) (node (node (lf 83418980732527781374738436) (lf 954857688062918700) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12349374612) (lf 1035933474257109032) (lf 12349374612) (lf 12349374612)) (node (lf 9076798002144061472918) (lf 7305676339897124077576) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3449251) (lf 828759099599880230) (lf 3449251) (lf 3449251))) (node (node (lf 85835946946058649289785356) (lf 1117009264881107028) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1597507) (lf 8486484153190006341676) (lf 1597507) (lf 1597507)) (node (lf 14967070927) (lf 7231817308207136849932) (lf 14967070927) (lf 14967070927)) (node (lf 3326251) (lf 7969885260326791331908) (lf 3326251) (lf 3326251)))) (node (node (node (lf 11074117765) (lf 3342697) (lf 11074117765) (lf 11074117765)) (node (lf 1368103) (lf 1116998268757737496) (lf 1368103) (lf 1368103)) (node (lf 118760746287240) (lf 8634058121173113978952) (lf 118760746287240) (lf 118760746287240)) (node (lf 13355938164705535475786) (lf 999880488116797460) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 1302673) (lf 128649974185995) (lf 1302673) (lf 1302673)) (node (lf 792728653582860428) (lf 7896107269240841109532) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 51133264076869) (lf 6124985639985762959368) (lf 51133264076869) (lf 51133264076869)) (node (lf 991349) (lf 6494001599448057430048) (lf 991349) (lf 991349))) (node (node (lf 84022336846697872777953286) (lf 963870384875814966) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 855785096552431766) (lf 981902372551442472) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 119311441764553) (lf 7453367386077380771848) (lf 119311441764553) (lf 119311441764553)) (node (lf 3293455) (lf 882796793409601574) (lf 3293455) (lf 3293455))) (node (node (lf 990879889489035404) (lf 1117012562409111559) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 6778691653) (lf 7822320307239519846454) (lf 6778691653) (lf 6778691653)) (node (lf 1859683) (lf 8191102043237306908684) (lf 1859683) (lf 1859683)) (node (lf 3244351) (lf 999907975907491910) (lf 3244351) (lf 3244351)))) (node (node (node (lf 40133852209157) (lf 3375481) (lf 40133852209157) (lf 40133852209157)) (node (lf 1035927981531652230) (lf 1035945568885194776) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 7315480645) (lf 9150566961834990714964) (lf 7315480645) (lf 7315480645)) (node (lf 1941613) (lf 7010510428015306260502) (lf 1941613) (lf 1941613))) (node (node (lf 3288473613) (lf 1026906483658555403) (lf 3288473613) (lf 3288473613)) (node (lf 11879702699) (lf 9150548916650155622428) (lf 11879702699) (lf 11879702699)) (node (lf 990910679573217428) (lf 7969669054559328321544) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 16577781975) (lf 7453367399271520305184) (lf 16577781975) (lf 16577781975))) (node (node (lf 18143619768329) (lf 1026926277217255488) (lf 18143619768329) (lf 18143619768329)) (node (lf 4362575917) (lf 8043600165833586163756) (lf 4362575917) (lf 4362575917)) (node (lf 12765561280206010400794) (lf 1071931485487693832) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3162395) (lf 891813893100847152) (lf 3162395) (lf 3162395))) (node (node (lf 10671579287) (lf 85764591550488) (lf 10671579287) (lf 10671579287)) (node (lf 98530627489893313900199942) (lf 8412697182392592056374) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 57731139018789) (lf 7453367388276404027404) (lf 57731139018789) (lf 57731139018789)) (lf 3342663)))) (node (node (node (node (lf 1106053) (lf 3408215) (lf 1106053) (lf 1106053)) (node (lf 12953329821) (lf 126450682626072) (lf 12953329821) (lf 12953329821)) (node (lf 48933166964805) (lf 8634031095177303195712) (lf 48933166964805) (lf 48933166964805)) (node (lf 108203214755541699262988326) (lf 6125039689778361270292) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 1269899) (lf 3473791) (lf 1269899) (lf 1269899)) (node (lf 11745468587) (lf 1053928081825529884) (lf 11745468587) (lf 11745468587)) (node (lf 7449731147) (lf 9150621008329054142554) (lf 7449731147) (lf 7449731147)) (node (lf 16040943823) (lf 7969876227838769135638) (lf 16040943823) (lf 16040943823))) (node (node (lf 10403094675) (lf 125351036780555) (lf 10403094675) (lf 10403094675)) (node (lf 12953460911) (lf 900819985864507432) (lf 12953460911) (lf 12953460911)) (node (lf 135804250415255) (lf 8781388844198808289288) (lf 135804250415255) (lf 135804250415255)) (node (lf 1941725) (lf 999900283352629284) (lf 1941725) (lf 1941725))) (node (node (lf 10671579283) (lf 1053952273028038728) (lf 10671579283) (lf 10671579283)) (node (lf 11806208975238779502624) (lf 7896161321232462676012) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 14832853205) (lf 6124994649384040972300) (lf 14832853205) (lf 14832853205)) (node (lf 3227943) (lf 1071965575314260038) (lf 3227943) (lf 3227943)))) (node (node (node (lf 872488965) (lf 3375461) (lf 872488965) (lf 872488965)) (node (lf 1351717) (lf 963870381587218456) (lf 1351717) (lf 1351717)) (node (lf 48933703852041) (lf 9150639008433912496192) (lf 48933703852041) (lf 48933703852041)) (node (lf 57731273498665) (lf 7305793440084505690132) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 385041) (lf 109960223064088) (lf 385041) (lf 385041)) (node (lf 90673421238059478307651596) (lf 8412535038512355262492) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 6107619411) (lf 6124949611188743929864) (lf 6107619411) (lf 6107619411)) (node (lf 958515) (lf 8191102050933888303130) (lf 958515) (lf 958515))) (node (node (lf 14295408787) (lf 981879282806915083) (lf 14295408787) (lf 14295408787)) (node (lf 11437512784544503578662) (lf 963880277192015912) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 66526426882133) (lf 792708308187611144) (lf 66526426882133) (lf 66526426882133)) (node (lf 3211529) (lf 882806693175001126) (lf 3211529) (lf 3211529))) (node (node (lf 85837127663780156267462668) (lf 1026938369496236043) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 13624713411) (lf 8634103141776224976940) (lf 13624713411) (lf 13624713411)) (node (lf 122610245099727) (lf 828750301761896460) (lf 122610245099727) (lf 122610245099727)) (node (lf 3457325) (lf 909834883848290372) (lf 3457325) (lf 3457325)))) (node (node (node (lf 13221798021) (lf 3457387) (lf 13221798021) (lf 13221798021)) (node (lf 56628003266595) (lf 1026930672914726936) (lf 56628003266595) (lf 56628003266595)) (node (lf 58829979639883) (lf 9150611991234194735176) (lf 58829979639883) (lf 58829979639883)) (node (lf 13355938164155175485482) (lf 7010483406417541988374) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 1433739) (lf 136348770959384) (lf 1433739) (lf 1433739)) (node (lf 1062946280693858444) (lf 8633977032190565351452) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 102762974708232082422267924) (lf 7305577260705321746440) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 991351) (lf 7969741125347505913888) (lf 991351) (lf 991351))) (node (node (lf 84023517546408279781031942) (lf 1053942377691824182) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1107989974220062870) (lf 1026940568519524392) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 136903762043081) (lf 7453376393276635529224) (lf 136903762043081) (lf 136903762043081)) (node (lf 3227925) (lf 8191246172719034187814) (lf 3227925) (lf 3227925))) (node (node (lf 4228128799) (lf 1035953265466703883) (lf 4228128799) (lf 4228128799)) (node (lf 125908377215173) (lf 8633977046484216512566) (lf 125908377215173) (lf 125908377215173)) (node (lf 6913024067) (lf 7453250294686092181516) (lf 6913024067) (lf 6913024067)) (node (lf 3375425) (lf 118754235842640) (lf 3375425) (lf 3375425)))) (node (node (node (lf 79791760533807327459983364) (lf 3473785) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 57727112241189) (lf 1053962166686400536) (lf 57727112241189) (lf 57727112241189)) (node (lf 7315529797) (lf 8634112170965712289876) (lf 7315529797) (lf 7315529797)) (node (lf 893029) (lf 747680008495218710) (lf 893029) (lf 893029))) (node (node (lf 5435957257) (lf 1116978478555529244) (lf 5435957257) (lf 5435957257)) (node (lf 11745452199) (lf 9150566931048665137180) (lf 11745452199) (lf 11745452199)) (node (lf 1761367) (lf 7305604282303086018568) (lf 1761367) (lf 1761367)) (node (lf 2039929) (lf 891800694129475616) (lf 2039929) (lf 2039929))) (node (node (lf 48930482233365) (lf 1035933474257109003) (lf 48930482233365) (lf 48930482233365)) (node (lf 35738356211759) (lf 9150404810258172526636) (lf 35738356211759) (lf 35738356211759)) (node (lf 122610245066955) (lf 6051198665889813790732) (lf 122610245066955) (lf 122610245066955)) (node (lf 3293467) (lf 7305793455477668479024) (lf 3293467) (lf 3293467))) (node (node (lf 14966579351) (lf 900805692213133336) (lf 14966579351) (lf 14966579351)) (node (lf 98531217821735768159698950) (lf 8634103147273783115830) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 107598678076771388835266596) (lf 909804095912099852) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3391821)))) (node (node (node (node (lf 1597573) (lf 3342681) (lf 1597573) (lf 1597573)) (node (lf 2617548835) (lf 864785690750451736) (lf 2617548835) (lf 2617548835)) (node (lf 57729796874311) (lf 8486466149786613104704) (lf 57729796874311) (lf 57729796874311)) (node (lf 135805726941383) (lf 6494001592850987663380) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 3020136461) (lf 9060024331) (lf 3020136461) (lf 3020136461)) (node (lf 11745452195) (lf 7822194192156302082076) (lf 11745452195) (lf 11745452195)) (node (lf 13893198023) (lf 9150639028225121796196) (lf 13893198023) (lf 13893198023)) (node (lf 131407411994831) (lf 891795196571336726) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 14161240211) (lf 128649974317067) (lf 14161240211) (lf 14161240211)) (node (lf 12953460881) (lf 1035927976698888232) (lf 12953460881) (lf 12953460881)) (node (lf 135804653068487) (lf 7305658325498614562824) (lf 135804653068487) (lf 135804653068487)) (node (lf 210014640652350) (lf 882795692287361060) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 1286173) (lf 981901273039798283) (lf 1286173) (lf 1286173)) (node (lf 106115691389089) (lf 8634031084182186917932) (lf 106115691389089) (lf 106115691389089)) (node (lf 14832803997) (lf 7305586270103599759372) (lf 14832803997) (lf 14832803997)) (node (lf 3375401) (lf 118759604682840) (lf 3375401) (lf 3375401)))) (node (node (node (lf 1409392645) (lf 3506533) (lf 1409392645) (lf 1409392645)) (node (lf 11611185315) (lf 1116992771199516696) (lf 11611185315) (lf 11611185315)) (node (lf 119310502125765) (lf 8486457146985404858440) (lf 119310502125765) (lf 119310502125765)) (node (lf 66527500738633) (lf 891794095449096212) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 647179) (lf 117656804573208) (lf 647179) (lf 647179)) (node (lf 97318390292621) (lf 7822284264148849655836) (lf 97318390292621) (lf 97318390292621)) (node (lf 14295916691) (lf 7231754255613330292744) (lf 14295916691) (lf 14295916691)) (node (lf 811091) (lf 909828290133966874) (lf 811091) (lf 811091))) (node (node (lf 954848892909928580) (lf 1053936880133685292) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 105015777091735) (lf 1053952271081603112) (lf 105015777091735) (lf 105015777091735)) (node (lf 66526426882073) (lf 909828288926007304) (lf 66526426882073) (lf 66526426882073)) (node (lf 3326217) (lf 972878685722574886) (lf 3326217) (lf 3326217))) (node (node (lf 86322065875085) (lf 1053959967663112203) (lf 86322065875085) (lf 86322065875085)) (node (lf 14161600707) (lf 9150638997438796218412) (lf 14161600707) (lf 14161600707)) (node (lf 14967087265) (lf 7231862344203410636812) (lf 14967087265) (lf 14967087265)) (node (lf 3211569) (lf 972885278631592004) (lf 3211569) (lf 3211569)))) (node (node (node (lf 188423) (lf 3244399) (lf 188423) (lf 188423)) (node (lf 88859811120682653817520134) (lf 963886874261880856) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1053955576127045770) (lf 8043744303011894837332) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 131407411962027) (lf 6125057705276382412822) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1695879) (lf 819740897712504843) (lf 1695879) (lf 1695879)) (node (lf 4228259887) (lf 8412670146501176623132) (lf 4228259887) (lf 4228259887)) (node (lf 119311307530389) (lf 666607518621007880) (lf 119311307530389) (lf 119311307530389)) (node (lf 974951) (lf 855785095008075808) (lf 974951) (lf 974951))) (node (node (lf 819742003734659206) (lf 900825483422728203) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 16711688377) (lf 1035953265466703912) (lf 16711688377) (lf 16711688377)) (node (lf 16711885001) (lf 891787499989942280) (lf 16711885001) (lf 16711885001)) (node (lf 3227927) (lf 999890383721447462) (lf 3227927) (lf 3227927))) (node (node (lf 6375596059) (lf 1117018059967332363) (lf 6375596059) (lf 6375596059)) (node (lf 954873085387358340) (lf 8412670160794827784246) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 15369789603) (lf 7453277316283856453644) (lf 15369789603) (lf 15369789603)) (lf 3506497))) (node (node (node (lf 79174032212100) (lf 3219847) (lf 79174032212100) (lf 79174032212100)) (node (lf 26940786647049) (lf 1117018059967332376) (lf 26940786647049) (lf 26940786647049)) (node (lf 6241689613) (lf 8486484176279750525014) (lf 6241689613) (lf 6241689613)) (node (lf 15906726117) (lf 855785094336987158) (lf 15906726117) (lf 15906726117))) (node (node (lf 9731940489) (lf 100059182333963) (lf 9731940489) (lf 9731940489)) (node (lf 16040452263) (lf 8634112140179386712092) (lf 16040452263) (lf 16040452263)) (node (lf 52232641372183) (lf 6493974564656153624584) (lf 52232641372183) (lf 52232641372183)) (node (lf 1693419988264583256) (lf 972865487422292000) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 10330573011789929414664) (lf 1116998269764829248) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 11732417495893667069982) (lf 8043645201829859950636) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 999920078253867162) (lf 828743704692031500) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3440925) (lf 972874283515314224) (lf 3440925) (lf 3440925))) (node (node (lf 18144022470681) (lf 1026906483658555416) (lf 18144022470681) (lf 18144022470681)) (node (lf 127007486189767) (lf 9150639002936354357302) (lf 127007486189767) (lf 127007486189767)) (node (lf 129757741859012) (lf 76972793921548) (lf 129757741859012) (lf 129757741859012)) (lf 3178833))))))
set_option maxRecDepth 524288 in
private def p45723 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2ce28b5c09121d545a68698734a2cf1dc43f3516589ee16ea8a6c3b322993fc63678ff0a1bb437406450b385c642ca8b1c09905de039a230c09b08c11d1e02e80c90e8e21f439a8079000a450a8b0c31d01cd44d61d1821aa1c70324871815088cb026c23247e5a26a1f928afc06905e2039a8acc1dd011e45628aec1090b99456e19990c2a2b3044c19990eaa2af1ce43d55153891601741d99152a2ab01748a9c42107e1451e07a84990c1e451a8a8c0c90e961ce403c47518ea203228a7c05d02de05428a6c64d08b1452e1988268a2931ce44005147850a109c394c05d0e511cae39583f4a28b1d1c0645143a16e0972435c88510d61b128a0c05d04ea00ec03a513f8e721f0289ec16f01e609e416e90c2a2770e4418850c380ba43bc418879b04b6003c00290c2a1df017439e876321dd437686e82608fa321843e850cd802a03248668724a273045419447ad90621eb289bc2f50d4544d643e91338ffe12b2898c06703ee14440b0512f822a42e23f7c7d50fdd433e41887768e931d2406441878192433c0c3512d891e405606484ad202a1d1a895c2f50d4d44a688d839aa1b308a486c512780ba03ac05080770e721d12853c069214d0a3e048828ea24b443c14387a310ed443e367910ea2470dbc183839aa2430194023909ca20f0194883511f86b20d4a88ec103058e0c82879c09502060b1c879511b90e61f6a88cc2370659445e1788268a22b1bf4889c71510e2221444147a390ce1e8a888c0cf01b643a237fc6cf096615142c486fe8e631cc440850a785e2429a887c6d70df944364498823910a208a885d0e50f5521ce43a88728e9f1d3c0645109903620d444c480b910a202a883c10721d1441610b83aaa20718cc8015101875a42ae08090aa8eab1d5443f8736a1ff2ecc2d18baaa173019c0fa90b88f4f21f43d3479790da1e5a87ec7890e7321b439c50f780c209e487b50fb81fe01fa875c05f0192438c0ab47a98f5243ac18650f9808e020287bc03900e91d0e43f8742a15f42bc18650078e42223e38a9007111d1cce41b8733111e1c82879c04f0151438643f87a8a1bb43843cb4793842e0eb2396c06121e51cae3f780c90e5a1d42391c7930f361c8c39587350fda43723f4c74b01911ca606487470e961c8c39487350fd2437686e8078a1eb21b43f450f384460972878c3b309fe0fda877c0750006053a876c1bb065143ae43f87bea1d3011c03f50e7a1c6032286fd0df01914396436875ea1c71d7c870c86d0e95437e3a69037029d1f0e39587c2a1bb001c1f850ab812a070c855475b90fa1d6a86dc05f007603cc0b790ad80ea03248568734a1b30bf4034833d04d11dd643087748f0f1e1c3c950d783b6053a86ac87d0f251dc643f8770a1a721f43f250d18192433e3b890cd90fe1d22865c785040d432606490ad0f09431e0678320a18b04540af47618ec221843cc50c3829e01d4860c75b0f0f21f439a412d825a1e1c85fc87f0ea942f6395879aa177224c429c88510a542e619f815ea16f1e6c064872b0e9d42d62228084a167088c12d50b1861642be06487bd215b21f43a350ab809a02a2854c06905fa429e1148268810b019404250a586b61c1a851c06905fa08a413550a18dae1c7c7f686faa13f0dd438f509d820a01fa84dc4a50b753fc636b8ff0a1331544384509784621b3284ac55d0e091bfe26a88110dfe1cc63988878a12721bc848c733111e423e36b8720a11b1aac1818392a1171bb41ad8708a1131bb41ae8708a10f048c83750858e260e52841d02d006542063eb8733111e41ea83fc22b009e093283ec4b90aa241da83dc6e30e4141e625c859f20ef04ec27750758fae1f2644887c8a0e71b3c37f507182960ce2837c35b065141b63bf880d90ea2032410c82111221dea3b5c7310ed541ae374870720d30e743565067901241964488820a0c704241905061842e1732397c72f0f9a0ce282fc59d0395417640488159122205282dc31f062e039a82cc02d005e17aa82bc23305f60a8a82ac14b0a09414e17b82a2a0a3156c382504f8dc60de419b504d8da614d425884d2a097006c01783dea09301541f3504784560daa822c36706d6026411582f90545410e290851902414106032810700fd404e1de9012a07f026c24f83bd08c940f681e8d67083e356a81ed03b1ad2108c6ac503b886a10746af408180ca041404050398fd640de4308760a06b02641b5503381b2037c01950318da217e4817c715107621d4443502d845a1b32294c6ef0a5201ac24f840aa05701ac24f8408a0531a9c35782f5204f12a407350258232132a811c6c70d9614aa810c105203f019403f501d820a01942228080a037045409f50198abe1c2a80bc065020e020a80ac87d0ffd404e04d849f08b914be29786c90a5140462df8718a01f130c262900b064d403638a8393110622143ec500b8496090c01950098e2a2084803c8911101401633984550ca5400e36786fd0be640064388839910a20e27ffc58b0cf63ff615a8ffb8e2a1edc43388889ff31b240f781f106a53fde2c584550add3fd609c83289fe7188c7ef4ff18dfa3fbe38f8fed90de3fae448888e9fd31b3c36d853f0dfd3f9e08f819c9fcb1b2c364862d0c4e0bfc1344fe38d9e1b7437f4fe1897a12fc0194fdf845e0bdc1384fdd84aa0a1a37dc6cf0df5) (q (ReplayFast.packedGroup 6 0x19f44eb89e3246f174c32a5235896615ba919c0610fda43d485e87e900160972918c093092e20d2917c0950202039a916c3b5087e1022915c051015548a6252887501cd489e1d98427242f0fc48b4d16900f121d60f38215242d1d0601f805f01da489c43a875b0e81489e0d480a0a44b0b7c1c8837ea44700f407a8285086601e2910c5e10cc9487e16f83910e9e1f4c1bf521d8b3a073a7bec03d08360fc47bcd16900ed3dde7bc8f7d08623dda7bcc41b084a3de290dc0450155486608d918ca42f15e47f352158c161a4a909c50b0af948460f7815ea41f0784199814ea41b13042ca85ad0af91ea615382210f51463e3528718a1b70b8c111833321b53f4e27d81569f8717a48c74fc19f86123c24c8fc09f873f4c2468fc2a417186430f86cca413158c2dd52078bd61b32902c0950399480e2cf8718a4030f041df86cca3ff1fbc1f7418781220b940c351fd8f0e09728fdd14f07bd47e68858294a3ef0bcc08483a1064147d62598568a26b042489a51f3843e45048f8c78704b547be2478834a3db10dc03b91eb8e7e47a640384aca26b07a489a51e783ee057a8e1c67d2385479600d901ea3c7176c2ff51e185ea0c828bdc06722f5477e070821aa3bb0e14073502783f2409a8edc3b107dd476634b80e6a3af13dc0b051d58d261f543ce51d3822a059a8e8c05707bd473e0b0802f081147368a783e2a397163c38a51c984ba004c1f851c786961b328e2c2dd0c1a1a4a813c301204d470e2ed866aa17f42fc09751c18cfa19aa87ed0fd040d46fe2528408859b0b3438c51bd876a0f7a8ddc03107c146de41a87510e6a1fbc8db51b9a05a09328dbc079236b001c1f751b382a21d6c3a951b189fe055a865c835219504b60968206a35f14440b251ad876a10428d5c4f72353182420851a7894e0ed420551a58092407a8d1c60f23430ec41f8519f83ea43128cec7e10e29466e1809199894e039a3d4c2db0f520a428bfd02f0bed45663ad90d6a2ab1c543f08394a29f0eec1dc86cca29b013c16680aca28f077c41a514580ea430486b514386020e3289ec047203d44ee86e8160a24f1cf4878c7c3062143a60b790d6a1bb1bcc1a850dba1661e5487082948e9701a43a545a583ca169281dc061228540d603090dc91230b748a3472380c61c8a446c1d521b514a6294852a9117123c256488985be44ea443c09322992216174915891031254878487f811a449a43ec097206921d60ea917e90db07548a7486783aa44f2432c48d22a9218e21b903a80f3017403c407580ba01d203bc05d00ed01ee02e807a8beb1b442fa45f78da217da12dc06104b50a4604882908313023c0c4418b811e062a1f9c06307e50fc603183f08143023405043ef80c60fba1fbc06307ed0fd603183f484bf018412f426380c2098a12ec06104b90986030826082af017c0ab415180be05420a9c05f02a5055602f8154829f017c0a744d78da6135a26dc6d309b5136636984d889ab1b4c26a429581220a5222cc09308b11bf636786fc8e031b3c38044d38da6134a149c091052517e636885f88be31b442f845f38da217ca430c06721d1211e43a8846903321d440c47cd90ea1f323b4c8750ed120ee43a883a90bb221444047f7910a1fda3d9c8850f651df6442877c802b21b400a484b90da212a3c8c86d0f211d5e4368756906b21f48a247e390fa21723f0c7e30fc11eee3f187ba8f4b1f8c3d247838fc61e0a3b6c7e30ed920a641a8828903720d440d4811906a20423fdc8350ff51fc641a87f08f0320d43c0485790ce215a424c86710911fe643387f8907b219c41e46c591221b12428c89110a1210e44888428fab1f54432484f8faa213a419c7d51065207e3ea881e900f1f5440348319062218a426c831109920be430882e8f1721843c5432390fe0c8a392c87f0e491e3e43f878e8e2b223438a488391161c52440c8830e2921a644087148f8f222438a4727910e1c52362c8690d890c8e3e38322802b1c9c00a47258e4a00528cbc1dd05ca0dfa859c0612165435e089805f21ad445e0349116a32b1ba484a507d8b3e41f284cc6eb2131415e04c9056a0a70264829445d81361172058c095016102b604a80ac9fe701a47f9426980d209a222fc09b08bd118e04d846284e301a4138426d80d209b2135c06904d509be034826e85470264151440b80d6102a0afc06702bd0596033816482cf019c0b3408780ca021a055c095015502a604a80a8815f0254057416380ce058a0b0c06702c1020e03280829fcf025c7f3419d812e0672206c06b0819103e035840e881301ac20451938dd21c12815c3bd2055405e0249016a03b012c80e4fdf80d23f7a8c8c1e9218b019c862518f8bce00ca3dbc8670f6d43de07a90f6a31b019c0f4815ea317155c8c4c6eb0e091d7e03381e90ebd461e139830c8b4b168c2d290eaa30b170c38c441180d610428c1c1ed0b75460687287cea19f1a0416947d390621f4a3cdd0cf0f351fce3ea87f28edf21f43b7517f821e05a40a7517d805e0f928bdc1e901cd45e6114824ca2ef1004296517585f61a8a3a6c0650092020a064c74d019143ee022806521f545ce0249020a2e30124820514b808a410284ec10700ff008c00e807e8ebf057c00d909c8113012c044474b80ba032402e874b10da1d7c8a5814ea2df1704296516d88aa) (ReplayFast.packedGroup 6 0xcd435e833a8f5319343d452d788420fd296ac62304e14b4e1798320a5a30bcc1c652cf8fc220aa966c0f70916438a965c09905f2039a964c2fd04d11d5621884d10eaa01da95fc10f022635ca3aac755025d4af6056868707c9438e02f90e2a2af455c14752bb84460a3a957c05700654aa62f192a58de21b32110c2db04420a9c148529d8936182c1f8528f81ca034c135801d010549de0f7811b02cd49962869253894a103a4cac49f1329439e0ea90e702a94926328924386ea49061468364a47315342a983de93cb0b2c08180ac93c70e041b249cb9fd61c724d3c2551e6925de2e885f2927b210c41b491b8b361c62479c59b09d9232637687068f731b5c37f43e7898215fa0d8c08d011e246c4f288c911e649241f3885b0f061ee41b8837312ee24f41af8329024606c40fe88a186360eb23dcc3e70f7221621f3c3e7119223cc3888373114224f4341868124850f9e1f387b9a4921e0404688c911e6023c0da81fd10521ee492985cc8f7349243c0808d119223cc04781b7119223cc48d89e50ab64aec4d343e7a492272c1f389a70da61ee4450888293af41b40db47b987ce269c4e5871124922324479808f011a4aa44158783257606da1f3c91b13ca156c3dc89cb07ce19dc33989d713c6176c1eb85fe8f73272c92488a11106272c3dc809301221acc91c927691432324479891b13ca0dc41b988a112ee24f44f1835f24820c9c12389d6a493232494752399142023404886d113ae176c3008237048e0ae449e48a1919223cc48d89e51142022c1b8837312ee24f41af9249053a0ca4193838506d6014c11f8117006606742f3845b0cd5272e46488f30cde1a0c4eb86d12482164c4f188830d020dcc49e48c99376232442c9238919326ec337859d119249944e5808f012602343fd8829246a269c95784ed078e162c24249bb8b3a1c624aac6cb0bfd232693289cb0a66246c4f2808f012615542ad88c91376269c37084b10b4648d441288291032226428287210282052c1ba89550dda0d6c1a9529385f20e32948c5af08bd4996949859924ca163c9485293a526246c4f2928325394a4e2cc87190cde1a143419239127a275c42b92a50da21f1a941c55b24ad4996049808d0e3219bc3428683247224f44eb885b10b21e0c3fd928324ca121292fc67d0e3126561de840a87cf2654949925f127a0f9c1b9836f11e641844bb525f932a4a4c3fac6850e310f9e4ca929307ce497c09192bd13ae1fd495f89a68feb13b495788270f6e1fd295fc6790da2163c1e692c3257e136a95ec995255a4a4e2cd92bd134d48fe41d8854a0934b0c26d47f58cf20234048923e87cf497c1f392930fe91ff634186ae8feb497c1f3904909d60f1c049808d090a1fd43fe88510f064b241ea89d72482278c941893d0d021c62941c123011e023494152c9a4be0f9c2758055258f4ab41f05283a58e0dcc94152c7836e4a0a824c4eb24a90f9e92f8995134e412495e92ac87bb0f7400f83e6a58b0edc1ef52c18e0a1b1c300525f932a497c4d392bd25821c62961c81111054b064ca925f134e024c2c7808d0cde0f2424287f510a248e295fc54311914af62c392530b2a167441289cb11e620341e484b309b24aee09488c8a4bf166c92b89cb09de12bc25c92af1376209437085a31032497c28286c912362794384891b13ca23240a5835b12a9497e29e88c8a4af165c25d84ee9237495c438910f24be246c4eb52b98ce2490292bc82324a6214c92b52b7853a4ad60ca836aa567202c41c85f10d7e134a958c58f079e1212957c08f012612bc25d84b9139626ec2b8c5a30ae14ab63418718a55712ec279525f8d06497c43888232553494c38c52a7848e0cb2952c36f06e625dc47981950652072494fc39f06cd4a6617f86a2a4fb1bcc29844f1897213c292fd27d253e4a9492f929907ae13d292fc6d724bd4a962cd9299934e4a64939529f8dae265494f9072a5471f1c42b8654a5431b2c30085ff00ae0ee41ef529fa4fa14cc2a0853b134e26ec2cd9295897213ba93ed27d252a4a762c789a6a53721c4939491b8c82246a94ad27d252704ec947c59311e549f6091808f011a49f4388928f036e4a52947c77b24fa41949299254a4fb4a3c4e5812325261c642cd927ca5331514464529591e64a3c4e58123027649f64d388c90a8a49f2949d28f13961b3c047809324721a1442c8857127a20a43e38373246a4a4a947c6cf01260234947928d0d0648e434289d710b2215c49e87fb252a1f1a94bc29d06d54a562428373079e4a4e47992918276269a947c66f251b165438c528b8bb61992944c375250f06541b35285842e0ea2941c13b11e54a06408927f90f241ca93ec08f012648d4259927b904a49e640684d4a4ef19544f1527586ea0d9a939c6d720e549c62cc926f832a15fa936c3c70be149ae2ef85dd006549a64288868a4cf12ec2be5265879e269a8b0c31522c148d62c49234a4c7446c1ca5261842a083c073525f8a6641ca92ec1fd0b91496e11b925982760cb292bc719247319bc91c52558cde1c62929c08f0126161c2ca859b139648d44d3525186ea0e52927c29d0ccd49362c38718a4970c6c357524986e624f4923c29d06c9491611582a2a487278c4eb92418126024491b523f857208e448d523d90e6215291dc87320e548e604980910d06))) (q (ReplayFast.packedGroup 6 0x5c1ef543fa1fa4502a12c413004a005ca12943d89d20f7aa12c06b00ce50f42108fb11d221704a12543d9f763a542e0816f1de1272e37d89cb10dd50ee2198fcca8731bcc1ab540380d601a47aa94031ea5504ea09843708723f32a09cfc708763f2a113c22700d6504c71f54379016136aa09c06b00ca336666b84391c85089e11386c58842109c725422780ca3362112c227044a1b1266cd41319b150d620c8d50a867174c33885f2a8631764300542f8d961b1c2964d379a6e34a2a16c5d10be14ffe174915a8c5f1bbc9ff462b8c5e1b1c3154ee19d0205bc770542b9f2650a620d8f8ca84f1d6c0a7542582de3bb2a11c6d70e39508613a88a4a1cf0ccc17490e6a83f1c64a0ec025002e1a0c1f0541b81be0094a0b530f83b64c3aa0cc5970e31505e33e845ea82b3e2469e541380d6019466f841f19ad4db637384b126da135a90bc013000a485aa08c06b00ca18f41f58d5ea7f31a0c2ff53678cf24d9a866c06700ca4fe20a1c147028643327c4c421085a3e22a07c6ed06ba1c1aa06c421083e35b2a05c6870e313f6e3758fdaa813450439a82591069501e25884d2a80b1bb41ad93e29efb0ec47be540380d601a4032841d086e347aa00c27304ea34d2765c37506ad39a67348d1102de3b2a76bce7502de3b5a9ffc06b00ce12e429653fd9a8605c467353f9a7ee4fe4669806700ca4fee0b48ce6a7f3019c9fb80651a014fde9fb816f02ea382a9fbce1902d639529fac2630ec2055a7edc35f0e0d3b9e0b78ee69fa33f6c7e7860d1fa13f6e30786111fb54fce1bc907b27e30e4c9f7c7e1113534de1398d36a7db16640ca81c89dd70ccc7754e0f82de05d470753eb80d601a4213827d1ea533fe67e827b19fd3b3e13e82851d9d4fa615e8320a7cf166438c533b80d2019499d4e2f9c5e334413e8e1e9d0701ac03380651d0634f40b78ee29e2309e413a8f10a7cb091c19353e380d2019c1aa53e18bb218b29efc01d04d14f7639d87eb08420fbc0038076a7b719843318626a44b075c91253d985ba40ea391c72304b94f5e3658234a7ab07bc28a8160a7a7087c9e8c2eb04b9475602291d4a16b012c85a53cf894e102a76ecedd04f23b629e6c0d301a21a8a9e5c3b708b94f2684b8268a78f159c0c553c583b6044c0ab53c380be078c3a753c1873e0d929dfc3c50d994ef62bd9012a7770b8c13153b9823a14740b3534d83c2055a8eac0ff01051ebe049864d04461ebc8ea825c8f5f4d3414887af0faa1a4a9a6c309269a1a4a9dbd2630e014ed640687daa767154c2e253b18d9a4ebe251865d078a117a9d6d26127214eae3e388570c9d4ea642b8826a74f05841ab53a580ce058401380e6a74701a4135802901cd4e8643888390be1208641081b4a73f027c1b9937ca73b12e49cdc6f30d994e660238084a72f12f41f05395879a4e4e2e985f0a72316742e4538f83d64b2a9c2c37327094e3638b938b8396072402680aca71317642ff53878ff620fa962c6010bfe015c96253858cf6027c3e387f9090d4e0e3798526a70304dc196537f87a60f6c019537d837241b426c517d803645f29bdc67906de08e418382baa6f30de4979537780a202c29bacd1b1e6e106c79c53738d1618529b8c2551e854dbe3748706a3fb47f403c4f6d9cf23cbc1998f6ca6db20249b5c8150a094da62c8812926794d9e11c85f8a6cb048c26a53638136025c2cc85809b474d8c6d184671b394d8e23584711d294d8617188349b7f0f3c11c8dbea6531554994535f827e0ca29aec81109a54d6e2c79348a6b31a2438f535790ba24fe43887009277026c04c86770ce624ec8e1893ea65b025404c868726594d562ac84eca667025404c831b26654d4e04a80970b3e04ec0e65345812a025c9a25351824607328bbc6ef22ed4d3e2cd854d25294d36418874ea6971c543c181b6a69348ec39353478ba617ca9a2c59d042e072a9a1c72710e649ca9a0c4550ad14cfe25984d4a66b026c04b8597266941c63739070a67b12c429c84d4a677385c666827d1c394ce62c886e7029614e4094850520ba135299bc4550ca94cd625d8582a6671a1416953318f8e20f42f8532f90ae1942913c493244d4cb612382d4a4d349a4328488f911e1c7a397c72f11294cae39884d4a6531bac3845279a4f21c9a961d2c309a54c9e17b822f04d51386860814e838b04249928229222e1bc4178824d06421a0c2ec85ff07421c64366832906a613840e2901aa64b0bc498a532380a202b2990cb4707962cd298fc6b90d7e140a98ec6750d1621744499300a63708cc36653198d9a08cc1b5531781220b6c3a75315845209aa989c10907460c82988c61107e94c3e08990e2a61b024c24a8834a6170a147a1530985d207943f4530784ea087c11d5305809a4c0e08182bf01594c0636f871ea5ff042497ec1eb01cd4bee08481ed01cd4be6253840ea5ef00bc9548fe1027d4bd680086fca5e70dbc1ca52f18986147c1e086cca5b3019c96c52ef898249ba83bc59d0a9a12e483b52ed8ba617da975d2cb01ce025c1b552e9879e0f244c752e788d64b962338d82a5c74b6c1b051138d9e3f8c1b79112a5c3203442a4f799ef20fba96fcd8b02e635c2886d10d0ad54b7622e866ca5b71bac2aa8704a5b301ac29751698202362235ece9f1d421834738433b891a10848b483f4866b) (q (ReplayFast.packedGroup 6 0x358c6b488631ad5358e6b19412a4ff1bcc2908354a4370f3c63c509b8a32426a8d9c4370959455e3b08154a1ef03fc90d50bf84560932829c4bb0afd3ece366914f1f4b179401949cb8dae272a7bdc66108bd3dd611790529ed306ec7f34f63823642e2791c68506413bd6084821b06423b162ce87f49d2b07d41c64e37853a0b426fac2f104d537c616f80fd20293586043808501a6357600f84089aaf19dc2f84d498db217449d086fc9a6719dc801412d8c224f4201fc03f1a66106c2108427025a3ef2699c12d1f6534be2c484b309a5341638e8fed20e533de10f8e9499ab4b3c2b5481b8af606723c8c39d07191d5e20d8fbc8ea7132c36646c58d920d5a096c413283a1b1438c410f89fe054201fc03f025a043a32cc2af0cb21d143c893068cb30abc0504227a5e60c32096c12d082601aca0e81a199aa10b42198fca825b01ac8c29412821f00fc035810f1dee01ac21c8ef4821f196401f84390342089c0ba80f300721d4c08781d502591d4e03580671d3d19660d0803f044e019c0358e9b021e05d407980390826009400b8fcb08664fac7d6807507be1cdc26690be834300fc113817501e60334035806900ce005c0cf81a903421d4c7a98e9b1be23b140ea80a9054a196487982bf1e463da48a0821f05c6455a32cc06700d63a6c0348f531ef6196487b827922b61cd47d287a706c64aec7b44753844e067c01f8439035201ac6fa80cd002e02aa32cc06b05ba0ba41718f7506c63d8a0d2c6db0a06206c93f412f8e86028201fc06b00ca089c69e865900ca01ac01f8d5b267e04bc4e18e371abd04be0358065007e356c209854d263d00fe032806b0826009400b803f099a13441ef8d4c807f0194035806719da05b40918d57007e3304066801701560194035806719da05b42998123117622fc2cf9294807f0194035806719da043c01f8cf703b646cc0d2403f807e0194035806719da043c0348d1f01ba036c010819d033e04bc3a987570eb61d1490781511a9202d40ea83630142341469782a505524c4c6994d578a6601ac0339257133a16b4297465980ca01ac6ac865910c6356a0d2c03f034a04ba362c025002e166c1ef465980ca01ac6ac822700ce33b408786c5029605a40a48d050b8617046ae87190d0a123c034806b00ca347ca08865905ba0bac69986a51ac11966a0f806900d6019468f80dd00b6008c06487e90eea1e5ca018d2f0546196c32c8d571ac24f1c38d8cf706c63522a0fc0dd00d601940118091012634bc6ab865b05455046066806b00ca005c07880ad1981500e11182e321665044131533f8826156c98f46c58d8a166c032806b1ab2104c38c941d283635342338d56a63f51047d946c59176104c0358065004a005c1ef83c91a99089e36282271f6701ac0328fb31a9a35642158d5e9f6701947d98e3f1aa93ece20c841500ca35a278fc42b1ab13c6e0fe8e418b421722696c2dd1a5938fe20f94349c7b104c78d4d2d85c634b2433c33310cd336637785308d8b3364219842d0d8a01ac7e54cd98d8a089c0358cd59f5a10e47d94ccb8d064e22362c4270842106c7de822799aa089c2098025002e33641ef84e90d8a01942098025002e0f7c27480671996337c27f92390ab6270c71bc6451219336603580651c6e336471f423d843e08f271bccd508263c7a66ad31f0826009401080170b3a166c1ef8cd5027e38f266bc6db20e533560108017027e01ac0328cd519ae10c471b4cd5884a105c66a4e3d80d6019466d8e41083638f298fc2270b4217127e4c0f504f20b7441a90e30e6a000c03a4fb189fe24327a4cf491f5e10ec7d94f49886250ea778c41b084e10947df4d63884a10842138fd6844f104c1138d631f623d24210841b084a3f247788fb89f933ec47a48d631f9147ce111903a9f931094213841b08261c64a0e8fbe9e93089c6b18fb100d6019ca018f49086e3e4c74d832502e650847914f4980d6104c7e3842d1e923eba396c2e30e593eee13a91f29f63358c113841300d601947d88d5b1ab210a47a48d4c9f6301942098fb11ace10547a48d529f630194209841d082e3d246a84f4ba126443a7a4d41f1de3009400b84eb07bd3a5613993d89d2305c40ea820a9ac7089c7488e951de2104c6b1841500ca355478fc4e92881358e74a8e9100ca089c7788d68998b358c2388cc49e374ba41e589a09de3104c0328025002e107c20c943d1aa13a567488227082601ac0328025002e356474a842b287a3532776c589267d3a56748806500d6357a748c533044e01ac03480671d220f1c216843308363a542a6855b28563f247a98e9b0b823bd4079816f03aa234c45f86db0df621bc7f5872105d2456c13a83251e453a5620d842d078e01ac03480670042005ca158fc91ea63a6c2e0813f1dea0c940cf80f302de0754a1f8f229d23089c209806b004a005c748943d1f123e32748c2271f62170477685bd284a14cc748854d0ab613a445f871911a601ac74a8fad084e3ef274ac66f0db6108421c86fb10e221bc41c8815263e17c434188c29d2303cc209806b00d2019c0108017027e0c940cf94411d2a10847488f491de23c6a74ac0f300d2019c74a8f4b1e3e3bc60ea943e9ddb104c0358025002e50f477684211de13ec62098025002e3ec4210943d1f753ec60358025002e50f47d85441804a) (ReplayFast.packedGroup 6 0xe040c68161069d4d263679348842755cc0e481cd003a084c05655a583d60722ad1c09701320da2ad0c1912ae5481604b9204a59b024c966559f8dba1b6c5e2559d85de0a8aacdd57506ad56661b290570d99565e43490651fed56562ef86cca493175434592492601564e339867b177d564610983aaa7e34fc438f53a787024e9aac7c5a32845563625c855109d9562e31686292b13129c2044483886a120aac3c1f906cd55be146956eab0b168c38e54bb896e52eaac1c36506ce3dd40c68191274d4d4604e9350aa27278c1c09512904b206441255818d121aa2abfcafb0cf22aa2abec307224955ee1469470aaf30bc435455778de2179436655759eea0d92a63d4c7022e0daaab9c36b06ce0be415155718c7e2c92ab7c37506d155b680086faaad71b3c9a155698dde1b32ab3c6710cea2a92a95c6712a5555961c48364a10342041ca55638de23ecaab0c5970976557e02b805309e55576847818524e9556e1bc900caab30c1c80655578b1631aa85dc68b29f642ec98055558d061a9aa3fc68528fd49f693e8560aaa71a9caa8cf230d59553e344954d86061aaa97ac67125ea4e4aaa5c3cb29c95526a7d90bb2a71551e33c885caa8b4e4c9aed35d107d53362ce94ccaa8712ccaa0c4b1190554fe1b794b4aa7b0f3c961553b90761f6aa9cc68b0dbe1c72a9bc4b3258554d61e792b2aa6708e4801553186de220aa97c28d05a954b604f81b88153040405454c786d6531c0ce552b8cea2e02a94c4ff1b19549e1469236aa4b21343f654e1a9c220fa1aec9e307021bb41ae9512a8d7163c1b7946aaa47163c3e354898e2e5222a90c84310dd49460fe9250a207174436c9102aa3f1a241f48612a9ff1a24a7f512ba2561aba89bd1370d5d54763788354aa371f8489155198fb61da40c1551789824e0aa8ac10923be0c82961c6d32585544e7ba8350aa23204c3b68182aa1f0dd41b2550d8296204c3b6817caa171bbc2008526aa13080c8915507890a4e1c2fb55058abe1c12a81c485270e4e4aa6cc6d929b1540602780b0a9ff0c0c356546b879e19cc36988830e4e51ac3fd883b090a0aac7a453bf87864efaa7ec7c710ae53ea81ed4310c561ab481e90a6a9f71754345864ea9f34d6435354f790763d22a7ac38106cd53ce33b867b176d53c625784d4a9df3fec15c54ed813e220c3fd8484a9d7013c05554e98b262b92a73c379072953966ab94e3a0021c02a70c81109b5537e959893ea9bb128c35554db813a0b5aa6cc6330df9535e33b8d48a9ab1bbc31354d3877a534624f845ea99f111c025844ca99b06741b554cb86f22f72a64c1850ad9531e1c58364a98b1b5c36f8c9ca9870d940f8819ca983174c33894bfa05e17ca9d5c5d30ce24eaaa20d4410a5d52f6322863916bd52ee2d18568a9731b842d19006a96f038c1c6499b807e266a4aec03f12b952d61bc9484932f00fc4cb54b38d163242a58c185039552be2618032a25344a483952378ce248daa56c6e306f21c7aa55c6dd0df952a63778526a94f1364a52c811107d516ea2d86b30d6a1954a51d3a90add516e43492a320ca516aa41d483112952861a9949f83de046c0ce52e1a5c21352a4ec18506cd526e2ec86e90c4d52662d19338a92f00cc6b1c4c50d99218e6b18862a92b12cc91a9493a0ce134aa48c7e10725523e262815b24f952369598870a91704a437f5093a12641ca32bc5d50d16195aa44c55f0b89521e42b88970e3d52169318fe2a90721cc887548183ce039aa3fc31b0d5551f642e8871221d272e30789caa8f71b5c801547990e21beaa3bc2fb0d5951d601f88e4a8e700fc4c154718da251aaa37c2fb0d5151b612a9124a8d719c42e992a2a73f16449cf537d8b224df29c2c593270948a60359228830f07740c351b381ee46ca7bdc4a31ef535263198d48a7bb03dc9ee4edd820a021a767cecf1db94dc631d9370a7a303f4188530980c24c2219dc0f70675485624d92149e9319c49e84e378d0238da71fc4271c7d3bc67788f48a78f077c9e353958ce24e527e9c1e31fa54c4624d9310a5ff0bcc97f533989624ce22b8c4b70ae151a6172828ea8cf03ec445488981f22222443c493110d2206031888090ff00dc43f53558b364d52a2cc59928b1511e2cb94469ed3079c7b4481b83e6206aa32c1e902c14bb633892eca7ab046c9ea52d585fe4b52a31c37920f5450e0fc9142a5df1664977521182364842945c67f251524ee33d893aa0af197c82b54618cb60b14a2ad45528be02b2937c46108be0f0c937545f803a007c15180e508bd51763088722a8b71afc2b75459832a1602a2bc7172895515606880d3054600c422f54538952514617d80e6a89f1294286922ca89b0d8c1d547318e623fa2a25c5590b89512610b9390a88f06548295445845209a2a21c55b0e1151069c19190a87f153c276543d8ab250ee25d88f2a86b1ecc15b542b8c6e08e433c89768f430bc413742898c6e08e433c828912ee20e43d05425845209b290bc835001a0fba12fd21704bd50862ed867f0c01507e0b793fea83b03d43915413a18201daa08c39f25c5500e1d18ef4a7d70ec41f94723a42e1c8a9ddc22327754f461e792eca743166c277533f94c216344fc531f8212172a983c6f30de21032967c421034140f637885d90c4d358e6b1903ca5770dac15e904490c7)))) (q (q (ReplayFast.packedGroup 6 0x4294a9e95510b120f3c697880920ca5944af58ba8aaa3162cb64553d985232045d88c6d079e163cad74ea78dda541274cd5ed032a06340c2859d0e325844ad08161214a3a649ae8ea7292a1b446078b9718722f6c2c5845506de54c41e5837928b640343fd82a909093a9e36894951d4d4d762ce855f291217342dd821501ca12a4aa84ea78b1612dc2d1856b1052226475394632d762db2753c4b72c462f0a74cc6d11d32317c5d18c1b2bca163ca9888112ced3a662ce87191d32163c258935d1d4e2dbc51396032d421684a448b8d0c862c2a753d53d26b93a662e986d10b3a2e646088bdd14c2532c1b7814b1d32157c2e691931d4e5b3423a95e09d330f7474c55ed8b3a1c6482295ed06cd5b560c69586ada72a149b28bfeabd357a443453658b1212c4373814b2cb614140c288170392202c9b256d1ac5e0aeab67c6e10dc62fb288cd1190246135a1cbc5d30e3e224c44d883910a61f842fb9633054e0e5ab66c1fd041e4bcc94987d9037620e419682370bed5b2e3749504ad9331945f18a670b4612dcb2d55eb89661b44b6483cd2a6e134c1b788092bd63082b64cc0b2d923122a49c3cd292615aab64c36f2d59443637085a3096e443438e56c78abe1732b62c0d30b755b0e2c5858f18dd5afe1e696bead830f2cb5fc64326cd3a6662f8bdd187629845a283cb0296190c74c56bd98f630dca9ec36f2a795aee2b588292a622f0c60796238dce588c0a58a42ac27584c64155af86de56bab5cc4b3096e319ab5bc59f09dd5ab62d196acad6b0dbc183955aa7534ea47fb56b3a0b60eb2ab7c87110de214c7f592372ade423ab58c64f275215b2acbc58b2b2d5abe37786cd1f4b178c7d256ad896e220ca5c882906ea52742b556abaaee00ca765c8151fd612dc2d185050e42050476556a98b4655722c0c6d7032a16641b3836b06ea0a342c056a78dba5a22b52c4b9252a13cc2a796a380ae0f84018824cad431b840a5946322134424282569f89665576438886f10463facaae856aad3b153c277969b83764c62b36c671047259b2b44c5d30ce25a22b4cc6d72125538ea7185f28b0341cc438886f10a63fac91b908f08a216842c0536ba6d621ba2dbc1950b6e55cab4bc14b1ca9575e1b795d6accf19c4b3356958ce259b2b49d2ed08aa20dc832856cad23153c94a559b82c2308cb2583752b355a3e02b91b8ad1b30ac1b78bb2acf71b5c0ca8367208a0dd4196812320e621c4437880b1fd61354b3d908ea1db43b4822568ba47a48dab44c6412a655a1e1c6830105fa18aa2dbc1950062166497784c10b6e117c2c156858802111ab41c7b30fb1597e0ca965eab4f5684ad356818986178cab4567f879e53847a4567d89864aa2b26c6790ce22efaad3c9e307020d647ba964d0de6569ab3dc5a1095e49c2b3cc2372cb959de1e787f12c72136ab3ad31906d61b2c7ba8628a5c341141b5832d051a048c9705673a6561c02b38c641163159be11c9665acca1c02b36c6412ccd1fc636887f0acd719e43388b9eacd30a3415a56678df659968009346acc70d84194566186de4674979565b8dce596ab2fd0452cbb0d84193560dac1a4bb2b2dc14b2c455296a528f48ac47588c2b5535d9836583c1e784b126ba3d22b2cc13b06be0ca2b2bc35b2c7559561bc8392aca70dd4b255651896e168c2b5564f819220bc2d5564daaea0d42b25c6e1096e168c8868720ac93202c99e564788aa52eab22c3792971568601695a0ac871294315564182964db2b1fc5a1200d10f63218073087a4d9ab1ec551252958ee09d8328ac73048c88c50a58dda4292b1bc237064d4b8697096329cfb05ac73e563583d60d9aa43d4872c67174c3285319a63255cab18d02f272558be3dd8840ac5b0d6c193562b84aa0a22b14c105039d4cbe3e385d3265d589e12a8614ac4b1ecc15a5623904a1412b10cc2506de2eb2b0fc4a3277e1192b0ed3a90c9d46660359198ac3700c426554f789b252949c947698ed21f6a3f8d4f70e4d10f641f87f10879549e11c9606a92b11541e78d2f292a203c0c288572a4e0daab0cc59f027613d4196961780ae58568a783e0ac270f3cad756118ce653cab07cb7f04722caab06d065106d582e8b8844aac13480420854c18da25302b03c3cf1a5e5816a5285f8ac070f3caa255f586be57d2ad6c0312b5958069da84daaa6319d4a984fef9fde41caaffc3070e2a40343dd924186ea490415a55fd8986402aafdc11d02c557e6091832caa37546c38a55f789861b32afad045064d57ce438886f2be3214caf7cfeb249157b6193835b2bb957ae2d195e9a0ca15aaaf3c13904960cb2af2cc1b06de2e8aaf1d5bd00a20732af0cb9918d63044a65931cabbf0cf41b255dda526033c0f5938ca5270dac9498366abb71b7c62355d985561212aebc30727e55756114862caba7128422f504d87924132ae8c5d92b8d570637795c0ab9f0bfc13455cd88021132ae5c22b2b3957262ec8602ab8f1004a6a55c58d0650c2ae1c6830c0d5706200862cab7f0f24a9b5281a50234baadec1c9039a040405655bb89663fdaadcc01d00620f7aadbc5d9254956d6ada86390c762cd2adacc3f0c8a2d22ad9c307072556c619e9574ab5f12c496148b7807e22daa4ac589292956b601684cb2b2956ae5068a5914ba18ec85055a9812e00a4ab955a7a9ea) (q (ReplayFast.packedGroup 6 0x2f34526814b18413ed601f89289f5706542c14e6589760654ab980311cc93bbe89084489d97162c53c4e99ac1a3fda733c6df191939962ce94470b034a442c1450381a2033c1c64397876a1032128c5d30c9d050e0a1907702760cb4822818d032a094410b8e6484a3050c09d832d208a06540c690770b3a1c6473291730b02050c09d832d20ee41140c68195072e39940fe82512c2216742ac85030ab204ec194832d208a06540c2823720ee1b2436584bd2b060dd419e8e670e02538c437887b0ba61f8474c839525e61c4c5d8964b17513a666108d2d1851399e319863f0c82562c59e43978286167438c813b065a41140ca818d20ee39948b983970b034e84364961928ae426c2264397828604ec1289611065a16742ac83970a075a8c27943978ab241dc09d832d208a06340ca8e652cae0614ad084af0d92560c1ba838903fa1b442818397177e160464c4e658b3a073c027859d039e02b4b6285c8872f1b440fe8ef50d5a1a241cb8e651756162cb254e6586de565a696c6e11d9516062c59660872f320cb468bb318a21b841e583968a0730ac2c5959a84a304ec194825127421b24b0c909506c112d61518364887b04ecb3142518ab60d820a1c50304a2050c2ce95a724aa12d421e85811cca2dd46968b209ccb12cc2c48e649cc31684a244d2d8c82549a2c0cbf316b60f3c2c78641291a3f8a21ed5a70dae2e7c5f18c6d169610f43208fe32a66512435f8e60896b050c28186d7042e16740ca836706d6072c1ba945528b2168484942138b46084a128c5d30a06050cad385811a5a0944a4a84b484a352541284e658dba51248398e618b425572128c251042e174c2ce86dd2cda0f3c2c794e520e6173431f88711672202c2a984d309622d3a696d5a71a5a2e647308b6c9a5b569c6968e6116321b5cb364e618dba162c22a944920e61684438956f10465322696d5a717ba2d1436e966c8b0316040a146bd82963a12281c1430a061af4a798d2d0dae0f3c2c7967b25022ec2696cd2d0da20dbc2c793429a5b1b5c1e7858f2cf64a0461446bd8da259ac60b8b9f06de1af40ca843d26851af660b8b9f06de1b5c1b3837520e62d2c43d83072921140e0a186bd0a052fd62d094628e671b5c44994f88d7b1ccc2c086bd292a174c25ac3cf096a539235ec36f0ce21b442c786bc8e67160439994950dae59b45954733a92a2dfa281c1430ba619c42ce85030b021ccc36b845520e621c4437887b10a63fac3f092370c9e0a3434483650d5a0dd4181908f1e360e62399cb990dae59b45a2450396f61b5cb368b26896b190458544ab8aa65a12230c6f10c5110f62c58c6c84a31b5cb368b1a842712dc82a41438426584496d85b708c2050c5df8c990966140c2db96c32d79050e230949504264b6c73085b718a211841e789cf13a627445d996c30e66085cb0895a90b3a51242e685070a1e16ccb6a95a714f24c645fa905b0dc644141ba838306c62d7497582390c8610f403980e92cfe551495984ab024604ac36184b50f96487419b833901fe34b412881429cc3084c96d85b72d8611843998c3b842e16745ffc5530b991cce2db9611292a1b44b4686bd8e4e2034b3b446184264b6cb0895a12b522e8463d85b718de1154b61859d0d7a085ca2485cd0a1a16cc2a9913108c229a41ee8c4307963eac7778e931f6a10840b48d4f273238e235ec5b718de11542e986d118320dbc35e8c4307961f1c951883d0ff2576497646bd8b6e31bc22a85d3135e1b442ce855327564a8c344868b051a173463c83650b8a085410784010c5616cc07382672d0d16de2d692ee8a0716dc64c84b30b12085c2ce94490b9a1684283850f0aa64c6462e818529250d762d085ca84271674b08835d0a06085c35e82132d861ccc6478c9909620f3c2d184d3101241942b5818529ea5b4a399d6c3292a0f3c5d98c830962134c407883d1e9208e45ae42138d7a58441ae8503042e56a42ce819506ce55cc1b5821329ea072c1c1801d0046048ca2a94590b061684257858f09aa30ec4048c8f17fe2a1440a86e120a91af6b08835d0a06319c63d86bd030a0654b618c6f2d72168c22a8ff7104e215c91b828d13c62f94b2d8a688d7b2e8463382170b3a41141b3957306d6084ca7a81cb070a00740188be523a651541f28a6902962d3411c8e611cce119c73245038a061af4b6187332d725254b5e8bbe8e675a34b0946bd8a06065482283670d7a4a4c1938341263212bc74c8733177d3a660ca86bd2526140c0ca836706d60be4ab98023003a4114ad4832706824c64257858f187716740ca95bd02460a3426a92e1101e1a2442b923708a251642d7926103964c0c35647338b1e5af235ec59d01c616c493794588a071b446338ba118320dbc28196c32d5a31ba281cc7b18ce1b840ca836706d60dd414694870d121a2c63c859d06ce411419387192bba0d04b3a435d9d320d742ce87192bea49dc0ca8185042e58441af83ad06520c9c1d486a5214e048c11b8375289241ac38390190b42494c36a86bd0a061624259927b0ad5140eaa885031872162c1e596928a0712dc28188950e41140e41d881925da4d1c2818419264218dc61f46bd8d7a0f3c3998c8117e6590453b47338e664bb235ecc5f17ba29846358c3b02960fac35e4e999d3257b40ca818d030a167438c961126ba) (ReplayFast.packedGroup 6 0x34480f577981c2057abbbc6e90dd609bc0708164aeeb07a40e4568582365a12bb9c16502c6033c00d8082aee3127c1de8410aedf45e4bb6c35900a60ca2427c60d27a61e744278646aed748cc1f89769801a004c81d5767876e574ab96c67f2e595d9608a8162aec70bfc137576183ea0592bafc5af0b895d762a2975b8b224d22bacc7e107315d5e2d0944b8b36512abaac5910252136aba9c5d92c825712ba8c5e3080a18b2b39c4b10a6e59ca38ec6d90d161c72ba7c6cb0afe160c1e295d2aa23544426d574d89421172a73c37129cd5d2e09d9256a263289489857498bc218a2ba3cfe109d95376a6e86970cc95d164248896ae871314296574186b20ca2b9fc359064d5cf618d83aaa6af1b3c2c9837126ad5cee02b8ceea65f1b44997570f8a6e5c3c939573980ce0d9c08d8032a83b18443068f94a0f70b74a0e472f8dc61cbc83d57378cee327a8a8c05d22a15cd684b826cac131044b048031068a09b2b99c49307660fba40dc11b10351d5601c8754ae63076c0a851b183c646c2b97c17502de3822b96c5db0ccd414e2cb9052ae5703d403c57298e7601dab93c5e1249d3b9eb9283569d0f3a1c7738d44ae4b0dd4b4c5723a9ae230ab90c6891a09272e30889caae3f01ac0348f3909fe3d02b8ec16b02d23422b8dc06900ce1b1c1aa5719927a185ab8bc0f501e60e62729c06900ce01946718e771ca60a0c0ba8e5f064a381a995c4b126561beab8ac4ff1ef15c4e338883910a625dcb198237051a0b42b88c6cd09be0cb2b87c8711016501ab86c3652e170a34b1957098de20d5ab83c6f127c55c161ba9246a8b31764035806928b1493e340924eae07188ca7c53d185c24f427e0c5a11f813c3e33e8f0e84a319c41284fab8b323eaab19c6712c654e4e3389392a7f716549fd42418d0e0902b80c11528c94bde01892f68cb303ac32c540980c25022873c06121cd437e02f90dea43f075c90f56ff885a00f403b53dd8f321cec03a800504b93de60b793dd084240dc436801100063de2987c08f261d551e368954686331b4442e431386320c4c07356fd8b161c9ab7dc055209604fab7cc8390bf15bde36d853f0df541362c7904cadeb01541ef56f3846e17e2931d2630df944de17a92fa9c6344dc3534d439c62350c0b58e84abb3278c1c082bd07553bc67788d532bb235aab78c15b06a95bbe1a086ccaddb1a7435656eb8d920482b74c0ff01595b9e2ee83d50bfd5b962c5858f18215326a648606aa6f1624a9b56e398121a2c60556e182ea05a46724e678dae399ab6fc6210d995b7610b921cadb712cc26c56d98b42171ab6bc6f10c5909062ef82410c015b4e2ef8e1aad9f00cc0c88366abef1bccafb56cd9e5235ac13a8f5cad930d9c0f59292ad8b1a64b5686aaa7f716b41f353f7a7ee34049fd8cd29ecb0f5425e84f29e1f1a543334de19c221ab26b1c6ef1ac533be04d8cee9b83064409981cc855f0abc7b28de105563c4a157cdc1054e0abc6ec4dc19b820aa478756bd8196035c19056bb819a0374190527b8c5649ec81556b989824e6a708c0e51c215ab617782f50ccd5a860258084ad270dd47f8568583de0582b3dc34106cd431e07090c6acef4f348f0567580ae17fa70dc6830c013846069832099df0edc0194cdb99de386c66d816f1c21396e0a880091069341e18d82d699df341c67781751cb5341e0b4816b1a0d3f0624a8fc0acb70f0c22e565186aa0d440fa8160ac834e6cafed4952bf956ce1b795b2ac47350c7b882791e7d586606796c49ccf1b84733561385fa09aab06c3010d4557d6252840aabdb13fc98755eba79a1ab2af2c6cf26ad478e34191e2abc344ec1a755dd8d06091c30355d98832356aad7c4c502415506b5c954118dd56a601f8d311209569e34189baab4318ec5c85583ab06402aacdc683048e50c2ac1c13306513c4633d82ba9a6334c46878f111e0955be1838286a81b0d547ecc11d0d993f3e7e7940d1fb1554620f84391a79551630085dd0bbe0cb4937c1330065145e28b850b0d9934c69378d30aa7b1a8c356553399e213fc6af5527807e2412a7cc2ff04d53fbe36b8fee8f5f0bac3d74d058dae34127e4c0611f9153ce274832ca9930f7c2ee860097972f343458bcaa4df09fc1398d1a98bf317c9374f739a8e3dcc13c8f42a92b1bcc6b154938b3e3f84019813509dd34c67978f111a61524602a91faa91b046436654838dae5b3aa2cc6e90c594d6e9ad8f2f04fa34c2a2bc97f28ab240431d8974a6bb1c642cc845c814f029c0e5535b84f60a1468d53478d9e14dc9ad5343a906508a8eec38323b94b8634089baa1db43b41934535a5c24d0c2a1853514894b866078c010a7a290a937d2e11831317e937853724de15145224a6b98be14dc2a28a6aa687290429c8c02a6071b5c97a52eb894a1132948d2910a6e1514538526f981e14fc5214c5f94c214fc62f51e7a4de479c2a1853918954b866118539149d4a8e95185410a8a2882951cb890a8e288a620cc410a82151452d4c419882151c5334a5f8a82151c52f4a25a54614dc2a28a24a5472e5c29f8a22a523319429f8a66a5030f34b18527b8dde18a2937cc6714d214f462151e794ba14d453951d3a48a0d92898cba1175614e451748258dce12dc22a858b0b46084c4128568a12714b48f38526a0d71134a67901ea0ab))) (q (q (ReplayFast.packedGroup 6 0x15ce6c4830f1b0a0744c2d8d7303b6077c6b88d8d0a4215dc2b9977102ca4a942f0974eb0b715ec6c681e31ae2615e7b18d7e90cf362430482dd23fa21f403683030e8e1234248848f1b0a36446c6806b30a635d408590271b02219c6b881f70a42615c81551fd8002002c8fe58538c1207b4252806b0c4635e46c782dd04f621f434e80e71b120414657843930b2614c6c358598126122c3a35857880218649dc8161023a4a92c29c6190c3e07b4366857721354f462208082a7734ee4905515b9ae24b7c8ad5215a31a35fa6f8c30f1b1d212e9938d7a8fcb09fc6bb430f891a018c20f98530fca4f44142827b050232bc6bf8d791aee45cc86c8d751b02075c187929d001a37c2187d8530fca4f441408d77050a32bc6bf91731aea09ec6bc90d91b02075c07e82e1061e0a9424680630fda43d441887e9242a02443258f751af51f963f2828504f60a046578d7f1af235dc8b990d91aea0e446c047e58c16107c07e848d10961f941f858558fca0fd2425c0fd083e12344259133900212b2425c3b11b06004c00382e101fa614c18682a50c16107c24687390f2e212c03c825d0c8e32bc6bc85ed009645e46bb82a71af63dd432592150fc644cac29c41f01fa12348f487c4b0a307d40b285111b16108c6c74d0d9a1a5832c27c48d1b1146360e8984f1aea463408d81651ae60774a088d80b09f074c9088d72b09b363c13b91711aed612e20498498a42611e38d8d8ca2df45bc2985845b08a354c2108fb8b08b105420d8d66b0870c9c1948053027d610633d8a28b07f0a1413f8f28b07b144c28486ccb077146428f9096b0733b94c1bcd0102e63952702c17302f205ec702510ba8d2442c9e245258a4a1b32c1ac15d30671bcc2954ee19dc234ea71dd2e71c753916c198e4508e23622c19c4793063119c6c3480382de05521bbc0fb00be05c421a84ad10021ffc40190e5106a1e2c86b83771d2160be25397030c4600c4208582d83aa13f40aa582b891a10742565829803e102aba4c05707c947b6175827d0e8d3dce07b91ec9e3332343208b529e071ba4775c6952e91343e6878f191e8609d46a34d0f9dd609f413b8d0e9dd73c141418d1a9d9f1e84bbe8f0e9c5f0dac0f883649c534d6c7b94cff9d9e33fc6844e1f8cf6217268bc27704fa345a68cce1f19f73464764827d19f5387e72e8eeb1db13466141827719f934563668d0d8cbe0daa667ce2f199e337c13c8e28999f387c13d8cce9a17345468c8f031a16345468c8f031a19609ec138adb0a862b3ac13c53d0a722b3268ccd1505020a0c13b8d189a1709ec68558258cf60ae2b62c67d2d89607e33e87190d4e607c38286eb0d2e165478585bab03f19f4c0f41ad835a4deaaedc6e12bb5608e1b78371153960860f98366b03f16f438c581d884210546aa581b820e021aacbc6732b2d606625c9568b02f1b3c80653478f6e0ada4d6c6db268d26a604c89ad1e1e26a2c0ac4b10a6e1352c09c4b302521352c08c6831235603e2ac85ccb01b154c208495587ae25549aa543f87ae50fac05c5592741587622a86732c3a15a270fc27d050a387ac04c35f26dd4eae36893aab00f19f43514487813e121a76fcedf02de39fa0d0c427034148162ce92049e0709f414282831e0515ae25b856ab00b35dc2f78d82b00716542c158018346081abffc4e907c55ff687a83f0910322048b3d167278d5feebdc844aaff319cc2c9885caadb18fc36d956d27250afe15f82f306d607c407357f7afee0a641b257f78066066c1b3544da89a0b4a8e1c0990136470abfac29d1c6e5fce16a810301555fc6193832900a65f32bf7c5c52fdb1c5c35357eb879e4e4abf4c1050e99400680085f4afcf154cbf2c5ad0b895f8e1cf9142a70f19dc24393870bf15f860ca94f4afbf0a744f157dd8ba24cc2bedc0f72dfd5f66115973aac6319c4b1857d78dba498abeac4a70d4d5f4e253844cafa33ccc35357cf8a8a29b2b58c69d0d51528eb588455200a1afca5156b18ce611542c596b0af9b0a74150824cac4f1b94b1357cbaec61e8435457c99e863a241998f86af8f08e4a1957c58a1a40aabe1c3c30aee1192be0d48d006546ee00e91baaf7f013405857bd85fa0cf49e457bb846e400aac3c6870c0144dea4a80329e6712a489b4f158792163c33b863f29bd3c2e0f995869a6f1304b2d4d159e1634dc68a4f0b9e1609e413a8f149e173c2c13f8f32af730f942ac83e09a530a041398d28af6f5e4413f830aa2131b848848720ae8f16542ce819cadd3167cba34045808a5ba2bdad34f0b361534bd9c05509d95ec625b93409e1f178478757af8b3e13caa1fc4b9287d5eb634a92209f073e0c3078f34af573234541853918f15ea61748260a8bb126ca2e57a781d601e2bd2c3cb1aad5e8e369859110b95e8600f8082af2300ecbc8579f850a01eabcec03b00ed4ff69fe817b02de3a12bcdc11303115e66250857b2795390e72584211c855e5e25093caaf2b158c0ce579387760f82185d13f06155e4613f8074af1f00dc03b578d88a215f2bc5c09f145d5e1600d9784af1300bc00d867f07c15cbe8b18364adc307dc0b24cd1ae5e5b8466857878f862222bc2c02f07c1436e6c08d711af2436c6bd578382d235fa858c09105b60a9c85857819e720ccc7c1577f8d0e17fabbec22f05ee09a2bbdd4450092) (ReplayFast.packedGroup 6 0x362a021cd8f020a021c8b98d89088635dc0218d848bdf363c08285ef010e3624221988b1b0917be6bc85ef0ebe0e8c1d0901c8ebf17bc1988d8b00ca363c43e8f331b1a0bd40829063054a3624c458d85094e020497f98b522f635ec6c081e71ae2088c6b984fb221517be6c580651b1e21f47998d8d05ea1d7c6b884fb0bde418c1528d8931163614253808125fe62d46bd8d8103ce088c199910b1ae540761a781e92042006c89d40438086621480e53df9afe0bf419e93df20413f4e209843308160ed46c14081894e04140328099271e0bec6c080e722f60ba40f681e71ae236346b98333257e02043b190bd31ae087c12d82771b1d02069e28fd309ee362c2218081003e56228cdc87d0c1e18346c2919b1b21635e8b98d76b1571824c51cd8905ee35ec04882f11afa0bfc6c8805f05b2039407080fd09221d443a487d50ee21a4c326871b1b0e36342dd85630af635cc95f818ab097364424880fd0c120b6407284f70802612c6b8805f03c2627c6bc82f71af64c5c41886930c9a1c6c6c38d8d0b5a404ac4fc1e100be0ccc9fa87e921d61e5c0078262a7eb002400593f4b0971014c25472b89ee182420984011b0a018c39553b99b22126c24e84971b0a36346c38f0f0b5a40fa3d7c4970f5d3eee0ea81d7067735c41a48d80861b02443118d8500c6363c07480d3019e0344065833b195e0414c5a8d891aea35f424682db054e0a04857830d03b21f146c688073146627a19dc6231b0a363c074803b084e0a0c03c87350e7a0cec3e18d7d05b6191e153830c8677362419d848d092236143118d90867704246ba8d8901d2033c3ad90d30076182404886471b0a108419d8865311a13dc008873b0f163eec06182e505ce36046c8861b0c4246cc6b8816f09fe053c6c6833122860e3c10551b386923f640b34fbb80ba223441a8d7103a6075c6b98d81069249da323c1091aea362407480d30076017404886231b22363c1738439111a20d4c468d7103b2631430482370e7a1cfc42688071b1e0a0c21c8647236660149168d8a8f0f041c657803b1b1203a406780c70916123424784911b0e36146c68d91077a1484ac4977108264ee43118331315635e412d878700f13a460838caf021235d46c480e901a23eec6bc8e9131ae09aa748c0e9020e32bc6c481091aea3eec6bc80d131b23614748826ab1b304246ba8107195e05bc6c480e9084247acbce4e9181d2041c6578d89021235d47dd8d79046200c40b781d500ba034c2058411307a104c27b8d8b2f3a1cd439d87390eb61e2cc5881551d223604198838f0a05635e245848d091e361c6c28d8d30765dc27ddc09102de075417182751f7622349ff8331091e12446bf8d811b1a3644c6ac39d2285634e0b798d182be35c2c67c2db054e0a3ac4ac4f709fe625290cc1e303be07646b88d73243235d2c66c2fd005a633436694950dde09c2c66c02d05fa186cc3a8270b197434cc3a8ff31fbe361430498c9b1660fd2c63c30303fa62f408558c58a423632c61c1f90cc26306c0185bab17f35fc86c8d76b17b0414083844331771abc38b85ccb17318346c758b7b03635f272dc8010ffe439472d58b580ca041c073481ba43a206ac59c4211b1162c604882e50fd162be05c80c5091a122c24784911b0a361c6c68d9101365dc479998531af962b605c80c522d20424246848b091e12446be8d851b0e36346c898532ee162ae13a98a99afe0d0c6bc52afa29e4abac53cd7f314b0d0c6b8529d87e24a74304860f1b2235e403f94f8b14707440ea81d31ae235cc288811b02c162860fb8160b13f60ac6c5589d882a360c02584130109626e1f898998c1e363ac4bc10522d232bcc40827f00766232c4ac1671ae1624e2488d90b12308a419658899af635dc6be82cf054e624a301c01d006208c4c44822f1af608dc0698105020e35f416782a7312211046c78603300a624e1408b0cb12300c4204983b0b956226221983d0812034c0415529a04e54a2c3fc1eb1de917be1d18d7e80870ec4c40848d10fa62242f795250c1e35e417f804307de61fc2519830b0ff0414032917b01ce35c40f69528808717bc021846730fe361ac47c283050232bcc458d7cb0ff1fbc39f87ed109a6204c468caf3112622c2518d7d30fe191ac46c0f700f161fe3058d910c1e35e417f80690fde1cfc87a887d091a018c07e922330fe32bc08280e703a207ac3f482df1b015496a9283f0b11735fcc4482f507463bd4b1ac1e72c6962266c8830f1afa621e8b8832cb10b04141f48533310a111c043588580964082c41c0fd09596206210841d082a32bc80ecd8b203a360ac3fc6090126361c0488d7b061e3644c3ec2fb094661ee33086a2a30f0a9c8c35879868635faa92d5250c8d61de15e832cb0eb0cf46bf4089888202228f9c09123e561ce13d8d8eb0e3184424d90f50f2e0fc4009812cb0df03f4175827908425172c36c0f903b2618ac35c87d204d61a61b18d7b0e5a1e743ea86930c9619346c398678af640fa8e2c60d04f61cb43ce87d5238a19342b98d86a38b4714c32c4911b11618e306827b2e9e6186048808f30bf35ecc2ec3631ae5616e3258692ae9f0b74030903b0e9e42bc10e822310620a946bd869306c6192cab951ed8c1a47f48f645739b120c3c6c290132e9e15cc6c0574f83ca07746c6857b1ae5)) (q (ReplayFast.packedGroup 6 0x7440fa81f103f235c495f810f1b1907ee0f581f503e235d48788d7080ff01fcc3c90ee80ff07ec1868d9100fe033c6c790d71b0a182c8e250d7a1de0c346b8805f01c2624413583770de218746be8d7f1b220b840218d7501f201fc0e8833d1b021b3444487bd2462361c38d8d8d0aee404a6aed8751b0107ee1868d911ae232bcc7081fb1ab9108e21d8d8e861b35c403f80cf01c20c34135826908465c0c30483311b0a4714657816f1aea35fc0f381ed03d64afc6c68d8121ae46c28e2cd8f203e021c024804b0826360cc0283b11b121234a92430d819e007480f830d03f635c286bc75d0eca43843f790d7043a08a41178d771af651a415282a7262635f286bc26b2e0618246c28d8f0932109cbdb4d5d9aea07ac6c081ed1b1a01fc186842320390c366ba81eb03ce08bc1b641fb995e01fc079816f1aba364421182291aee00ec03a87350eb607ec0e881f1061a4afc0a84d5d995e05bc07981d130ca54a46ae8001000600ec86f8d7705c207ec8e28d7c9abb05bc03f952901e607446ae8075001213826aed8e100ba01fc0e880f32a5245148568d7305da07c46c040b781c6033c2218d5d010501fe03f8d71019e038405b8caf203e0074c3c8268816f01fc6b880e11afe63a41a1944480ff038486b833100fe32bc05b98e102de01cc6c88d7531d2079c0f68229262a4afc6c697030c1236148d884ff09321d943f783f4a1af033c0708269003a08a480f98e9195d01fe03f80cf04ca05046c783771afa0a048d28d7680ff033c070807f04d502de6c78caf03a20384c738283050a36346bb8d7f1afa511498a8343067a0cc41a28d711b0202dc6ba81e7262635cc95f82bd21ae3c3c3ae8771278e062c38d8d870ac6587c6c8442381c209ac6c797031b0a09a4198860903a2033c21193eb195e109cc738d8d093261e46b884ff2f6e40e40aa58e783ee07e40f68d71016e35d29f5cd8f203e42d402495c9300a2852211d7031b0a03841358d8f1b16108c13483310c12033cc7598e71b1a07dc0f68d711aea02dc27e982d203e1d9402587ef27d6360ac73d7031b0a0384134849909f2639c508815d1ae163ae6c581f503f235c42978d8d09f62842c74cd770506363ac73c4fb03a2038413582692e0618241988d851b1e055421187650fde5edac72cd8b25be05ec0f48d74b1c363840b78d7103ea36040fb9846b1c7166c27958e19aea07ac6c081ed308d5ede27f83f4aa530cc4877c0e1312209a20fdcd8f016f32bc07980e1016e364487797b7050635dca2293252a520cc43048d85084e07ec6c681f31ae643a43b290370fde1cec03b800710ca3622bdbd0ef016e364465780f31b02074407180e100ba5edc19890a71aee00ecbb182692efa01d430486210c4608746bd87350e72425c6c282e531621e9c91384991b0e3634be198df8c960a52bdbc0b71b2232bc07981d101c65edc6bb803b228a01d46b9873503e61d6c6c6880309ee13fc27d8d851b16188c916977131bb360c6c384671b115ede05b8d91195e03cca948d85084e07ec03d8d8d0e6a07cc3ad90f1a1d235ca877c0b71b2232bc0798d8103a203846be82df07220a14bdb833121e243babdbccaf050a36041c882df01e651146bb803b2f6e0a941538d7b045e3fcc7ef82a31b0a182433092271b0d02de65780f31b0202dc6b981f3308d223644698dbaefa02446bd552981c2188c98a41fb81e613fc24c8f791b1102de05b81d1195e023c0fd8d850c16126c213872931b60a0c1148d7683f707f40a0818503f6023c05b80e30d1232bcc6e8031046208a4117983b1aee10441418625111a425c24b95291b0d637605b8caf30ca636e089808f03a203843a540b781c6033c07080db195e02dc17382ed05c235ec6c08d7d045e4e3c0fa81f11aea35c46b9816f238a35dc01d8283228a63661988268a38b0e2c853519b80d621f407392cb05fa0bcc6bd8d791afa0244111919b01ea47149ec58d78912362421c80f70959623e07b9150aa5315dc96e97c29d23407c657430d845e35ec1148d770052008c7488623061a54a46c24e91845e35ec1148d7709ee00c401480233112361427f84fd1b1a362c8138e910b82042ac45c22f1af608a46bb84f7006200a401182e71b2262148138d8d09fe36143119889894e1042c42c2e71b220b6c6be830d1d21097e213827d0c1e097a9efd77d1af54a762508d8c86ef041c178826b06ee407a89dd82b100e1d921bbc6f11ae2010c6ba8fbb1b1e007c024804b300a57246bf833d1b02360c6c78d890856010c6ba80fb00be041c178808706ee110c6c2848d07624a743f590f5105e62c46bd8e4527b6574c2318d8d0ac613fc2d543779b1235d46c7887d00d2362c22381710c460ffc4628d9101ce172c24881f306ee35ca885d88d050635dc6bf8343214d1d7e084917a8087442c3af80431b09442e3af8d851b1e45cc6bb988f1b11213ec238d908ebf020403281050ebe36340f6887d094a039c17f915f0d591d7e427875ea03b1c6c6c8484f81026244b81475f9b2202049ef85ef8e363602040cd791b1e04140408d910ebe35f48b88087203e35dc209804b04ee17ba3afc75f1b0a363c13d8105010e45cc20984411aee17bec02884e810335e46c781050bde35f43af8d850102021c8b98441300a570cc44475f9b1e09ec021c043310a) (ReplayFast.packedGroup 6 0x3d8c19f90b91ae6059408684f70a2a36142108e951b0e459cb994e95a17200bc19f82d9238a35f41ce8e94b05b128c32e845ea38b0b8416d91c51b2145268a49882b00b078c0ef81e51ae235ccc2b8d80af8b01fc0b057a182c235c2a68c1d92259450630682eb04fa09743ce880731ad212e3268d7a805300b403f98d109220964304803100be212c0148d79045e35ec04882e70e9e20c4349864b0c9a53446c340299096096410e8029004601fc17597a10122024c6bd8d8705de08ac24f8d77316a039c657810904ea35d412e816f21aa1cd48a057a185d6017c2488259043a01fc3f4879704c60ccc6bf8d8105e61e42425c0290046078c0ea81e11b1a35d46c084a525fd05060f0873900be0964c588d7b0e6a434c0a08009002220d417482df1af235f44258caf264e182431188651b09212e11783772ef9200e0f0805f04b205bcb9597a10e6a1ce4869875b1006053c27b800900225c0c6c8982f1b0a123443298b10c12212abd0c2592e63020403b572b83c2017c12c8001000e000c01d814f1aee1d9487293250fde18244328d850c463644b81c49105da1fa2b0fc2792e5554a66c295290c16363aa94cd850762123420983f121ea2004a33541f9b0636141d8848d00c6026c209825900fe1284a0f8d912a5235d42258065020e62d48af916305e635e46bd8d810c22075cbfe98b0aa53010c2e08448a83f128403f82f5316a112aa09c25927d660ac6c253eb88264c3ca338d8ca61f0ef42099883092236449d790130aee4afc9059888a57f147c366520f894e01fc17a887d316920be16e80f903aa087c12e8799217a20bc9078d8d091e4f0c8f980931af6361c330902b207e13dc2b185aaa41f5f14a278252a2af0c04878c07f0f2133de079888582f601da2dcc091054e42ba05bc0b7077a0ed4c6e40b7894a010c6ba95f5081213dc28685211b1635c405b8d790c4636446c7887d03f63624087c491021d07ee03f82d905c216e2087c1d500be096421a8e5b095902de6c781fb1b1212940218d7500fe21f405b810f05b20b742dcd8b51af9043eafa8609094a102427b85211ae207540878d8104b247cc987985e83f7362425284090a3257d4248920b1b21043e19991572f5102de13b827b1aee405c6be407f816e32bc03f84132a5102de03f8d89010310e46c7407f9b1201fc2478d8d021e36142458d87077a12446c894d320261a542dc988880ff362412c81d103f602046ba90f1195e02dc6c081f503e207e46b892bf1b1a01fc67b8d8b09f60544442876499ef43c4657810f1b0a110ca94407fa41e362412c810f1b0a01fc6bc81d1019e05c46c584430e9a606c6bb8cf71af902de6c4825903f643c4657920f010235d403f8d7900c2074417480b71ae207dc8968d8c816f01fc6bc80611b12096490781d105d21fa43cb810f1b0a0cccc4f826309ee003c05b90df262705c46c5520f9b1209640878d8500fe35e40718093011e02f46c38d73077a07bc0f881f31ae236046c6989f09ee13ec20484431b1543c60408d751b12096403f8d7921e2023c00080091ae607bc0f88d711b0205bca09920ea1e302046ba8d8904b207ec03f8d7903a2363c13e90f10e8e36341748d81283e01ec39f8885900e519a040cd8904b207ec03f8d7903a202040f381eb195e35cc6c0808f05d21d1c186c27d1b1d096607b80fb061907ee304810f1b0a01fc6bc80e301c207ec65782590882363c6c1860d1b2222140878d8500fe35e403081d11c8a5dc427b9313019220bc80985630b7216ac6c65313821e36141de807f1af20b8c8e2cf7b1af544ee11582bd054509660878d8501c6033cbd0840a83f718240878d851b12038c0fd913b081626541da8253a5ce361a0fdc07f1af20ba412c82531b02507ca9281faa277182403f8d792276362cc728d8f04fa4fac0009312a277043c6c2807f1af2074407180e1087e363c6c1827d23da00f46c89151110b02440498d7b30f6361a087cd8900fe35e403081d1021e35c40fa81ef03ee07a46c08d731b1a35d4174808f01f62214657842122592216a948d89021e35c40f78d73011e074403f8d7900c207a46ba80fb03ea360417481f71b1a104c896410f9b12123403f8d7900c207440878d8b110a35d407d913b09fe36340fc81f31b0235cc95f82e90666023c3f490df21ea05bc65795292347104c2228d8f2346360a89dcd89110a35d407d848d00fe35e403081d1019e3de4657913b1b0207c46b9808f238a587c3f490f507ea104c043561fa38a36244428d75091a03ec03f8d7905ba35f4b0f841330a9587e6c488851aea123407d8f79303632ba8e2c07f313235e289dcd89110a35d424680fb00fe35e41749899313d22166c4848d00fe35e404081e703da07ac6578d731b1a360407b84ff1109043e6c4848d00fe35e427e810f1aea02040f381eb195e35cc6c080f71109043e6c480fb227605c403f8d79305a043c8e25529819e021aa92d0c100f5507e0f581f51aea05bc6b853eb80fe35e413e90f11b1a10ec03d87350e721d6c9848d8103ea07c46b88d7309f64afcb985313b1ca01fc6bc806103a242b40478d7303de07c498951ed84fa0bac8f650f180fe35e40e881f703f207b46b890f11b014c4e8ad8d80a38b0ccc6c050f1a83e35d2877c7170d5d435e07c80f5061b35d40218cae821f))))) (q (q (q (ReplayFast.packedGroup 6 0x51a412d8307232d04b6060810d005e046c08e8d73011e15cc3df812d1b220bd417f8d7d1af2435c030836d08b23614c2a8d8d0a4a361c9e3849521a111662b9812d1b220bfc6bc845905f635ec11180c10036034417a8d7d0f36626412e479b84f23a4222cc573025a364417f8d7900c2046c6b982fb1af6088c17a8d7d21ae1efc072808f0182043401787950f2e43843b887e9052a062c249864b08b10db62b9812d1b220bfc6bc82fb1af6088c17a8d7d21ae0c046c080e5023635cc08e80c10c12482c6c28d8f04f661ec3cd825c825b15cc0968d7d02360bcc177836c88b3158c2328d86825b15cc072811d005e00b40968d7908b23614312841102b609b222cc12d1af2435c68a8caf239e35fc08d8d73023a0304016834308b209b28e7c2851b1d34562b980d123c904b6c3990d70f7e15cc08d8d73011e030468a8d8d093a04b465798b9008635d403090d70e9e1f0c8f98d7b05f222246c051af9be23622096c7bf00c2046c6b9808f01821fa487a874f217a01fc8d78d850c2204b481a801306620fdc27b8164a35f1efc2b980e500fe463420991cf1b1e14548cdc43b1b1546368f68d8e9a2b619403090d70f7e046c6b9808f01821d3c3e18d151b0246346578043111235d28c6c7bf00c2046c6b9808f01821fa42b980e5005e01fc8c68d850c2261c481a8425066246bc6c5518d8a42104420486090e8f104c3a34d15a1ae618c6c747bf8ae60394068811b1ae603040108027016a03140ef81d303ba36346ba8d81204e010c97f82fd1b2232bc6be8d7904f21efc6c298b328b91efe03f8729a336363a2b9c027231a1efc6c88d151b0e61446ba875f1afa1ca42b98d8e8e53009c010807f231a039cc288d7522d21efc6c8875f1afa1244c6b80e9242a36043948d79023635cc047985b2e9d61463df8d9130ca6142c2dc7bf1b221ca4c5c8d78b0a3046c6b981d30e5235e43df8d9131721ca46bc8061023635cc04780c1004e008403f918d01ce03a43a7883101921dd468a8d870f7e3644086802f0316158cc2d8464a0876204a2e8cae9a2b1efc6c88497004e008403f918d01ce03a43948d7900c2046c6b9808f0182043468a8d8530a2410cc3b8d8cb0a31efc6c8849708a2009c010807f231a039c07487291af2046c6b9811d01820434c6e98c11b1934563df8d910e5235e430898508f7f046c08e98df1a2a463403f811b242a3604c6f98e11b0e635c013802101ce03a46b980c1021a0d2c1b5838d071e416c6be83110f7e1dc49e38d8d0a46459ac70c66106d5637e8c692151b020474017960d0c12482c6c2985108be361ac28d8d7004e008403f918d01ce03a490a8d810e5235e408d8d730182043424998dd1b1a61440e98d75008645a4c408723195d614604790352ed60cc4c2858dd80c2023cc3b58d7804e463439498c39af262c6c168d8eb1230cfc6bf518d823649d48c6836ab0ef077c0648775278d463690a8d8130ee35fc19f918cb0ef12243948d7900c2046c6b9808f0182006c064874f0fd21dd485e883121ea62446c898c3093e36146c486113162004c09698731afa616c0169877054562c624480d307e22194c5858c3823635cc04780c109121ca46bc806101921dd4c488d910fd243d4069810d0036361c9e38d8d094a36146c486110766454c1f898b1995e104c0415891821a12a425196df1b1961ee0ee80c1021a00bc11191f30e5a062c24987950ac6361c87098df08c960b603f827b04fa35f4c5a8cae8a4b6224c168524b0ab1484c44527584b2362290ac11b24e91ca6c3c98548c4b187431286cc88b322046c8849b0c12023c6c78427242a1ca2060c2d9005a030413498911b2261ec6c284590182031c086807f066262c4304861b0d3e22046c79495023a13246b885bb1b1a46c43b287ef2f6e107c6c458b181820b64c4dc02d04d5624606082d9005a09a417698911b011976017802d25aa188c32e989ab0f70304c3d8d5d08b2030401782ed05ca36446bd86230cbe626ea4a9888b12361d4060587b81820b64c2ac02d04d1116606082d9005a116413456dfa78e361a22cc0c108b236441768d5ca07340e40ab445981820b64086802d08b2129c25484a31b1236146c68d872dbe09c4198985730aa35c427f91b1207340e4b995855805a030416c96df30aa09c2c2bc421313a32bac2ac11b06920d9ab6fc459094e36142518d87076612a46c68d890182031c08686091b1e107c1f887e70ee24f1c440811f1ae5116616c80c1005a11648e2c26b1103186cb6f4459805e030416c810d00fe0474264811f098a35c42328d731b0e1a8c30486231b0a22042dd8d8c81830b640108027005a01fc6bc82dd05c635f46bd80c108b2458415144599af20b8c6bd82e91b020d8c01780270042006c06082eb1b2200b403f865f08b236348b384c5292e148c0905167b18613242dd44599af20b8c6bd82eb1b2219846c3864b05d236041b18d7305ba35f403f802705b20304c5a8caf00424bfc6ba8d89018e030c086802f0ace4f1c3b987790e721fcc41984590b56001c1d992e709ee361491695891b16104c67b40c19af20bac6c884a31b0e129c6c283b3095236346c482e31af60b746be82e91b02031c06080bd021a0d8c6b98567278e1dcc3bc90f50fe6116432592bb1aee087c00a803b195e6274c4d4e9580fe) (q (ReplayFast.packedGroup 6 0x54481b93dd0a4a35e20abc06d018a12240a98331025a35c408680210e6a1d6c86a815109ee36242458491091e62bc6c38d911b1a19746bc8d8f066609f40ab8d811afe63540854157821e18240a9812d1ae2008403f83330e5a36049658d7a821f36240178157081610440968d710042009c3e98d8d0a1a043c65792df08ae03140ea81e11aea360497f8d151af93a4623393bd1b0d345665782590826363c8f5979e88af00bc0ab84110fa63634286812d021e32bc96f82590816104c27b8d71018204340a88457259a40dc6c3873b0cba01ec3b2c30d1af1043e017815708221f4c6c6850d1b16102c27b812d1ae203040868043088216946ba8d8f1b06075408781511b221d9490788071afa4fac72247d384b200bc0ab840b0826104427b812d1ae2017c06081e3091e115c65780430b4a35d472d946688af00bc0ab840b0826104427b812d1ae20304086845702a2438c81b80012e51115e01781570816104c20884c502a60cc40968d7101824b7c21f8d831b1e00f422b8d79066609f46c09151012204843e8c3631af5115e016826c82af054c198812d1ae20304086802f003600b407280d30912129424f84a704e236346c38d891b2235e40f1809304b20ccc6c08d7f02ae438c22b840d01065044657876382de35d222bcd71082616948c68cae82af362412c812d1ae2017c24484a51b1a078c060849f1b0e024c41a873502a600bc27b814b09f610346c5843f0886360cb7f8cae82a704b46b880c1021a00bc0a98489094a127c6c68d871b12078c049825921d613dc27d8d8b02ae103421f92e482af054c2528d8d025a35c424481e31b120964060849f1b0e024c02f8751100e034c00d83ff010632bc6c784390959054e6c4802f02ae102c3048409025a35c406082590fa236342868d8b109e32bc3e9815325be10dc6be8763206e115c85e873b1af201dc0028262909f010c05b81711ae91f4e017815708121f446c6850d1b1604b40a9903725be10dc39d875c8fa3096401781570816182420484c509ee04b46b880c1021a078c24790eb27ea18946bc4157825a104c0ab90370e761f4c65787d11af2115c6be875d25be10fc3bbc7771b051d7686b979f1b1d19760968491091e36446c6865d30ce5f0c0904457805a115c178875c8fa31f4c6578157206e1cec3b190bd082603043e787d11afa02e422b47d382ae1d9440380430882110c6ba8d891b06362c72294131afa115c90798928fa3104c060830d08b3116403c47cf84f2587c22cc00504b5055e209812d1ae200bc03f87d11b02055c05a80c503c607540ed84571b1a35d46b98d7d0086047c65784591af209e40a984110f9e482c8b487298e5236420a9c12d1ae2043427b850d25be054a3e7c0c1005e1044304826123d21e7222cc2fd08b1055e3e88d81082604b46b880c1021a00bc010802702ae053c27b85a5082232bc304816f1aea36246c792ff04b262bc3e747d1882604b46b880c1021a00bc01081e1269a053c27b84110c121694657816f1aea36246c798af04b2115c3e7c7991af21ebe31186ac8f3309f48fe90348b4b010c22193131ae9115e0968d7100be0304086802f0b4a0bc417982ef1af236046bd81e10122115c93a87e88ec31d849dd45a5825a35c4060810d0042009c03f80e7316a03a40848d89195e35d40b781d5029e437c81b80010e765cc222cc027004201fc073812d1ae200b40f181d503b636346ba8d7310ea1894135428f812204b46b880c1021a009c016807f03c20a3c6be84591af20bc41bf915f316a04246578d7502de169486f875db0ca3644311826a8b4b0bc424bc02d31b111661bf812d1ae20ccc111828f1afa0784048805f018204340178021004e01fc22b87ab0fd20a543468d9105ea483c0738caf06db04246ba8d8f02de60b4861428f825a35c40f0809100be0304086802f051e361c1b68d7906660dfc22b87e9091636221b6c36d06ff1294253884e86db0db46b9811f0c4a0a3c6c38091005e00b4208840b1a2a13dc209849706fe364419892d4851f0db46b9811f012200bc016849f051e35e431284110816345427b84130ee60dfe0968d7103c20304086934d0eba1d8c81b90e10fa61cec1bf92251aea010c6578459052a0a4c002830700f11166325868d25323642147c49f06da35cc0968d7103c2024402f80c1021a00bc111833308ae1eac3e787e9052a0a3c1bf864b060e619c8598d8d0f32169c81b934c88af43943cb815723564eea1b6c12d1ae207841ba828d021a0db40c585630ae611646bc84571b0e40fc325987321b5115e086812d1ae207841b6818b018202442b1857308b235e419985a51b1a088c02f802f0f5e104427b90eb278a115c8fc47af8c121ebc9dd8d910f32614c3e892251ae915ce252849f1b1a159c6c34459812203040968d7103c2017c0c28573019240dc98b8831005e00b422c8d911a2a18248098d870c9a1a4a68ac12d1ae20784060810d005e00b420884f70eeb43ac3b9c33104d9116617f862308b115ce096802f091215cc31195af082115ce6c884972026361a1b6c12d1ae20784048805f01821dcc3ba90e501920db46bc857305fe12523dfccaf0eef488c6c74573891204b46b8802f005a1164292c623092b61946c8445984e2104419884f727890db63bb87d30f5a1dcc3cb82230666) (ReplayFast.packedGroup 6 0x49d405c8d73023e04b46b880c1021a00b432e8caf008635d40ea83771b2222040ab82710662437a1bbc0b71b0a04b401682691b1e0ddc1878d7c8cbb04b46b8927501820434016865d0e9607846c0802d02a519761d88d8d017235cc01780931b0e124e250857b08b90ec601683b11af2124c17e98d9092604b46b881e3016e361427f80b91ae60304086927521d602443e84493a4ea360405b8d85021a04b46b8849303c613fc06090eb02ae4072249c3b11af20cc40968d7103c602dc2d080b91ae6047c016826d04d23364c5543b1825a35c4249833307623602249c0b71b0a124c6c88611025a35c40f184ff0182043493a93f521d50ec61d88d7d016e36142498d910c22197403f83310f2235fa32ec0b71b0a04b46b8810d05de0bcc6bd8d8106661d848d84493876235f40968d7103c602dc6c284ff017235cc060810d00fe49d40ab90eb09260ccc6ba8d81074204240c8821a82af02e46b9802f0122024c6bd81571b0d124e1d88d7d24ea04b46b881e3016e361427f80c1021a438c875978306620ccc8ab8d80876304b46b881e3016e361427f805f0182043400d90d7076232bc0218d750926438c3a881710fde12566c591a30109124e0488d7b017235cc05b8d85025a35c408683631b020ccc8d88465a30248921d8d0d7025a35c40f180b71b0a13fc0608279051f62640874157894619840cd8464821f48ccbb483f6817302dc6c2812d1ae2017c060808f03b602e46bc828f1afa043c86b860902ae363427f84990ea21fbcbdb83f70826004c1d8903b1b0609e4b508cae82af02dc6c2984f004e0a3c6be8495004201fc86b849301ce04b46b881db011e061402f80c1021a1d243b8818b0242158c0ab428f851e364405c8d79025a35c40ed808f016e3614060810d0042009c03f82f524ea124c07398b5021232bc6ba8d8902de12346bf95ed21be3634198833331aa3602249c28f1b2204b46b881db011e02dc6c2805f0182122425184a90ea2361c6c68d890fde1972087c28f1b2204b46b881db011e02dc6c2805f018235f486b84930ea21fbc08784a30952361c6c68d890cbb0ecc27f985707dd043e0c2836b025a35c403f81852dd60a3c6c88d7d092a043c05c8d790666360432e8d8d004e008407390d703b60304047805f09261d243b8810d279a1984b6f465d804e0084073802f003600b49e68d0d292e459c1b544939afa12541478d91030a02dc6c28021004e01fc244849301ce361cc7093cc821f02dc6c2984f1afa043c6c090d7051e36440968d7103b6023c05b8d8501820434010802721d613fc6c690270b4b4f34280c67d0d5d043e86b810f016e613c6c24495a1ae0a3c6c880b91af204b46b880b71b0a0c046c08333309e043a147c0b71b0a125c14780b91af204b46b882f31b020ccc93a8494851f49d405b8d85051e125e8d78d7c851f04b46b880b91af212546bf83331b020a3c8784495816e361424d812d1ae2076c060808f00be1d443f7874f217a02e46bc8611021a437c81a826330e6004c10f8d7d07e235dc2098073202e32ba147c0b71b0a126c05c8d790c2204b40c28d7103b6023c02f80c1021a32941988121095e49d43a7875121be43ac81a90bd0fde1404c3982630026087c11283f10f3e3624039841f051502e601680b9051e435c6fa8d7c851f061405c828f005a125417e82f11b0235f43b9810e892b02e4c4d428f816e36140968021004e01fc244849b093236446c682ff01ce04842648157898a58620a9d87504d1043e05b8d85025a35c404781db021a030487584fd1b1613fc6c6805f243e03262e08d74817302dc6c2984f025a02dc0c280b905fe49d430d8d7103b6023c6c2805f01820434016807f019240dc24b91b1278a363427b84a90b761324952826881735bac31386cb024102de05c8caf021e18240a9812d1ae203040178021004e055c6bc83331b0202dc05a81e303aa076c0a38d8d1aea35cc252836325fe35ec6be822304f2097486a873500f6104c204850d2336363a05bc12d1ae2054c0ab8d791afe0ccc6c080b9195e02dc08786090662030403f828f092a14963c88d7c892b043c24a86190c3e129c06090d7016e182405c8caf04f247cc6bd812d1ae2054c1998d81005e006c0108027005a0d8ca4b8d730812023c3a344958182435c05b810f0c1202e4657827923e635ec0968d7102a60ccc6c08d912e9e023cc2e428f85e60be46be8d7b21ae09e48f9415782a60cc401691172efa09a46be8d7b05fa435c1478d808173043c3048153066204b46b8802d008635d40ea81571b020ccc6bc80b904d21004c514157817204b46b880431aea075405b810f0042009c03f83ff317a36246c780e704b20c0417982fd1b2235f4c318d788173006c04240b7825a35c400d80b9195e12546c08157016d1256062810f0c12054c198812d1ae200b41998d790c465df413493b9314502de05c8caf09120084013807f016e039c1808494816f62f405b84579b12123c6c641578b4a021205cc489021e054c198812d1ae200bc00d8021004e00b403f8157017205bcc328d751b224b5430f86191af20ccc6c0830101ce525cc5641578912054c1988027005a01fc0ab80d11b1e0a1413e8d7d22be35e20abc2690ec902e60ab80b9018a12240878609025a35c4060810d005e01ec209840909ee))) (q (q (ReplayFast.packedGroup 6 0xecc27c929d1b0d1e462f78d850d1218ac3468d8f10fa01fc1878d7d020e457c0218d752a5236342508e448d1b363c18798b68bdf1a242f78043094a5fb42e445ef9b1e21f403280b70bde1a346be827b050235e46bb8d7f009208a401983bf07821894366826d0de65822346c5ef10fa01fc083915f309a35e22f7c87d00fe17bc6bc94ff1afa041c8af45ef8d1a36342f7849d1b1e21f40218d7500fe61b46be82f331691a3643e81fb008635d434680c503ae074c6c098691ae51a366c7887d03f6010c6ba868d1afa435c3c888891b026194c31479180c221f403280b70f821ef43cb923104ba4f4c6c3821d1aee0ef402480328d1b21f40fd806500fe041c8b18d7b0e5a1e548708223052a1a3493a91f28eeb010c6ba80b71112360485c8d7e8ee70b74246841f0c1e620c40090f50f2e47223b2c765008635d40ea82dd00c2363c86b887d00ca10d48968d8d109e62f43b98491091636446c39027261e3604bc388048ee70b7403090148ecb010c6ba81d505ba018486b8d8f012602fc0058d87077a127c3b28d8b086a05c4c4188011cb61e5c27b91a904b91d960498d87011e35cc0488d7b017e0b7486b84432056265427b8609313e0d8c6c0476189460bd4c5a475d816e5f123a7cd7503b2074c6c6881b1ae51166246841523410986246989d310503266c28d7905ba09642448df11b22128c2548d871b1a615c06498992ed5032605b807f03b2078c6ba8d710086032465797330fda1fbc85e873f04c211623a5c1d91ae916e66c884a91b1a018c12c8489045208bc6bb8d7b05b616e419d92188e8f35f486b84a7093e36446c3826b045208bc6bb8d7b05021ea219dc1e303ca0cea395c1551b1a123c12c93251aee00ec6c78439050615ee8f5807882ab01fc252815505e212549d141558af6362c21b84a51afa197420884f70a4260ec6b892df0eba1cd43ad826d04d60cc417e815503c2360232ec3b5077a094a2bdd44f0a1a360cbb898308a4b01fc24a915e892f05bcc5344958f4204246ba8d89076335fc1988343067a35c44018d8086ef00ec0748cf700f235d413f81091af9059e05b807f09ee13f46b8834902cd098e13c82dd21ae02dc03f87390f2e01ec3e792df04c30cc40af4157a1ae12b20a9c27905ba435c304985910ce361a096cd7103c2456a087c5db0c09032605b807f23ad030605b807f3092058205cc2f102a502de05b8d85309e362406080b91ae9030605b8d8506ee35e4c408027004203246c883b11b1a3ccc6be80c1008632bcc4c907a818303246c883771af20ec46c68021004e02e46ba80431e6632bc13c8d7c817303246c8815724ea02e41bb8d79016e36140968d7100be0304086801b03aa3de487187e9195e05c487a8494819349d405c80b71b0a04b46b8801b04c235f46c480c91aea3de48208cae8193043c06483b11b1a00841308d7d1b1202e40968d7106ee35e493a80c1016e3614308989f1b02009c02192fb0742620465784a11c224c4413a8d870fda35dc41882bd10961a4a087cd89016e36141bb8d790c2249d405c812d1ae2030408781d51aea010c8214261816e36141bb8d790c2249d405c812d1ae20304c39810f03aa35d40218caf30de3622064c0b906ee35e405b8d85025a35c4060927501923644308989f1b020bcc24b40c981720ddc6bc812d1ae20304086830105f636046bd81e1066645aa05cd275016e36140968d7109fa362c1d88d8d0172075406440b986ee35e405b8d8504c6360405c82f305f20c046be8d7b1b220244111861130e64f6205cc3771af209846bf833104c6360405b8d8500fe626405c98730a4902e61bb8d79017235cc06091f30fa1098605b8d8509ee0ddc6bc83b104c23632131c0b71b0a04b46b884f706ee35e41d88d8d0666098613082631b22055c254989901820ddc6bc8027316240d2131c26106ee35e405b8d85025a35c402f80c10c2215ec3f4903521ea1e5cc3982631afa004c10f83f11aee36242109171195d15ee1d88d8d017235cc010802700fe024c6c384a10af6586407342618762363405c8d7300fe039413080931b0e15ec2dd42618cba35f406883771af204b46b8805f0182006c3f4879704c2364417d8d7b0f3642ca130c0b71b0a0304308987304c119761bb8d79016e36140968d7100be030417a82ef1b2235ec3088091216e4eea1bbc3b11b1a02dc6c2812d1ae219746ba837709fa17046c543778cba35d40218caf0e8e18240968d7100be0ddc1788d7d21ae030417b8d7b01220bf46c081e10fd243d405b98c91b0919761bb87470762363417b8d7b05fe364404880c105e235f486b812d1ae2017c17e8d8103c21d443f9865d0fd24394072810d003601fc8b2886d315632bc39580848e8f0ec46c6837705ee35ec17f8d91012203041788d7d21ae04b46b8805f05fa36040f087510fe61974072810d005a01fc8b287748cbb02e46b980b71b0a158c2bd88871b0d0dde1d88d8d017235cc08f812d1ae203040868021004e00b403f92750cba0ddc6c8888102ae12a413880e7066243ac0f08d81319a066cb0c43778cba362405b8d85025a35c4086802d06ee32bc210989b0c120fd43f5903704d20cc49a68d5c8cbb36241d88d8d016e36140968d7109fa362c32e87471b220ddc657816f01911d1e05c8d73023e00b48e2465d9b12) (ReplayFast.packedGroup 6 0x52c12d42618aea067212fc25f05fa0bdc1b2425f9b1201a40148303008632bc03f8d8f10fa0a1421c80e704be1d1c6c2830f1b2216e425484a304e236346c383310676629c27f90392e66000c3f7873f0181097e6c780290606097c3d78d8484bf18242448043195e10e4014830f1b22128c6c3915321ea2004c4140299afa00a46c742599b020cccc68425385de4fa20fdc3b11ae90306210988c80c3634c6ba4035886e15ea014c043195e02dc03f887d0052182412f80351af2149499292751aee00ec0308d850c16109c6c88079094612a439a8d871b1a434cb998d7f09fe6294c4a4061808618846574035805221f403f860d0c1e36446c282f5233100a60218caf005201a46bc827d1232010c657802900d235e413e8067006a1bc41aa80671ae203740218caf00fe094c45240359afe00a401a80dd21e100d60218caf00d235e413e806b1b0a49d46c082e9309e07ea014c87d008632bc05b807f00c200a413e82831af235dc6bf915f05e2429c114834521b2122493a92af1b0600d46c28f7d092e500c6ba40359b0236442529846805301846c8887d008632bc03f82d9005235e431582eb04c2458c0738d7b24ea0bcc048872d1b021e5c01a80c11ae2078419998650f3100d60218caf086610ec6c18d8b289e61949848d8c80530b640308d9110fa01fc8af80291b0a36240218caf084e21f405b8259076635dc85382290de24abc6c18459007a1fbc39f988c8053122405b84031b12191c01a903304ca00a2323c043195e362421c82590af50b6643e8043195e0b646bc8525264a35dc93a83b31b0a18863958d8887e3425c13543b3808632bc213803b091202dc03f922700f2361c39a84a121a636341fa97b7314e625216cc0611b2221f40218caf00fe0bac130916301ce35ec93a82f30e5a360486a873505b2361424d81fa85b3010c6578fd3008632bc03d8079007a03046c192df076a10fc205426185d6010c657848924ea07ec6c284a5093e36246c68d87087261648a081df03ca088c6b987d11b0107ee213872280c321f40218caf00fe0bd46c480e704b210e424484a7094612a46c28d871b1a454c04987ed21ea1fbc85e873f03f6097c913803b1aee4c940308d7884bf010c657827d050635e49928d7683f701fc43e8d89008632bc2518d87094e36148a987ef0e7e1fb485e90f5012612a46c684890872096417a80611af218840fd910b00ee35c46bf8253a8061d8a0fdc043195e02dc01e803b0193360c6bb808384524aba030c043195e02dc03f827d2612097c03d8d810662634c1c683a11ae9010e02180610d1a35f2030cd89008607ec30480611b0a020c6c88d8f10fa019403f848d083e032417f80e7094609846c3880107665ff2021c1fb010636446c7887d00ca02dc0838d7d1b120b646bc862100860a046bb8049045200cc44092af0786094a021c1fb0106364416c8d790c42186c6c781071afa36240308d85083e123430480431aea01fc1f88d713106200440290f50f860fd444484f7236636021f8c2d91af2363c0838d7d1b1201846c2841f091a03a40fd860900c6010c6ba8065016e0754c418801100a1ffc87a87c307e211641fa8889001a0ecc6c18d81106a361c025988b19dd0b660308d851b1e36240838d7d01a6034443e982d0ee507ee0308d851b1e21f416c8d7903f603440698107305a35f43b98d8883f70b640418d9110fa01fc06486471af903266bc80611b1e21f4032807f04f607ec07380c91b1107ee6c7827b00c2361430780831b22010c6ba82fb060235ec6c081fb0e591a360418d9110fa01fc323c7611b12361c97386038096407a16cc0831b22010c6ba82ff2ec64c9ca7c93151f7635ec00e8d77203e02440308d8500c6363c07481071afa362416d82a705021234857406185b2020c6c880611b12129c32e98bd081517bec628d7085b3363c0418d91241e35f46c4887d00ca02dc30486231af20b7413d82d90f821e5c12e821d043e35dc02485ee85b30b646bd80831b22483c6be8d8f0c4635e413d861f0c1201846c4887d008635d405b87751ae2631c3018d77105e1d946c5460380ca0124115920100650b660418d91241e35f46c786231af209ec16e860900c2435c39687970f82461c6bb8049317a0212030c0831b22483c6be84a71b1e21f40218d7500ca01fc07382d905fe0bec1808d791af6360413d822300c2182412e81fb8f2e1f044444061808635d40418d91060236040eb82fb1af602449078d7d1b1e0bfc6bc827b00c20b6486b8d8911121f043de8797106a42cc245848f0666361c6c68d71077a6152041cd8f10fa019405b81fb0c1a182c6bc8d851b12020c6bb8049045217be32e80328107363c0fd860b1b0a18346bc860901060344301826a8107363c0fd86090c1636146c4849104b218346bc93271af60b9c43e807f0106104c2208d83095a3914402849f0f86457c6be82810c8d020e041928f305107ee6c485ef1b0a363c1878d7d303607ec6c585ef1b0a363c1878d7d008635d42228d832a523634a0f8e4483f71a340d885ef1b0a363c20f82590936018c43e80433056200440390f507e20fd41d984f909fa361c6c68d710e9e12840fd87508d1b17bc6c28d8f061e35f4083841f04b2126c344887d00fe18ac8af868d0f22360c2228d8b3056200487a83f107ea)) (q (ReplayFast.packedGroup 6 0x35c46c081e1008632bc02e802901d2053c41a873501a202dc03f90ad31a635d48b49445044635da030c043195e00f4030414f819236040038d710052034406680b70122024c000800b1af6361c0a78d7704565cec6c1815300c21cd486a81d7288a35e20ebc33304b5054e01480d1008632bc13c82691af1018601480e9008632bc05b807f05b201d48b48060829f03240038d711b02010c657827f029e35e419988fe829f636c064cd81019235e40eb81fb1b06362405b80911af608bc0498d8700520334b9d8d770012000419880071ae2078407480d3008632bc0a98d7d0216053c96f82230e6a1d6c9a684f7245a36148d882598b823632111c043195e09fc01480e9010201e20a7c14f21825e420fdc1d70012000419880071ae2078401480e9008632bc0fd8d7d021236246ba842d02de138403b41fb83ae002419880071ae207840148043195e07ec8b48d7502de11940a741fb808632bc216914900861efa0ebc0071ae2078401480e9008632bc02e88350e6a36240a981d70eee35f20ebc0071ae207840218caf005203a406680cb016e054c6be8d7f068a020c6bb803b04fe02048a841538052010c657810903f503260038d711b02078401480e9008632bc064814d861a4ffa064c331000e35c46c081e1005203a40698043195e4b7c0b78d7522d204246be8279019205346c1922d1b0a10841388001001647c4b0f414d807a0b6421691510e6a002c86a825a8193001c1279438800f00a40748043195e017405b807f0eba13dc00381091b1235d406490d302a60534c69817b092e35fc6c58d79067e14546c08d8503ae0ba4210921682a736243ae848d091e63146c2414d82a635e40218caf061a054c6bc82230662032486a8029000e04246ba8d8901d2010c657805d029a229c85987391af662446c081d72f520ba4b818609106a36449e6848b0cc2361a111c0070eba00a40218caf04b235e424a86ef0445096601480070eba09646c285210a2a4c7a12cc0c921a636243ae84f7008632bc210848d31320fd2111c0c921a600a40038d890eba13dc0688043195e125485386091aee4f2488b851d043a36143c392d6819300a4003875d008632bc1118d79092a1bbc0648d8b0a16425c88b8223315103263ae8029008632bc00382231af212543778735021235d46c480e9019a032c05b843702f60ddcb7f80c884471cd40218caf061a05360148007021235d46c4875d09ee03a40218caf0026362c28a85111b0a363424681d903160ba46bf8e951b01004e21b817b00f5001e3ae80071b0a14546c58043195e108c3ae80071b0a14846c68515008632bc6be81531af200a407482631002222c6c440079afa054c6bc82dd008632bc13c875d09ee001c39a90d321aa0534c4c825d00260fca0a6c0070e6a35f40a98d7905ba1d7427b8043195e10946c598990a2205346c64007816e01fc0af8043195e35f40a98d7904f21d7427b802901d2033406580b706621bcc0038d8d0a3614446c5842506ee01e46bb803d205a4abc6c1400785ba010c6578279005212640c581d91aea45a4c4080c10f9e001c8ff879c831700a4074828e82a702dc03f987902bd053624c90d3005203a40218caf00ba0fd41fb8421001a45a43a5883480530a146c2818b00521294c028d8c8053062c0218caf04b235c40f181d51b1a35d401485c125bd00a61428d85008632bc014825f1af209e40c582591ae207846c0807f00d64b2c6bd815304461cd486a90b3029a284212cc1530eb9088e0a98d89050a36140218caf0052097c6bc827921ae0b6403d8d830826055e1da840882a7088c6c0818b02a60a146c2806b008632bc014825f1af209e403f81571ae2076c0f18d731b1a025c813872882af36240a982851b0a097c6bc8029008632bc28a8d8b086e098c40081568447062c1428d8503c207942f7418b9b12054c1428d8500d600a412f8d7905ba010c657827921ae02dc03f82231af6062c6c1803d085a0b648a887350126002c86a8d8704b6127c19892cb04b1062e1118d7b013236240a982851b0a01ac014825f1af20b740218caf04f2435c02e807f076a062c3f480931b0e127c96580e71b020bec6c882950c12612c8fe841320550a5612f8d79317206c20c5c2231af602646c482851b0a01ac014807f05ee062c20592cb01ce10246c082fb3095062e3cb8043195e017401490d702a6097c6bc82dd050a361424f8d8701261d243b88279094a363498687bd06220e3c07282231af601fc14a8d81071a0cc41b1825b1ae6003c2b9818a852b0a141bf8d84844736240a982851b0a00a412f8d7905ba010c657827921ae0174048822323e64c5c3f486090f5a1ce416c8d83076a0bdc4ca93cf1b0e3644326829485ef010c657802904be35e413c8d890e720b646c182851b0a104c21f826285b300f4216988c82a7362416c8d8d0052097c6bc82dd21ae010c657827905ee054c0968d81050a36140358491091636446c3809b204d054e22b82851b0a513c2868d831b12010c65780c5050a3614014825f1af2122c2168d8702a65dc217bc2851b0a02dc03f81610a42115a16cc48f1b11051e19880b700fe051cc684149816e01fc27b81492f410a166c4802904be35e416e8043195e09e486b8421091a6264391427180ba20d43f49151236e1cd43cb800500f6) (ReplayFast.packedGroup 6 0x19ec5d94495832a4fb498281ca88cb00b400d824c810b01240424459ada217ca22bc681053a0b52211c671265d1016a598c9287ef0fdc7b08f2b04ea35ba1fbcd171a560a0c78643f39e1209f468943b38cfa5eb4787901327b50ec6342924a86ff1a648ec43778dce190429b932a86db0f3c6ab433baeda5cfa187c245061b04e419642f784060e543f085930e290bb610193b685c71c040be876b10f10b662f184050c4d0a5620093e0838b5cfc1ac9741074e0ea41a8805303890a3e2c8812924f10a166a182851c1605e4673428582e605b4669427181c209aa131c31b074d097ec22842d1ab509662f395f6845f19f494597930cc9020e034808284474ff4c1c421f86e619eca7641fb86e619ec04f859329dd079636593f8831712dcb54416786d60d940c2965282ab14ccba5415381f242ba0a7c3792b65053629b812c82930cb41e396f2828f0dd47f74141853a3c3a096c4b1079e03262c784d2818f0dbcaa340b9a2e21aba05bc01b026656f2040c681053a19aa03fc13d2ac20cb2037c245027a0cb2030c48f03ca20d2021c30125f900a6081804f0159004e07d91ee801f03ccb8a400780260cc40308d79000e35c400780290086429c6bb988527bd010e0218081028d004e0038d71008632bc0408d7502de003c01480e9002635f416d82df00de35ec6c08d851b1e109cbcf83630e6a45646b9401380c235e400780071ae200a403f8d81002635ecc428d77045202e2009c07f1b0201846bc8013000e35c40218caf010235d40b7802901d20d8c6b99145007662fa03fc0291b1201846bc8013000e35c40218caf010235d40b7800f018e030c07482ed2e56364403a87350282509a030cd7f001e0ba46c082dd1afa0e741718d7b0052362400980071ae2010c65780811aea05bc07480d100fe0d8c6b98d8f071a10e4198807b218243a2009c02901a6034406598c3010235d40078043195e004c6c082df1afa36241d880608103003c01481091afa0b7c6c082db1af60b846c882dd1af2031c0038d71008632bc0378d8501021cd4c65816709fe09646c54081805204246be806f1b0a003c16f8d8105ba35e4c4b98be80df003c16f8d8105b635ec1708d9105ba35e4c3a8ff2801f001c01480e9019a010c657800f309e361405b806f029245a4c57848f092202046c68d911af214340968d7f2fc63602037c0c91afa010c657827900de35e20a4c0430192051e085802880df03246be800f008632bc03787e4819302dc00780c5000e35c401480e901a603440658043195e0424c328d891aea3644247808102de36346bc8d7f31aa3604c5893fe816f003c06280071ae200a407480d301a2032c0218caf066202dc6bc836d001e0cc405b8d791b12123c6c6984f1b0a03140038d71005203a40668043195e35f40858279315e430c28692de816f3624040d84f1b0a010c657848f092236346c8862302a901be114802901a209acc328d891b2212343118d84802761d40218caf215263a2007c0131af2003c6bf90d90659004e0218caf016e35dc10f802901d2003c03780810e6a435412d80c90f4e004c6be98cf1af609740038d7130c20d8ca0481db1ae5032605b8d77043e01bc040873521aa096c007802901d2010c657805d028e618441a4081816e35dc0218caf007601bc0038d71005203a403a807902de35d40409168816f01bc0038d71005203340218caf016e03240b78d7522d2053439a82d91b06053c3ce8797217a1fbc0a48091012635ecbec8d868293010c6578029000e35c40b78d7522d20b646c192df01d201743f493c302923634a278d85084246d4060414f80de00a40038d71008632bc064816f1aea45a40a6873505b2360c02b814f021235f400792df01d2097412d8609028e052c0c58d8f1b0a618c32e843f279e36420a7c043195e0b646c18029019a032c05b821d000a00cc06083b51b0905360078043195e001c6b880c900de00a4074805d21aa618441a814703b642ccc2f40c980de00a407480131afa053c1c7912700de00a40748043195e01d40a680010191053e0098d7d00de003c0038d710052010c65798610192076c0f181d51ae636346ba9169029a1cd486a814f1b0a61bc6c89143066242cc3e8414f8052001c6b881d51aea45a40f18d8d03b635cc03780d3019a032c05b8875029e3a446c1414f80ae0ed4019821d205a097428f86092359053601480071ae207546ba916903c636340748043195e5bfc03d8d83310210dc6c2944f1b1503260098d7d00de001c6b8802901d2034c0218caf00ba20d43f490ad1f921cd43cb800509ee01ec12e841307d618242078d84802701bc0079861000e35c401481091aea07546c480e901a6010c657805d106a42b439a8003007a01ec00990e31b0610846c584f7245a3612037c02901a6034406598b0801f001c6b8802901d2010c6578d8103c2003c6be81091aea05bc037814d1af101be0038d71008632bc014800f1afa04246ba80c9214e35dc4468061808632bc85398e8801f03240218caf001e09fc13c81531aee08a46bc400f805203a40218caf00ba001c6b88d8103c2053c3f4879721ca20d439a80c901a601846c181fb1af20ccc9ff90350f9e075c6c4860900de003c060934d1b0a13dc8d641fb8192010c65781fb007635dc114802901a209a20fdc0c9000e)))) (q (q (ReplayFast.packedGroup 6 0x2cb27ddd5f5285d092693582490c0d3ebe035844d12b93eb61bc90809efb12e44794f7983fa5b627b0c1290f713d3e0908fa49e8f3fac9804df79c3a5c7472e448185d20b947964477a4560b3a237c46f08ee12046fb4d6f83a635ba657c677195d3cae2c4981290631b7c41841d785d2075a78ac4992f6d3c3607d982a9e13107cc0e4edf8b165ec2694c27f1a513a5607a979e9d271654baf4e918cfa53720a1c5ed02853a3613c930a9af3025c6bc4d5d8872357216cc6ef05b1396e160907e8ec3026c3b04e0b81d65e3a6f8c0372f4d364637797509a0f1a146834d8f8b2e499a2bac1c30ae916e60dd85b89b1b19f4bd64d8b89725ed26c4c02b25ed361e29c93649b0b19c4a434d83a82e4d723f8c6770fe1360633b950684271b841094d7f8cee581a6bec58f2cfd35ee2ca94cc9af307cc91448039006479a6bbc63f297935d6332866b094e51426b9c101245535c602990829adf03b4c0042f185e24bea014c2c700510966033809904560454029803305f207d492290c504b205826aec03b05066232130c1f3022e070413042fb85f619849224d598d920d5220bc6830d360ffc81e425f84be6114212841d082e354212fc25f1aba10c42148d589abb3eb421b8d4c84bf097c7d74d5ba82a3e4a6abc6c70ae5350e5a5864118e51b9e34292028c2f190c37383eb0ba2095430b4d398cde2172171c14b05c534ae13593250bbe180268cc31f0ff9345e09495109a2b1ba4a4d93e128620bfca224d13889e46b42264d0d8d124d0a677d42b2a76448a11ac265046907de2cd81f699d71b4c93c4cd99072173c2f84cd3a6d61bea663c59d20c132be2c79534851f1b4c1474ca58d9e51f2446c88d295930e62e89626971b1b4431a85d10cee40bcbd247318b2204a4398981494bf0dcc393492d8ba218d4309488da7de539a445c5411e29221e1e784b102524e7a12fc25f1f8d21b625d95612371219e76f8d38909f57840af484b8ce219e45c248318baa4dca417c373013e164c7fd82ba903716640ca95bc900b1b443698c3c9007200c29d8a5e9007200c29f85451871200e528853714a51fcebe886ae8fdf0154bff452989764cd49a7854d0b5a4fec90697b5022e4b641db85290b964644a20956313291fb62ec95688fd714b408a909285fb09bc17e83648fcb0a8411a47d3832a55ca087d62d021d1d1e1a9835505fa0fc2087c10f17122c1c1938a2127321f4c3a386c70dd61ba43818e1b17162e445c785390c6e5b323a3c32706be043c5b58b0727321f4c68590c7218a28845bc87050a661d1c3658e1b171e1fac5c996c51e060e345c8837904aa18dc7a34747821e1d1c36686830c0e1774b7a4747971e0c9c1af810f16d62c1c3e98b890e8e1b343f28b9104aa18dc1e78f4e8fcb2c1c9cc8d0b218e43145108b7916d624b4494874b153a080c3f290630642140c68c47e59a160bcc3a78d188fa7048c087832706be2de45c487d30e061f94ae287ed2eca142c08a977927911fb61af93992efa048c5c48b790fa61c0c3f28f0f172614cc5108b0716d61facbde83648fd72e3c5c48123095e1d1c338858f079e59fcb01828319d6052c96d8b8a8fcb2c1c5c897cb0cde1a0c33e9735171e2e4c25786370b1e1a323e9ca2116d6464c382826f0dd65ddc17e8b8b06f214e40a58e8c8fa33b44736816f1a351f3ebbe836506d60bf4386c1f10719043e08786b316f1043e2ad810e8d6b5d94b4b410f92362c1c8458b6b0276608c3378a21153a1a0c8c98b8f0f7e2e4431b8b8b2eca09540a5810f287646ec1368e76821f2dac2c9810f2c8a2e32359c35f064d1ac62ad870a821f1b445c786b1021e508435886d1171e1b4c5c481370cfe24b449486b2821f24a449686d1171e1b4c5c486b1021e176c3678b950d9a0ca438193a08d675b9c805410f8cfe12f425f900b021e138c19646b18e1a1ad43598b930fa21f4c5c684550f9e193c0c286b08fa71b4c5c485970da24ab45c747cf88aa1f3a3e8c6890da22e3c3678b950d162e44ae285d90dd218a434190a5214e1aa2358c85311261ac23e7d3a90c9d1ac6358909f06cd1f062e8836c8ad312dc23484770ad2419ca0347bf8aa246220fbc4b9252a13b402a83e1005e0eec1da85270a5a07dc9ce815e8f7b58f4ac680552c290cde83a83368f5f55745cc47a98cfe043a3d3c5cf0d724d6433347a1a0b60eaa3cfcfc323811e7628896848f2307e42ce81cb0952450c0ca81cf0b761bcc3c8806500ce01a41aa832517fe463c68595268f3712a43cd47918b3a12a43c8879ba4be58323c8d86b228612a40fc859d039606542dd86f3039e064404b89bb0f361e44366479b9f4a011c352810a8f2316740fc81cb012e450c0ca819106c6073c25485bb2cfa1bcc28d8791027200ca3ccc16f02e2331a3c8c26527ae0c941aa4787891a3de23bbc1d5040d1dd633892808ee71b4c82447719aa211ac6a747659b463a4a3b1d20108111d7600e802d027d1d3e06891de8e5b4c8439683c916751d2e09c81331f491d1e02a91cc8e5b0f3c990472b820202ba098c4d102611ca61748275311d1c8e029804f03991a361e794f68cbb0464a57464da2ea58341b24647a5525aaa310d26b2efd17be08b819c8b73045c0f3819c8aeb0404055c04d015515ce900840c8a4b1324263900a89c319ec33b8bac892f) (q (ReplayFast.packedGroup 6 0x22dc10d963b28e60f8c2a289831f1d25be480897512fe036c066821b2c7625ba4c1c5c124f925be06d88b3120225d44bf971b00ce01a46ac803f01ba01ac4b7939b1312158477a8da292ff25ecb8d806700d2356403288b7044625fc274939b0ac125fe03380651dc125d601f806700ca25d44c7897f1306088c45b49839202266c01f89491166036c066806700ca07f445b821b050a04ec03388b70dba01a4a39854512de41cc7428f3f10f60cccbac496f860600fc482896f060e091c494497f92fe24044cd803f12921b74299907310e2202c06d80cd043617044c194730ac234bc977898c930722dc01f894900ce15344c4814b1d0213a4194497f807e252445980dd01b6019c03288b710cf0e341bc886692f7019c032897e92eb00942f6897512f61fbc194497fa7ee22da4bdc03f0bda25eca39897f131225244c1814b116d260e480899b00ce3a1429f88b6928f019c4a38e7f09fa3e124bfc03f129224044cd88b301ba036c0358069071a0de42a6862f25b2264c2d08f831e9525d601f894901ba036c034806712e925ee01f894901ba036c0348067004a005c26683e312eb3cdc7408333071a3e02480d4051201251e035806900ce251a4b7c06900ca56a24b1d2e91c7a260a4aec021002e26ec09f4901a032037406d838d120222ca4a3d7811d1524060358069007e25241bc91110e0e1ba47c189929167258c11b8901128e25d4034806b12ba18ac34a897b12fe1b5c45980651c525aecacd844d12de14ccb4a4963916601a40328d0f1201251e304897f0dee515c459894712c52fb603580650a6611324b1c06b00d22fb24a3c067116601a44b18375069e251c4bf93711201258e304912d128e44dc4b149678b3617124b1c8b32e36019c0348d590d1225fc06f80dd2736259c35190a10cfa14dc48d8962a26f1824a2a897ea25b0cc406e80db071a22cc03489a71201444603480672f9125fe4ae911112fd449e1988360a2370dd47d7c06900ce5c241b048e184fe3492459c0df01b6238488d897f0dae3ebc4b3912d0b76449c29f88b2a24f3ebc4b3911b12fe41cc438880b226e449cba58962a26f25742ac912712c544b688d897f1f5e259c470859d12ba171445985330ab23fa44b188711016449e2ce92ad025a25ba470c8e112ce3ebe4ae80650aa63eba470c8e122372574888c0650abe3eba470c36111c20d6c4bf48e1a22221c440588e112ba036c066821b11663bec4b191158b36603a888c35b11663fa44bf510b89920a841b54fdd89763f9a7e5c11b24ee07bc9d34f098db61b744a74d5f9abe3c2464e864318b53c2631e863718ad357e5a08b630c6a2d923abcd5f1ad21d5c7e54d5fa59e3c246af4fd58c6e3f727e2c59f09e93bee2c8812930293be6aca94969d4b52342718d709bfb177c11486009acb3e847ca84991bf9003e7e08d651faa3f1477c800f1d493aa69c98e49a47e09426fecf951dd23e74744800f1a8d1d066fe8ea91df61d0472450f1812e5202780cefd1bfe1d047254eaf8b2a166c2654e039d5e3c0470187411c9d43ae8f197cc9b6702340498db28aef15dc250965a9ff3025c7fc865d0bdd43a657b85a315dd126e24d83f4a1b71b443698c74a1b3024404680931bad35f60948d7ca13f1a14357505f8ab23dc62cd84f49edf3f842794f4fabee44da6d1cf6f1ee1197636684c98992131c019412182425dec86c8049203e034498a80cb04520194194811521b659f40194121a1f6012480f806522e2032c06893150cba04841148325019e45cc874811f0066131c90e819c87870f0c9544121aef6012480f80d1262a032c8b89173045201948758881024200ccb3e84c71e9d0486024901f01a24c54065806522e25dec32e83251b4645cc09094951e9f5864751c6af0e2e17226d1c6cb1e9d1d966d187651d46368232ed05f0092407c06893150196019432e8fa5022e0ca232ec049203e5dec06893150de2032c8b9822900ca1b34194811f1fc2427c32e813f098e0704b0c85c8a0bf5dec024901f01a24c5437880cb21f645cc114806521d6186c4408fe10652523482f813e9d4711e475150eba2e21ab2874c8810d593dbe7b784fd1cf11f9e1bc837122a904be09787e6a1c712a42dd50df892212b286dc1152222058286cc3432ef5435e2ca97e483db17340f685c49ddf3bbc2e650d18102128c92750cf8cee40c26b6d5331ad9430e34085e90536199a860c1732a4a054285ec29d219d35ee6bd85c8a16f1b3c88a412189920482859c09928a542be04791469fdb3f8c7f694aca15b42b454c8633152942b631b864116013eee7dd9022a13f019402397c0a12f164c2c78acca107164c569508180960f927e8c4c10a552fb67d1941d1e852f6e2c794e8947f3f447af4a3797b62fb451f8537146d2fb629c854517d92f6e51a8bdb0a7e2f9283fc4bb099204fa83dc1f503d20ea48635075807203cc0ba8074a0cf024416d87e884931a1c124824126fd418614e972ca0930dbc33c830704721162821c58f079e53841b6503f8cee19ec5dc503dac9a2ee433a8c9ea077128c9e550398c6a1744bd24337866e0e5281bc6d12c6140d633b89fea05f00cc2f4939ca03b1b6431d86fca02b2b5431d8a8a9ff7128c22e4ff38b6a60d27e9c3951f93446c8874249849217fa7e3cfc70c8219146034fc7aae2) (ReplayFast.packedGroup 6 0x6ec0e18eb71b9e076c0898df10e6a11ac3b7823d1eb11966034806519fa170469342eb92020014a9385531f61095e0cf80df00d601a403280251ea6347c769816b0b82388c7ab81bb0386078c75a8dc9022637c423587351ea21dbc11ec45d0ac606220c0c06b00d201940c0848d091e347c7ab816f0b823b4a0c0c06b00d201946918f5302de126476a85c11eb50016035806900ce00147388181091a39ca0c0c06900ce01940028ce3066600fc4598181040a05d470383251cbe00ec03c873f100e12b473941819032240429981810db241cc43c876b00d2019c032800519c601ac738803f02fa00e44338e728303155c48c40058aae2464035806700ca0014676860f19e10016480952711660604100820503fa0ccc035806702ea001411e803b04ae38341928e6284af154c1f6890c847b240440c803f00f21cdc3c7825710320ccc03580670c66183c7068325047a398a12bc53300d6019c74f84991395001648088190a6622cc36c907310f61f842d4819f007e01ac033800504ae0bac3f486591b3e183c6d3465980f21cdc3a1808d0cb202848a8836f05d20e4a3f4c06b00ce398c3078e6a85d70ccc2d483252439095e1998067007600dc11dc007064a3652002c9012a4e156440c853311661b64839887b0fc221c4405823b0002001401e825705d20b741c9871309b6242212bc8190dee0ccc02d87e90f2e449c12d423b920216a42ce82eb0c1e184440c8533116600fc03c87350e6e43543c7823b22a2002c7f6825a8477240419988190a6622cc36c907310f61f8406e806705d20b7412b839306de08ec7358325223a3822175c5a9066600fc03580671c1a0c940df8e631ca200ec047915105ba0bac73d918f1d41060640c89010a661b6483988790ed600fc035806702fa060401c88911cb2170474d8e9d01ee123c2bd48919032240429986d920e621e43b5817d030200e401f80670c1e3aac433c0f7091a15ea40cc9212a4e157c48047318cf259822d4d5271202154c46c85a92a4e24042af88a5121a248439889088b5324042ac95268aaf00fc482806900d624bc3158689120214cc45980dd01b6019c032855711fa219c46988a3138627a42f096d7290625641c6814b06f252b47478ce91cde3a2c44a889b0f9a20643f0907104261b0c4e885050b5222449438399040623da433c06b00d21ba4433862c91fb23f44a79459122923f6034806b066618ac34488b3128e224c4a7835b295a23f24a7c92f1241251e2ab806b125e240429980651072202c2af8559138626bc258844b078e44649764557925e24042ab892092831684682492f86661bdc88d806900d618ac34489010a663fba48ecce102da3332480c89d2a4d22be09d8fc4913b01ac032844c90cf178448e4767878e50ea317c6772fb90cce199806b0ece227445d85590b3618bc777905e8c5f24043b388d30666227445d83c707ae230ca6b88c70ece0ccc48088d3113a22ec31788bf0ab201a403388672a3a22ba317c59b0ab23df4317943f078e5c8c463489d8ece24044698767066622cc0348067113a0dd41a78379115d22762668021002e4d7c4a788bf0a6e335c43d87e110de3fac4a3889d00d2019c02d819f12a2423c7f7892f0b52169cb8b90cb05d625024a8c5a12d31253e2a992d90b422fb4b4c4947928e252e29b8cd710e221ec40587e1210a60524a3c12306512506b8f8e6c92670764103492f80d6019c0328ce709fe34f2494c5c127d9219e45980dd01b60cc41bc838d128d1d9e45980dd01b601a4033806512521d9c11187d11d0614cc49789331282219c4a5494180d2019c1a7970706ea25bc4d249338ece01940338933125e00844948017219a04fc09182230a6622ccb4c806900ce0dd41a787b906f24a1c4a849338ece00844948017219a04fc2ce8e40925f240449489af0b1e240449489af0ece4334091833300ce0194111855313864cf4407883d0042005c09f859d064e08dc92f92ad13d23d244ee4767866624040358065125e1d9c49989c28ecf2404494892f135e036c066821b0652048c2ce81fd116601a40338767029625641a78375128220444a749418fbe4bcc3fa89408ecf14e40fe817d0ece25d6405894f8b1e4cf2497c92f0662036c066821b065206ec06e838d06cd24be199806b00ca24bc499c553089924be06d80cd04360ca40dd81230b3a07f44948901116601a4033894f069e35649f19707064e0dd436a892f0a8a14fc4ce492f804a41cc438887b10161f841ca92f30e221c4c49786ff302a26d449985830afe4a5cae9492f846e26944979103048e26824a7cf09129e252c51b907310e2202c4b1c58f302924a619980db019a019c03289290436156409d828492530ccc03380650ab2088a199c901116601a40338065007e266c4b189752c7651d445b837104061f4472a983712522524199948492eb51cc4bd8123133600fc03380650042005c45b813f044615142b0927310e2202c77685b7131925be3088fee92c725bc480899b1166036c06688b7043658ec0fe803f28e61514494894912c654fc7da4963a7ca258a494c03f00d2019c1a7971b06ea25d4388836f12525c1c1938247132608dc881898e92eb00fc0358069072a1f6c43996d720e61b644c9496f92de24044ba897f00ce01a46ac899b01b603340358025002e))) (q (q (ReplayFast.packedGroup 6 0x86a662cd21198a11ac2338de2998b3e2c23c8de4802f005c662846708f2330a690cde71f3211c47c64d1f8a66347609d92591f8a4e8402b939699ff315c52b853f188933f60f895a499db1d741964ce7833a17bc232832c99c308642e64cd18432039a666c103015d2fb611c942b060e21043d28fd4800b001488549e9800a3a924eec0051edd275e00290b293a3001487849cb800a3fe232ec0050cb9132600284c8938700147a749b9800a3be24dac005205d26be0028d7085e300141784249800a09224d2c0051ae91fce00287f28f3f00143cf49a1800a5d4a292c0050a4918860028620933b00149d6499b800a3e924cbc0052d5d1d2e002874a8c8f001432347a1800a1e821bfc00506fd264e00292ae931f0014b9d4043800a010a15fc005057d263600297f6931300149354983800a525a4bfc0052e5d25ee00296e8862700141894975800a3cca4b7c0052d9d258e002954492bb0014afe4959800a560a4a8c0052c81253e00291dc92970014a494949800a5aca4a3c0051f6524fe002937e925f00149c74929800a458a490c0051b11246600292fa922b001497f490d800a4582484c005245d241600292609203001481348fd800a416a47bc00520512396002900a91b3001480740e7800a039a019c0050065234e0028fe0919b00147f248c790a62112461c59d1d8a497c0a148c186e2080c1cd48bfa2da2cfa45dd68506a50bde1b882f6916f0b8c92748b38db614dc91d48abb0462af41b98b788c6340ac31848a5867e5d82451c20322a9227e65794788f1f15143c7489d8dba4d2244ac6790ce22e4a448c5891e5604a44eb486b8a66173240cc6dd216d1fa6320863316791e5622a8ea88f1f32bc49f4771813e06da3a1c2a106c91cde058804d009e0cb2230c59908c11c96ba5813b12511186002819508c249c409c910a8cb3310c1e78c5688c30cb40ca8723252e56f2175c6cd05c700147e140cd861e033211ec3cf1801033600292b524e20a6426440c983ce06ec10d406b867a5df2034c3a130fd019e002813924dd00961328460804704540b040219fb2058200bc771197d0016012800506be0c9c002802506be005c012855b00cd005e0028021002e008c10b935e80cf1c2c01240238652008c38b859b12b9019629f82e2807f12c46754025804a01ac032803f00ce113422585330ab2154c1e38909114a24342588fe910e2202c0644067804a248201fd527004b00944cd802500d200fc0338949047a51cc2a28fe310e2202ca39803f0b1e0bac066947502523cac26d898d25d2175e2ca92ac85d7163c0108017024604fc26d859d255a4ba211ec59b0e321fd401f802500ce25247da803f0d0619f44c796a7132d01a601288b680cf0014034806706b20e041a740db90725bca011c005002e008c38c83ad05920baa012c0db0042005c01297470b36167409f823d065200141ce8366804b4ab40358065004a005cbfd889c8b5304fcba0457b8a8a04a4821455789660a3a26bc6d70667164c85b4323827e0cb2175d2ad0499033600280cd002e5b7476280ac85d30d7c385425b8c6e50b212bc539280d08f6032806b0896227401280170ffa5ee20a2c59524bd037e3458d8481bb165c955405b9cfa38b2002c00501ba036c066806900ca005c01181450642342c126805b2b4e086a02dc065019a03740028145064201a41998d0b064a333c02d806719fe33440b480df04f6394a112d0510ab61b249d041d799f63b3468482751db1051634289bb213e1a1448d81d701ba001406d8ef500d601940128021002e04fc99d814500b600fc472812928e5075e459805b04061a140358065004a008400b891b137604fca3a814588964a9c1f240df80ce01940b4817519e1016e45b805b0abe227202dc05b118622dc00288b311a61904887886f10f63fac3f08145211e56cc2d088ab0d0a037c45f855325b1051619988d300b6230c0028641221e21bc7f5887110a620e41ba8faf118e0d94a1588ab053a2334095c6712491037e469805b11860014320910f10de3fac84785a3251a230202dc8b7113a22dc29985530abe156445f88d311761b6c83988711016016c091896280b722dc2af88d30a6622cc2a988bf0db641cc43d87e1000a037406d802100464a9c45595b306ea0d941b382a32e8e497a002c8a52a4e24042a9890d1202549c2ac8909000a016c0b489010a66155c40c95270aa608f44ba887080b72404a9385591212001417481450296206436d89010a66155c45995270aa608f443d87e110f21dac438880b10de037c367803f0962095c095891904b608940eb87950646016c0eb82eb0f29096e2ab80052a4e24042a98919116600fc299881901be08f44378871101621e43b5887b0fc20ba40a58257025612c40a286db0d9e016c1cc82dd044a096c3ca832305d721ac2eb889f0e49095e36d825703050ba648095270aa6243212bc6cf12964cf425882e90e26089426b825b073600f486a87352c3d08f68398cd70db226e20c0c48d07dd037e0328069000a037c0b789012a4e156469185a90b3a1c640c0806900ca16a42ce8719283634820c0c0cd00d20194012801708ce11ac68e92bd196d037e4808005030216a4199803f00d2095c175865902d6037c76a8e1701ee0c94764803b0af5037e0cf80df00d200942e08f5b1c4e) (ReplayFast.packedGroup 6 0x1a7443e80e70d2a1bc47ad84471dc2186490588751f024114676404385e2020c31180431d92186e30d826510fa1a6c34e899d0d2a1bc44408fe10e2e170c3578d59067a0ca4a4698429ab30d941b38f75057a35641968921803e24827f0cfd50fea0cf4ab9811f30853b26041862305e2010c29986890de2051c7644fd9ad0a0d9a021c69d0d3621f47d785cb1dce45ec021982f2e113e0684f82a30d9a15e41b54447889a111c8408f5787724aa2773cfaf20d50bc643e80830c461ab435387170cfa1a1437890c71c223d5c2e482f104ca384486386f11faa55cc19e8ee70b760ca419392a9033626ba178c0830d4e1c5c43e86f10c461ab434290c71c223d5c2e4867d05e214cc31485e51f013f1619f913902c13e062d095732d0a5c94b844f57922a04248af821b06ae5a1405b816085e31ab4378887d2fde173417889150c5618a41ab85bb29a61b2cb4285829dcf384486385bb0af255ca311c87d0802154c2268447299e42048be8e9a82bb1b2c2f18f0909dd020e0ae8fc51f02020c2d086890d3621f468285331d5e3d5c77340839f02166c0ae86f110fa188c13382650a4e020a7c0cfc50b42057462097211f8a0574378862304ce0994bf68c410b42497c7c04fd190fa039c8ae86ac9f031fd41518f809f8b05747e28fd10d2a259c29986891fde0dd42cd83672d0a5c247eac7f52ae93f46378815d0c46099c29382651f8a166c43e80838ec6189c36585e31e1213cc196978501053c2609e8f089f8b057437b856102ba3104bf78faf0d3a1a6c3448fef06ea0d9c4e885ca9f8719cc33b8c549f035c941b24f57910212ecb0c85bb12026082773c6f12b165b5c25e83b511e53abe2cd86cb0bc63ecc1f088f2917722ec1b34e7bae8e17226acc11f1d5e17226a1c2bd06c931067cc8c410c82311429b8c3c98832cdc29b8b3492831a9c0698f228c4718ac3b180e50a4f034caa9415d92821a240ae84b918821bc46828fef0b420dd42938d430c4635642984d4389721bc443e835702b64e6c323806f20ae0d924a0c15d05b23e123c8c0670651057673d815d128216d42d6850d0a2217042de850711021a6c34e887d01ce1a543788d912dae0d5c2f287f52632339c0c88791014600ca4a0c87d1282099473d861b0c46270ca478d43067a3fd4c214d4390fa25041328e7b0c361bc4311815d1ab214c44e184af2d721a5434e869b0d1231041a9899d1dce1abc94d8d43063a56c26a1c3210e3209142c3832d024602aca97880b10a613546a190052c6631a2773c6852b6135662858880928339ec62086f112823d5c1ab49419b22057473d869d0d361bc443e815b1f021454b6b899d12820cfc19389af065125069d7920d293e0d9a0aece7b0d1231044a08d5902ba0d0c311852e82bb1a6c34e86890de221f47d780e702ba051c1ab4e7b8de221f416c8ee72fda39ec2d985b50b5a14342e083b329aa18ac35386ad0bca1a148af81031f6256c47dad84308ca0c9a7d8c067039d39ee77386f10dee3ec41338e7b2fda05743568ef50b9139ee7c18e7a9f633b9cbf686f10c5614541ab87f50d5a47dc2e44f8f8716039a7c1c6cb0c3a14c2773cc412fde16d47e186f104ce3b9c315452789721bc49058526988314cc62084b925523e0a620cf991f1e1a5434e869b0d1214cc7e386cf10fa31043398fb50b4216d42d6942301ce224c7f58fb10e2e161c2ce86af10ba2434c114fb190fa173410a87f30fea22ac7d84fb58a663e3c34e869b0de221f47d780e702ba14bc311838b06ad3e3e2998fb50b6a3e3c1338fc38d4e1ab438b8ef50b993e3e2998fb50b6a1bc43158f8f0a420d5c1c486a70d5a1c5ca0185cc9f07362c7c14fb58a665fba7d9d7b309dd3ec6337871710d2173410a8e809ab31a7434d887d1f5e039c0ae8ff30a5e188c6ac4fafa63e3e9687785c49f33191431f8541168d3e3e299862b24fe5fba7c5ca490c7e29027c2cd8b0a9a3e0e1f08f7c9dcf16842908ee69f031b2c28e96d69ef3294c31f8a6c9edf27e4bfc8a669eb7167448285cc9eb31a6c1ff862a9eaf1a240a34f53983a18fc6014ce199c2039a7a8d25127d93d3e1c094a129e93cce1ac963a9e3716b4a8b482f8cf620ba784c13700653be6258828e9dc316542e64ed38a7e14dc5314ecd8b2216245784ec986ce5a141ab4eb78d123fba264c4c90c8d3ad608a83549d535034b284ea5a95a3a86aa796549d07161c7418e9f1d42164c55e4ea1a8c63c6c9bc4e9f8b262aba74ec3712f453a6e26189969d1f0ca4745c117027d1e9e1ba87a69d0b35acb66983f222e3dfa741c59315393a062c9858b15a139fe56a8373172139f65838e41151539ee2b0983d29a939ce2c98ad699ff606467f4e71929e0d92737c6892d2539ae1879297032222da392c725288d398e0ca9287019a07e49494e5fa2aa3de48034e598b363942729c54d1ef939462a685c49c830dccaa34e3d8dde38b62d68fd09c471c5c3544e17aefa49ea706cc3d0a8a295a519cbcf0a8a28ca34fc69f0d42039a318c63124413826a4f83569c0f1b449984de78472440a68fcd1f1185378e2c3925e9b9f339c8224dc98c76314a410c8210add368e6038c57188a2e3c36d836f2691367e41b88512c65362625c89969aeb58dcb324d7189e60cb425f84bd048a08fc0194d2383d20592690c0d301c6)) (q (ReplayFast.packedGroup 6 0x17649f083b52b15186e90694d31e35186689085cc870f53ec2d0978c845f15142a38b34841b164c54641478bba442a021c04310fa1a0c11786af0d4e1a241068249063a00bc30c8387254e454c08b8533028e0d9a30cc0432b3608321c3c6830aa613148b0815b306616cc718420d80861a0c11786190d4e1abc895838706424f342ed8107218e508443e8951041a14cc8f183c712aa4ab42c3859524e6186c31d865d228e062c635465da4e621c4405970f1a5e31fa30dd27310e2202c30d970f1a5e2d3a30dd14703162d1230cc0430d0608bc357912b070e0c8408386a710fa25549c486f12b8a17641ed82430cba105cb0c8faf087e186c9f044178aa657321c3c0430d0608bc35386890d5e44ac68c833b2e825cfc1ac824322b604541c38d2b228a45641a78533028d0e1eba0868306765cfc121915b022a34643788417201e0e1c88f42418d061abc00d83db2c164542117c0430d0621f411796e70c32090478492a6a223166c07184a91fe7086c2e4461980861a0c353868922561abc43e822f2dce166c89690630b9217342d086189eaf16c42e44733822e0d9a2d4c4b90a9a3fca117c22f0086091c11780430d0609ae30394c900aa4a9a117c0432b4e1a0c8888f5722ca09ac017801f0bba4fe496283c722c608bcb628697229e497c2d495b50ffa165486383212e8e16ec1b38faf06ea0d0419485330e66048ca1b516380861ff4021826b003e1a0cad38f57005e16a48b151438d9e191431c8b0f270a2a52135c0430ffa010c8888f57228609ac8b3904b07be0cec8638160a2cf010c7ab914304d6176c2ef887d2b86239408d9572a2cb425c322863921e3164c54a426b8d06177c13585db0d8e43c41ab87fd073a458e7088e309eaf332c7ab9162a223010c341887d22ce010c34195a722ca1a9c35791430bb64444b3b5167803e17744a894c8a2cb59f48b1c5d9228545862ed9494841b21f4689844d01a608328afc2a305de51da8aecb7f06e62b0a8adc87d127e26242ff5159805e454a8a2d73f04860cec68c887d0d061bcc8a2901f11ca24fc1fc844aa2a7454c83551578d2e4f2a8a9d8890d4d09ae13594f92af14546341887d0c0e5b4c49f514798c618ec5a142678de21a741338628a28b0d64ba0811521e1450e34193f923a218028a0c4dd0d9944e619295c2a26f53ac169512dae7e5d0409b88e4a2530dd41ce9127ab023fba88ec1150659446e88d863b0c8a296288dca0d0c72285a88cc8e50bba2542888c6f306b2610c0ad90f0a217177c78450f186aa43c41a94fbb8bba3eea878cdfd2c2543be8258646935b58445da836f190a26b463850d5a22a1abc356874f300d3b4e76997cf18c141661b78371154940be9bb8045089d29968178c630a7e2992817c5450a6e29ba7e8c67308aa53f27a8d059292937267a892869a730a340fd49a582461ee2131c3d112950836bb889a48087010c3f482630dae0834859905b1fa218ec69c8af90b3a40bc299853f0a8a1734762925f1b9231c4379969109725a6a817c20d1fa218ec02186d704c642cc82d8d3915f21fa4939887b0fc240bc0fe91231d8a2ed2817c59d0b922ffc2d096991a0a0dd43448365250e1ab4353961905de3c8a69cc7e90c7640bc367887d04060dc446091290fb21514638944b222a164c69c87f2a05f0c0c183909f17693f460218263041a416c85987e916be3f442ce81a5041e08544dd8ec524be19bc5868b6106de1a2c81785330a7e15142e2906b1b922d1c2d6909b0de65a72817c6d7269234142c785a128962d1a0d2cb5f0fd244542e685c917fe2d1c29985a11b923414258860b03493f4682d90b30fd221f45498203205e14cc29f85451b923f445a3502f86e2164c36b91292ad60c0c33786ae841b010c3f482630c66190450b902f0b3a435410782151d8a230c92f85330a7e15142e2906b041a2d242d6909b0de64d3c2dc9318a1ab1674856c5cd0a66230a817c6330c822cbc50b86f710fa42b4101902f0a6614fc2a2820d16923f462cd944b222a07b42d9874f0fe6601c7e8502f86e21b5c8948303213e40bc866c593269142ce616863b16594286018801f0499098e1c08262a10b1514638863b168d420634b88fca0b7285431d8a7a84c70d641314dc996a218ec642426384c63722817c6330c8219e45874dc986b25cfcba0902707525dbc3798d77ae020d3a106c6f70c663c620c7c20d0b32063c9c547e99aee1fa46bb8dc9167540a65c58c49166e59b46224043a052010a730ce612d31149e43e91150a4e512a814c3810de20ec4813c3592e7e5dbc1a8500f90fa23f4b5880e69cfb18fc3208e7ca01721f42ca85c503da17342d7821901ce23f4b764ea390fa23f407382191d453fe634d86269fcb19f434a86a68a4f08641d0815992021ab2041c6f106a20d4c13381592749010e02180831fca3fe443e813d026e266c37885269ff33f9402180830de23fe4293cf8f0a4e12e43664527a22a460c072869b0a4d3fe602180830d96602a7fac99b09c61b327f2c0832896010a7f0c04906593e3e25d86cc9f03234c9524ec987b2113c02384f49ab30dc4bfc499d87f6132c31242f193260bc243ad0410d59188e1c48f8e888f06641c5836685e3015419640438086168417886890106111c30cc5331a09111e34d86231e1616ec2ca918f0fea) (ReplayFast.packedGroup 6 0x14cc02186f720d6100451b8fad18bd1c3637c858700861bdc386814d22c6187a37cc61f0b3a4ab430f859d1a0a14cc2e68cc72c22085437c8533029a010c37b86cf20d6100451b8a2518be0dbc4594d0580861bdc8b2870d86c23414b76870ca2cb187c2ce814d22c721f410b94490b425b54b4c83751faa3d643d0515b80ce0cb28acc6ad214e18aa8a8ca350b2227ca8a2caad0b222f0a805c20d0c823d5e2c7859315bd3a8e1088f568c3f010c30f8ea3029a332c1ed86832b8a090c8ad86f7208a045cb314ff59fea2dc43388b749feb19d433c8bf68e1b0c9c4eb870d2089275e8e983268c3f275c02186f706c2187a425c84b2a5630ba30fcfb5029a402c43e8559222a166c77d86ad1d92448409b844d089e187c7fa500b93ae010c682d0c7064e0ca402990bf25a20d924ebc14d201634148a2911528961ab49e082110432275a8a2c14d1a0a45148055137aace55fa805c043029a3ed419391370a4e0e9a751cd05029a3a8c2ac91152896084410c86ad20d6402c84d920a9d4705346828ea3064e45161d191149d47053402191369a0b0534021887d228a1abc35687170d121a6c34e90730a663fbc68283750b420eac1088ea2a28b0c5c89b832719da12d61ce84b4a28703841518f78a26f0c5c43e90a7248a3d647bc88fca0e71734668c1ed19a13fe6aea88cc9ef30e141b24f658d7e17da77dd257222a512c2cd81ed30164d3c8c1909b0d921b2c7fc4ea1acd62e6c33a8c729cff163c2c98ab0841b163c10642958dde0a5244ec593158909a6021967117bd05360a68efb113a18ec7b2814d20e633fc7508683008609a489b489d9eca3de40a68ea1113a40548398e7f0dba3d4c3418a590a8a44de48d95b4a19b224c42892489ecb05348398efb1ec941ce02186f70fd241a69f2902987620d827f6c59315f13d967b2859b255a3a827b2c639029a3d947e3c5930b1e2b820a9c09f02a53e6633d867317753d9631c8645029a1b3cada8b0f152a3d947c583c90cf6087ca9b92c308a22d64258920d16a53e2e587837315293df62d68e589ef3053459f863b18b13d9621a842f22853d4e36790731e3f5fe44384efbab4e1fa2757d13705a13a860a687e8913b010c58b863b17a905360a68da3113939f62cf813b1eca496427784bf11c922760a69811113933fe33d8673172522ce1bc8e5e913b053445986f7113a14cc7578cff3032190459b853f141922760a68043116622740a18bd314ae1b5c7f1886f102a41dc73290290426313244ec8b31c1a3a8436e9073113a21c43898e7d228922764598e0d1d421b74367889d20e621c4841864115165fe459f4ea180862dac5578e9f06e655aa71fc1230371383644a8b8f0cea31524dcc5d90dde12e42a68d8b1efa0f544dc48b3829a22cc6d1c59b0fe936460218d4d8dee59720d0c1a11c7e3c7c6a64cd7aaa235042138f929227045c94948b3829a6044021814d122622cc620c6f70879297e2c58af093070dcc5c049138c7e19140a688b30276167c83b821716a2454450a81c90a76335c4378815032a084c5ab48b38c7e1914586915116c22a4c50a86750dba0dcc2a390cc85b31b5c38f4269960e2c5c5458a0d0dba41a20a9c129000d05360a6959b02a507c62c58bdc82a7010c0a682d902a657141218ccb0d0609a4353865d0d3a187c9228365208a07c4b4342d9829a566c0a695c51996569c121957305b2412c0ce868f81c20e148e942d98bae0532134d0a72d6209a20a9d5c519961bbc02b85d910fa090c8a78982829b054c620804302a61b5c16c8685029a1a3c6228bd30762301c839837910f65a643f085a31d4231341b893e715a51a3e0a982d9029a19141d8868522a23f1c5a883792d32168c9468b56829b190431f8b3502a60b6434786d71d8a18fc8398871101622cc0a6863f1ef23124567867106e25d72459cf53157a3bec7c5468f87620b660a986d70dee0b643478c3d171e315433a88b315a6244c2c78da292271bdc2b08cc691670dccbad468f8c8a0b640a986d7168e2d4483988711016413216cc1530c7e190444a81430dae1b3c5838b3520522a2c2c888b314bd054e0a982d91f32383216cc63f0c8208ba0a9cd91008645640a98bd307621a147f18c0710f61f8475083711d8a2b4a0a9d15922a219146c882a500861bdc43e8913122e2d84939886f1fd60ec47e383611fda518c19483270d121a3c11f82d902a6019c1b88a92a2b3010c37b863f1b220ec4939887110fa190458b8b35167e3f1c1b086711fda3a7419383290d122a2c11f82d900cd3a867508fec82a73f8c43d87e11fda1274a5a965503b2054a8a8c043163a19145e9506986e65d727b4c5470a82298a6c8cd910dee1bbc021887d20d214cc8a8832706521194854904500a648440f8899b132e04fc716862d1ed2426c9c8515186c20e741cf98baa0d30dd4021887d1fde1a248348327065211948548053228f266c314506986ea3fbc34486f7008641a28a2cad306e62e3a834d06906c136466c8914186ca44b6115915e9b231bdc0218d912cb908be1178a0c9b231bbc021836506ce0cb4bbe8d91080e44b41d585b9098256643549417241944b618f831712fe0a8c0c6875c880f1a6c203862aa23f0454c50510b8bf6450278dcd210b9534ae2c7858b17313466a46813e969f013c02981ce8cbb)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x483a90ac2551061483e1938329208a092c74551a1ab4e1dc267ec19119fa4a4a3b8c6f706c2483c90a92191306029436e86fb10f61f84438877d064e0ca48228053024619cc0c290bf06ca0dd43b88819234256cc814477193062b145c0889d0ee1486690a80a50dba1bdc90786fb10e2202c1b086852432246c367832706521fd412281230b2a04fc08b836706ea487c7768af114ea0bb61b882eca43f298c56f921d8ce60bda77dd0a91df5486634286dd0df621c44058ac51492246c6098f2b184a485e2ca87f4a42b1bdc9078361242a3b14b1d80a50dba1bdc37d88711016597419489bb208a048c3378195135a444c5cd8eed1759485605286dd0dee483c37d887110160d84762963b182659741949045024606547768c24a41f029437b86dd0df621c441c9203acf250ca8ffc5b7135947f65b68eed16dd2a0657f91b5150146de8db8afaa3f311546084963a65a1a1c4b151f786e20dbc54f51f382ca49dcbb29774a1bf3ab40b297652ee607a47268d6b02ea3bfa4b1d5e712c53eee1b8836f15353a0e741885c8c434e0403786209d4716547514f838bb23eea735c87d1cd5357e3638f8288c34d8c23040cda6c603323f4c7e91abd03f607e90dea1b7155486b478781e61e1a73ed3531cf900962f280249b67023c6d9495d8d9e436a394c03b0e511ef637587bc8ad3162c2b444958b321252346c6770d19116633c8458843f164c10f403581ee00d215fc095057d04c6365895c80830104098401383b2004a8f8c58b2c3947be34097f4a3db14ecab651e994ca5eaa8f3c58b29451d560bc8754a3cb568cb9c47f18b1e1fc2310d32d0c412636ad1898c92b3256419351df86e62e7a8eed1dd0a8a150452051dd9486151c60051d997360dbc60951cfa39e474429f91d793ea0dcc50f51d3955a0dcc5b451d196fa0dcc56051cf86de0dc44f8853f154147265bd8373157d47168e28b8506e62b228e2c36f06e22aa28e0c5470a7629c28dbc0a5113e2b8a8dac20329cd46ce2c98a0287f70fec26543e580aa0f928d8c06f2c29424e37784010972153c84951afa32e4d528d5c16b1d5946a67f39292a34721f44a351a194520bb4552519ba33616442c48ab4a3372f742c68ab0a333164c2c58af4a32f0f641e88f0911a6602a8c6c0a51949462627684f5097a3c228c3ca8d06e62c228c0c6f7144a45d61b78c5ea2db2e6c1b98adea2d753c43665169983a605460951679dda31f28b2c9ff06e628a2386c59b0e19187e2cf861ea2c7164c57450858aa642128acca630b2227fa0c7c0cf031d44a614a95cf2ba1444690886f8a1db065494948cd80620efc46650d58b5a483478d845e82fb49740be4a5f8b26297a842c4c10b5a542a834c5930b162a4282dc5930b1e2b8a814c59315252f9e5f3853f1475403e56f981515d13eb636d86dd17cd05362c989fe814b010c37b81a5014a0534814963a829b053405281a50d0a0ec484f86a71c620c7488844f18a9e13c26c8c3d72b8505360a681a5014a3eb41d88d910d3621f4486909f0349402e784832c9f5b0ec402186f710fa597411f915907f63eb27c5c3d900a613d2747c2030fcd14c61b28e2f071902960d28ec50a62069418e80cf01a20ec4021838d0d0a1bdc052836706c23a3a052c245014a0b5a77dd77d06c9373e37b8d428a63069429880430762038c072838d0dee427c1b282532cb914c60d280430dee41a42984d4386c24f92298c531034a1a1402186f71b9e0d8484f86a706061a246a18c5f1da628dc32094ad11361f84b2a837113de15145464d439fde0dd46a18326921b243415e8e2e9b9f0ec40d24531834a1a1471881a5029a010c37b86ef0802373c1b08329064e1d7412288cd027e045c08a85311d933c2c9494dcf88021a1480786ef1e1638bc14c88cd0a6207d49088366969318cc53649ad8b1e162c634424191fa1ab20d2c1a52b4e090249fc93f27f1069612081a5029a010c37b879b8ab2331c21e461f82765a42293c79b0d5909a62599340834b090430f814d00861bdc2ce852721660d84134814321da2ffc0d2863b135909a62998b490b8a416c2d0854504d22e6caeb8b468a4f09042ce814d0c3e010c37b82172892331c5ff85a10a661bd4b92836506ce4a1c8af931b0322586a120c14d0c3e149c3fe86830d4e38c4253824109524f344aa80430dee59dc773901f0a66154c22587190dea16546e7912906ca56b48af4dcf86520c9c09f85fb2919149e0a6861f0a4e373c88a8d210e9e418c86a45278c3e053443e8dcf0b36512c2ac91150a4e3b240f68219203e41ac22784a5235a23f425c851f2b321ab26e7c61f0dae373c5a4908520b52d2631986411692151450b4dcf9b9e402c77d4dcfa4e621c443788531fd6373c7c5864115f20dcc5da4983a0b2260c56250b3a16618cc3208b2e9f5b3c24b314f999f322a9c1b78ac69f330dc41b98b829ea7066cab94dcf8c6618ec3888dce9df755ac7cc863b1df63d4c33d8b109df719cc54b4dcfa4922d82682cce706cd22ce6e78326864700c4017801f049a0c8a37cd4d30a5d187e021814d0c3e1be4459859f2896156488a8efb03da08540dd855920d644841ff94d3089e16ec27198029167167c386c6ef0802153c25c87eb2d211be630f95a70df2161c389861f029a1c3429985c50b9a331c2d081fd042a) (q (ReplayFast.packedGroup 6 0x5fac51442a786ee0ccc29487710dba029437e887b0fc221c442988391446298c1b782a7018d212e052833306ee0bbc37b9131230219d440c884b0b12597c535484b86660bbc05283770a521bdc8988675230220642c5965f14c11dc629486f706660bbc62f91dd06ee287c33a80a5221e21c443788531fd649245258a0b22525a9c524452986660ddc36e82ef014a151c2a287710a5247dc37e886f1fd627d4533884b0cea258485b4a67814a0bbc1bb83330ee214a44fa86dd0dfa21ec3f0854523ee151c75090b714ce258684b80a523ee1b7485b85870dba029437e887b0fc22582533c545236a2a7a4fac6dd0dfa21ec3f085450a7e46d456d4771ab4e1dc24b0d37903fa2ffa425d2a3295a1a2c34495d117391dc617786dd06ee0ccc29f85450a5202943b88ea10dfa21c441c884b216e258436e80a50dfa21ec3f0887110a620e48ff82a7a5ea50cc2369237054e59524b0c5b71a55212e1998377014a1bdc90191d88ee32e5c7699689168514a6177854506660ddc36e80a50dee477462f8b7b0cea1bf4438886f10a63fac29486f7249244a460a45298dba2dec6099689164d0cce1bb86dd05de14cc05286cf0ee2212c54b833315521bf4438887312c212e433988190b0e299ca1f852909d9258636e80a50dfa21c455486cf12c25fe44ab49618dba029437e887110e62aa429986cf07ae50ec4b0867514cd258636e80a50dfa21c4554896086672a5c3b883770dba029450f89f523ae19d41994a9790960bbc4dcc5331cf9212e3b8837705de14cc42589b915362aa436e80a52c222a5a554c37106de27c254dc53320f126e617783770ee231048e780a50dba14cc4dc8675152f206437e887310e21b3c0a692f5078e50ec533d7f92dfa27f24dcc6dd0dfa21c44b0c6cf2ff227c2425ca670ee30ddc36e82ef014a1bdc2a387710b36212c729943f19fe10f445585291d0242da425c2ef06ee14fc2a3884b014a1b7437e88710dee1b3c4b08b8b06de10f4bfc8ace92c30bbc3b8853303c9212e3b882ef0a8e14fc1bb86dd0a6602942cd884b287e2de44b0867b0dfa21c443788531fd626e2425cc0303cb0f5c0f288f28ee30bbc2a383770dba14cc05286f70d9e1bf4438886f10f620e47f587e1087a1dc472983c72726260c4258e0d1d05212e4c18e5307a2584486a8a5f10b91dc637b82ef087a1b7405286fd10e214fc1bb91cf0ee21b3cbfc8ae886ef1bdc6a186dd014a2a5c37e88710d9e35644258ec50dba029437b837713fd2a5e4258a6794921dc62e986710dba02943b8484b9b9e0294177884b0dba1bf443d87e11b46151476291b5014a1bdc1bb8ade9097368c17785450dba02946098671109528762c387f4937326e49248c0893f70de4beb49d7848e0f5c310495793f614ec4fb43778ce20dda425c5d30ee3400c11b8d4c86ef174cb3c9002867319cc65242ef814a1bdc1b0877105de2c845e68a3d0e0221c443d880b0fc20ce45ba83072b6623041ba8ab92c762f8c194928702463bb45f94339814a1dc41778a3d179a1bdc1b0833915720bb41ba832706520d9c1228da31d150ce6052877105de1c04438880b12ae1bdc1b083292c76048c5f18eed1cc62fca177c7710dee0d8405286dd0df621ec3f08339149a28641bb8a2d060e56cc1ba83271df6275c1b2836705de48447b643778ee20ce437b83611432212c50180a50dba1bec438880b1b46299c2c883270652091c1228123027e29f47768377022e29dc9fd8a709097029436e86fb10e258ec5338327048e32bc53e43398ee2029436e86fb10f61f8450e8a9b238a0ce442583750dee0d8490c86f706c20c9c194836500a642fa425c0a505da0e4c54b830715510ce650e8a9b0dee0d8490c87711662287454d80a50dba1bec43886f706c20ca41938053208a045c09f8237170a21bc3e48839185e212c85f93670be60d941e386c106ea394c82a833895372a6c50e86dd0ee21bdc1b080a5064e0ca412382451b4604fc08b836706ea0bb48db4a9b8ee2029436e86fb10e21bdc1b08327048e30bc6d18caf182d2876ad380a50dee0d843b886dd0df621c443d87e1143a3b1454d87b32c22050c5b08bb7060e56cc1ba922e95370dbc0a18bb6943b1b743b886f706c23b141938329208a048c09d8195182e1bfc6144771814a1b3c3b88a9b14621c044388aad143a0dbc58297f913e52c163b88a9b141228c455686f706c248a2556c0a50ee22a6c51886f706c23b144f98371155a4f9451d4aad8d0a19c4af2891b22a12a6e58a8771155a2c1437b836124320294380887b0fc23fd46ba8a9b060e39fc4608ab695373eec38088710d9e5fe454d4b15814a1dc45568b0523a62c545b486751cfe2f24af2868312364512582caad0ee21bdc1b080a5244e48a4582522f864e0d9411b9668a45348a4ad38ff4a453569c052963b24520dbc73f95e50b1e2f7a914c14316e12c16ad38b050cea35d2913caad0ee22c545b480a51cfe569c5e44e7f8cea59ba556c6f706c24f945564d759aea2c72556c0a50dee0d843b88ec5155a489c6d18e7f0ce65792913c71106e235d455b4aad8ee202947628aad0dee0d8434293e51792174c48d857b17854896042921fa7320cb2894d129048659728d0c08723aa4e64b1447718dee0d843b891a1243d3a963418ea4a43f4f9490cc6831236) (ReplayFast.packedGroup 6 0x39c46c7869b24f5182e66b824d045a33fc8c7860b0de9241e0d08729ab121ab2359c0750b364ab41d8833b217e278a305d27b19890fb653985a314f10c8e87991008623090c1ea8b1885bb3cfc0b98e6c8447088c306860f1f2d088e79c860b1e8906967ce8f9108f237aa03ad225034a0e3c92f858704465cfc35994210ac2200c1f68e230d2a5d8c97c87e91a1635ac7948f5d1efe00ec16e807519fa31941d883231de20c421f6c223064e21f435988030ac233b40d294212e7e19f418f9117073a1a9c7f292f906fe1fa443181d11ad63a147948fcd1fae3d747d38b37120e2cf41f687288447069433e82231cea0e8c3574223834a19f435781a5063e088c1af887d0ac23a7c1bf8f0b0b95088e0d28ab307520dd475286890d2a4be473f85611006088c43195aa9d4b069474fc67d0d4d3a0e79c84211e7933f667e8d6a9ceb39d40d24e7f86be39d61948053027e045cb7d90eb06d5355e5458b35160e1b4c41748a5914a3f62543d49916710abe333866901360b8a0d2cd57243e355c67681a5064e4f041d8915e834b355c3598561100633b4b9f8d11064e0cb41d89573096a39d408b83ab1a1604fc1b1804d055e2c1c58981a5150d39d66ab86830c0e386c2ee8e49adea0cb2712ceff1ad605bc7564dcf9f7e3ee421c8d52950f2a1c50344b5862e12d2688d11725920eaa470c8e12802344413c8f1291c33cc44708f069aeb015468c432380aa0c8c1f14b1180aa0f8a543cb0d16222a1c58a8b089aaf355c1d88d75225a4f026bac3b11aea355c1d8912b0d5e49141d083649aeb1a0c7da4b6996d2102202dcd7504f2016a6bace2502d639d26abcd5706be1584c5d8d57073a0c5c89d83649ab70b041b54d5786520c944508d3ba41e3ed2695c27d1e723b447368f411e7a13fc3c34cff80a640b436689af0bba0932188cb37166a59cc5a040f581e6082c3c487391c1601dc01e8dc680eb03d413c8311227e01d267ecc651c9929c653885a314ed335e85390a9074d31960b590de988300bc00f813e97ef0cb4ab980551d152fce091916a97d73ddc13c8f4d08363d525f3c2bd2b952f8e90090330ec51d5e7249432841703cc10541a183421d5a5e6c5c510c6055e252815697971b2c3648ff8970b0d649298d5712ce1bd4b884b69894a171254dca9b16d210e42158d3a96d3351c2168f90966332242d18c949643335c5904abf9ab62afca148d40865f4e64042832e9643351c7ce84211f292c667848328962b164409483cd29c24e52582c5910b122bda55fcf89082a34ea3bac6d10ee92ace193832900a6406a556c61d06a92a6e7ce8d4108663e3254bc6d30f8e20f41e685f10d7e4b0a546c5d120852a062a9861a94db26249ce4a67aa421bf251ec593153d28d65cd8545145128ce2cd84f511e6512c77781ed213514ee2a3853b14d928c63389502945b164c2c58aa2943f2a442c48a8c93f72afc2c68c1093eb3b34634858d15bd27c6630859115d1272699a88f10b1a27224b0c4bb03ca0edc2c147718b5a48342608770806b123c01a41f18b1e07c2467c19b06d5232e41c880b0be21afc26c484b8a6e227a40cc099012a0b5226bc59109ad1e569fd920d0b5a44423b8d4d3295108f61e5823c8b0325bc67e803289af162456144cf85320dde1b58e2f0bdd0cce82f919705df08fc19642a7995e303a0f2c4bb0b02414a07cc2ef03ca03e451e853f0a8e15145f58bd717c6166c729870d287e0f1c5fd94d717ed03e60f282ef0a66029436e82a7149a1bf4437887b1fd61f8407c8a0329ce518c0fe835c81f3079415386dd014a293437e887b0fc221bc7f588cb119e067c1bc94ad28c6127419996552fae03e417081d921950cce15381e5149a0dbc7628a2c854f079417780a50a8a0ddc1538c1715c6080c1b889fa854f0ddc15382ef0a8e079436e80a506661bf443d87e1099e46d456b44cf9ca60f1c2cd86dd014a1bf443d87e10e1a50fc54094d7236a2bea199c1e518161c342cd8e53186650fc1e3833286ef0bbc2a281e50a6602946208c170b3a0de41bb97d703fa17321bbc1e505de15146208c1706de3b145cf4333a9ae30ba153c2ef0a8a14fc0f286dd014a1bdc6108c650dfa21ec3f0843d236a2bb20f2c0a5054e0794518833306ee28ecad389f322a21e521bbc1e5054e0ccc51a80a50dae0f3c97a4333854e079451880a50ce631044f9837109ad079615382ef0a66029437b85470a8a0ccc0f28a37178628cc3398ab106e232948cd85ad0982542c1bb8be083cb0ccc17785470a7e0a9c05284cf0ee207942cd943f155e3a7c3cac371067107962a3853f0a6607945e84771978a2f04294c59b287d133e19982ef0a8e14fc1538533014a133c2948e53078e1b3c36b86fd25ea21c46ac8ab68a5314fc559859306e22f9c3388ca4899f2f145e08bc91ca61c341e383d1179643543ca8bc686670bbc2a28c412b4e0cca1bbd10f10de3fac43888530d1653eca9c8ff108a2159490694ca86670a9c36b8bdf1d8a2db4b448b18854f0bbc1bb83330a520a9c3b884cf0dba029437e887b0fc221bc7f58aa91d49133e36e80a50dfa21c455486cf103219d485b915925ea133c7b7481993e228a451186712f450a9ead382ef06ee14a43b8884b0dba029437e887110720a9c4b0836f0cea20642678589272616dc53a4961814a))) (q (ReplayFast.packedGroup 6 0x16418d8383065204fcb7d811706d643ac9074433863601d402c8fb50707153418bc59b0b9908be02c832682a734645598aac80e34644194405980e2016443e807502173694a2440f59c9a46ac6b540af845e2d02038c05900e201d488282170b3a1724283850f0b66497c762805910fa01d41c1894f2632042c0c880a309bd01c666380599b72016405781d1254e36e405781d100b214cc219839d07460c0c43e835f06b201d427b937701ea08dc853824b048617f42fd8bcd0e3260f428b858709ca4b142ca85bd00e20d941b3828d030a054c18b901515b10c5e70786cf1aae07ecad04153862e054c88d8a1b0c7a2a0a18bc3170c8a2e1218bca950c722a620a9c1530c8a18f45de8c79192e0dcc04f889082a7054c367863903f62c3a0a9cb4d02a62c4a038cdcf1f9e3f040078093062e11640388a01140a51b44f940718a26390c6a88071035237b46e890e71b4d144e66f8d090352332222cca07143633f44f743178a4e11ac6b340f5815e36e407a805883a313a4b7d40f59c364ab42ee84e51c9102be02c95dd08660e7402c91e3015e090cace8364815f570c02ccdb9086601641ee84e50e3202bc16496a2815f36e402c94f307b90166219831b08660d6402c90a700ea36e485080af0342144c284983d205a03d49e78e9f0bd503d677584b4815f10cc1ac90f3064a08dc1ce83a306060d7c1b28367062e49149088fe50cfa1fa435382fb002e10ec52c8a5713ee28842e88373013e116202cc433063601d42198db907460d6418b831f015e03d40d085130a1214349e480590b925fb490093ce80b310cc43e8075080e3bac47e805919da450a02cd381132e04f402c40f588660c7c0578075073a36e41d1835f06b20e3c196836506ce5df490881170a9a33b425a8fe524be1fa4bf69747120e19840e8801701ea09d47928f2708ce3c8207aced901ea3b640b78e769b7310cc1d1887d1b7201d26e7c9071b9e2b54557946d15b1373e6e787011c1f310c52e81531729373e43888770f661e8c1438dcf1bef0dcc04f8f1099fb19ec67e4dcf972209545b54db98b9636962da85b311f935a673482751dad358e09e8d889aa33bf42108ef6887737dc0ba816f1c2510a643191bd016310a4058843b085e10d46a844338866358c1cf86af0cfa0ec48a04d67800e5c746d34d63876210cc43e950107561abc38b86ad021624042e44d558d1e339a67fc5e1169d3316c1e862c979b17645a74b858c7a2c025b4c5e11c2d2d3e6b18e9b006525267228e3b1c71241e583867b19fd1e662f0981888670cb43cc807508661534b7d95c288671e641ac8075120e4644219490780ea1e641d5912f086510a60588907086210a46b449079aaa10dc7de4799865a1e64676807507621abc33e91432ae6457c7528117278216b46bd48a1a5462e842a18a2e8f33166c92f80751ca64d3c7be91bb07623a922efc02f07c5149e6b48e0f1df9137e4cb925f2a791286341860488673e0c70d442d9b4a1e646dc4311865a177c2ee80668163373c058842b085a35aa058cd6708663f5a03ac0752b4e02c403a8311094259641ee44a180ea1584ad392591d8a5a8a201c13b07b907e6ad383dc81630c44058925f00ea100c1af8217268a4a1445085c903f225242508327065241140df8cc4880701d42b095a726a604ec92c97af042e5b746b886c90d9612f45a7871922f2172405689e52b16149cac84311998e01d2058c59d00eb489403a80b10622139495680b108060ec4b5143118162100c02b8311064a01d477884ef097a4b1a201c0b100ea53cc03a859b01620c4443e835f06b20cb41d88bcd0b8a17340f683a321561fcc4838e85255a19bc13687e91a1633fa058c31110fa01d405883250b36497c2798d711d990906b8e8cf081630c4443e835f00ea39d405885330b3623cc92f86c90d9612f438c87f50cde090473f8f752b161fa467f8d0b07461732120c53316d102c603a831110fa39d41af83591de2497c196813d1dfe137c12087f52c2202c42018ea3170a1fa437a8cff2e6a342c1ce84b526360d925c2d25f10fa241c1d1839d231e23f42e48fd52c85241e356869b0d3a039c10c810a88071fd4188925f06be0d647528031170a1bd42018f29120d2e16752931b26323de42f74907a4be100c1ce918f1faa18aa201cead0d5a0e7c1c2869b0b761722120c24107623c1a120c0751de20cb477f84df062221f40d08b85120e3a8c905840304813c1e1888ef11e0e241e0d089071e5310241d18f13894a1722783cef124be0cb40188ea49dff0c4403a8ef124be21f473a835f09da1c643fa86c90d9612f43378b691cfe3dd4ac587e92d9a33fa778c59b00e9385e34a8d8d1c2e3c3a777c05707c13b36822868f1fb93ab61d585b906cd3a96ab991430bdd39fe1b58f791fb939d673f8e749d0b46ec741c32d09d64ab273fc6830bbe181273ac6830c0a17748054cff960e2d04545859319fb0dcc6524b6996d2218a5c2c31100ea0d7c5c281a099af08e44174c658b263902459d4f507021aceb42834e862301d4188860b8cfa246a188c311064d0c8e7418d1a86230ec443e807506460c44b51432380ea166c1d8832328764ab434788b286470ec403a859b06520c8c09b813d0d66335c43e855b09be604412690bf0c1608b434788b3075a33fc10c85c10dea) (q (ReplayFast.packedGroup 6 0x172492481fd16e628ac0328ba68ea7051433e87531d5940ce6208123221e21c44058f572ad645b4776911b028a439c2f59032a2372bc41b98bac8f430c443378527251a0cb40918eed09c11d4e1ba91268b4b1694356418f86221bdc89486f5223645f40c7912b07ca0eec3a9418fa89221f40c785af0b3a085c92f87a111fa5834356512ba8925b74b0c9322a10321f4052867d0a024204353512986220f7461d911b86220cb46208f5ca203149c2a286773081439e2ca97e6a1bf586498f50d589764a92865c58f166942ae0ad8746a1534ecc2d98904a14f165c0cd8960a137176c33f866b22ae5cb27e5c9e329ea4c9c7e550558de61aca829c2170b3a4e2a80dc38113c63dd43594fcba93e0d3a726cfcb2e11255e4ab85470a7e2b3a16bc10705ad382610c837e9b2312a42e24621a3de014422b44a18b261212188c4a1265a0c4425086870c0e1284310832d0d0e405402a8e8b06ce0dd47f886890d4d18861968687265a01bc3108e4d053218f21aec367253e0dd41ae8f4a97ef38241b344a1894221f4188c3111c351ea614f8e70894312846c895c3064e0cb43ae87a917ed3a0e99395de8f5301543d48e8b2cf51286741832d027a04dc250887d131136466c8901b2b8540ce8878877109221c440586f70dea2fcc532c6f7146e4a4490a8a64a03733b4a108bf69b231bdc6c8965c8d73151444f457b8af6151435c889ea02f1b5c85b900b8cee402a80ad42101493fe6887887110161c3c2938ff92ce61afc33d84d9079e2e923c8c1fd06061e42805c67b1619349e507981514210fce1f9828304ee349a7fcc6fd2ce621c433d883906da2e927fac6951e1e3634bbe90130c5536466c880589dbf322464a8edf193d334e8a78f8c97c71b6c669499d933a2f8a7eed39d0bd23c226bad121222a4e623d4c5db1aea1ea27ecc68105c6026431e42d3a1f645c41694fd7a29e3d727eac72b0b993f3e22a8a78932b26549e786689f9b2a6404f8b129f83395c19646318bc218c27dfcc9508aa327a7dec36f056a5a0cad94fbb86e200fa6cfcd9f28653e9e7d395729f7355cc68c8fe69f4f34646734f9786d638bc6734f8da05a481a0c9c7232b7902de2cc8193016d3e269a9813b1ae20f641e882ef00653e0e3cd80589eff115463d4f798ce65cda7bbcc93291629f2372c6e504aa18dcb8c942a9edf24f4a154f6da91628ea7aec3e52e920cb27aac685062a1aaa7a6c5930b162bda798c23909bd3ca6643936914f93c9ea1283268c5f0f3c3174b19864e08fc58c4f25942a2d1c5ab8f2b15253c8604f8baa9e23090c49f4f07913e2e6250fca1f0b1a16445a2493f931224fa77fc89f15e13bde8f180a49de34e048494ecd901a3b326b9c21b021235cc167499b93365c4276cc29d06ed3b5e63d859116053b36aa184d89d930c0ca6d4659a5d6344a31cc6390cb13a96368917e9d471154a2d4e9b8eba355a74ccba1013e2b9214dc29b0c793a161e78e989aa34e0409e8d509cff199c33485e708b939d6a4680329cd30cb494b81bf08ad395e8f7804d08ad030601d80c09c9b0f547844753a29e1d4a724c5cf24d9391637d8871101620e4b338977191604b463b46b38d660d9a721c37f0ccd1e7e019845b0f3d38eec0a91669c733fb4924859315f5354699a8d509c47163caab4e178d72137a709c5d10c29383e70785910b1a2e62707ca9f0b122a8a6f6cc130a8a29226e7ca271dda288a6dcc203036535de33b87149ad71a542f095c69acf19ecb7e4ca798320dbc5d0466d813e329a283c5070cda2e1a6afc9951b1e57d497892529aaf55cc68c85ee9aa30b8c7c7466d8a0e19b268cc0e1054638ba681cc5d08aa314267ec3cf294e0db2674c1951d9211825e6c1f506cd2e7e785826125252e169228530960b14cc0a14949929205ec0b88ce89293340c0b98e56802f252400b816b0ec92ab627489fa8ccb26548d38664887730dc1b88b02848310ec1208cde9553405c3574a8d959a0f3c5694a0194a20f3c52b49fb98822c424f9c13d09c9253e0ca8599098e116c2c1492d81ca52da448c6b9111d17d62e885f48f2724f44964791911e401c34485a11c46171a336c3711555149e33b85268c8b19dc33d8b8e8c7b5fcc168463987960f2463a45278cf62e6a289cb0518de163457244d789ae27ea287d1f72391141e1b9836f1595139646991ae89bf1b44a5f44599552475a219d211233e0d9a1d6cbbf06e62c0a1d3c4a7093e19b21d2d33f0b2216244fe43859aee0e921c1cae106e62e72189cd471dd205bc744410b870a0d9a02cd22500b101d6900852c80e3142c1aa405980e201d402c934502161e4a117c327047e1e420e2d1a710c5054e5dd8a8d173d01c602c807500e25cfcba0833b038a0eb40a9822e83ef15340fb41538de6091c1899843156613148b781530e8d0c4e8d88e52845f01640e283a700ea01c4379833b2e825cfc1898355045208bcb0985d930323462189c0752e7e1bcc19d8ab30972394c9ce902d0bf609320e2c07500e21bccb9f805907060e841088313038a394c12391b086271bcc19d97412e7e610c68c8ab3004e0d5499285d91abe3ed42d9831280e301c43fe83b1045f016411780752d46394c7da407180b201d418d887d0706084447e80710b6639647da92ad0d06170cbea852e870710cc117824b00ea) (ReplayFast.packedGroup 6 0xb8c22c91d12dee062c8ae8f8f068a1f242724209944608f40fb8065054e368c8e288ab04124742153c87d14462584196823d027a4e040fb87130086019472b82e308b2151c8e896f7031643548ae423d83ee288c4b0832d02461bdc389804300ca2c3c62f8fc10e0215ec43884a5054e062c90b8c1083ef2584196823d0d7607dc9ce887d027a139430d823306ed07de4b0823d0de60c440fb454791563e641e594d6847b288c11e837112c20cb40918711008601941888c41161e0f947e085470f321294887887110de214c7f5924909562b823cccae30f1e280a2a3c7990ba612944fc8acd0a8e552a3cccae311162b5a35dc32d027a4e0425c86f310fa0baa11ec23d12c21bcc511832d0e22010c03286bb09724e0409e8e53078e0f446a4879923464c0c61947998f3225e454f46bb847a288c4b0832d0246010c0328b0f1f822a041bb828d0af612948fc968b221d12961e784a50d764bd22bdcc17159215ec5264b0f88b21e3c287423d92c21bcc18881f712c2288c38987110086019411e91dd29be143c7e086d725ea305a584c5a306f9212e36d884a9563394c724939c89b30f3c26c4aa784063f4a54fcfdd269d298e11c82b8944725845318a9f147a21f41969381027a162c2c986d7144646645489689143a2a8a511c043221e21c442985930cee12ec5118647078e0f2c23693551ce653ec56a4a9f8c16298a532c09f26f5298e531896100862554106c587041a416c36b96890fea2052531c9610086378c4aa4a3d8cee28d60218ca494473524021930300862bfc88786f110e233647c7435d86ba2a8c55386f10bc23e3a500c59314451f9e5008a230dba4d2429986cf10ba1f643f383790f225952511cfe5152928067f28b1e92c73f94859496180ca35324aac6771949239e1e58c3e90f30f2c50048218cf62a9240ac58f14791b962e886e48fcb18dc61c47c98bd21f9230dc54d0c351ebe2cb896083cb165c0f245a783ea169a11ac5e504691e8634189548f2b091c4b1476b8b125a7a3a9c87d1cc51b0629c8ef88d731634410468d81f65342310c87d1219169e7e2976082bb17940ae452f9cfa3472034c2f300d112962c7868c857f040c15f437d896e47c21aec29d23de188472b801b01ba530c94b40818102434422e4209879647b2032c06506ba082497080a486f704cc196435d80ca51fc68386891fe20dd4b9e857506590986a3f86890d2e3fc41ba973d04222422104cfc10149063e340891a82a7385c85b4065ae7e054c0328fe5014900161868195000a0baa032c05910fa1d4c032818f04120c44130887d0b3a085c887887110721b5c02c925f094a17341e385332726227c5a54261a21e21c436b820d202e39048c386b913dd0826188900b161e2c220c7c06506220d7458640ed82962f8a032c795221e21c441c815300b221f40c7835d26ce0f1c29784a50dae443c438880b0f42063c11c90030d821afcb44832d2f7e0194720858724be416a032c32d024610cc02c910f10de1f241c789f911ce2ac44748ae304c214cc2a98adb029641c40328d9517c60dec1be80ed0412169c8644261865a0984193452f82a6063c1ae910f10e220e41e7936686bb443c438880b0f420164437881506220d745ef8a630a5e331c299855318c2084c634928706ea3982297d16d085b3d5c652435d8b1e054c02c887d221e21c440587a106ba0c4466385330aa6167410b832d0e32048c3a58bf31c761b240ca8fab039651841b5435da21e21c440586d706223d5c1968ca50866048c1b991650dfe403c2a28a651dfd063e887887110161e8451a8b0f146a443c43e805910de20545b68a23031e085c2ce8cc70a66154c5cb821317324a340ca830d0286072c1b5800528c23eaa0c7ca2316da443c438880b0f42016443c876b19da2a7c51e832d194a10cc09197bf031e14cc2a98b97029601940bf81fd035634446ca82751b2d063e196812308660c9c54f8ced1446016488788790ed60d740c78a2508021bbc296852f1c5a12bc2d087ae831f063c688842d1ad206ac0c14b0fa21e21c41e7858f2bf2232a3d0c31122021e8251ac87d00b2443c438880b0dae0c445cd8a350b1e1e846528b0f16e60f1c2524b73abf2136a587c31114522a94196948b26d210cc88d8ba514cb154c71e4a33879e17e2515cb0d0c662c3a0a9c1530f2b016443e87538ab20cb44f983270b3644540f693c1253e0a7c2dc8e9319c115e6a1d8a32831f0e8c9e0977d11c1054e0c78153014a19f402c90811376033c0718211065a3c2c89e8c410b9660342254153831e054c43e8059094a443c4388311201633b41068327065a32948c3820d024659cc40580590af214cc2a282611a4e1e547d34579901632bc79290e716a1054e43e8059031e443c43b884902a612941888ced064e15e4196435d808e3a2c1ae45798a6601641308a6521ce3e9a130c14524be0d742dc82610b95054e43e8059031e054c252c59d042e17242d08f4b06ea441418f905303e623f4252844b008a44f4b6e4153a21e21c440587a1062233b4193832d1882048c887886f102a3fac43888531016016436b86f72066054c0a2925f0ea60e8c1ce836704c2172c2a986f5204a1b342e794e304723c1c6e791fd1dda084c5cb41538dae1bdc7d385eb2ae6165487386f51c8a1b3411c857902a6)))) (q (q (ReplayFast.packedGroup 6 0xcb25a5c05906c21a0c38292c10d8e091c5a5981f2d8a1a0c02c8faf06421aba5a5c6832582091c02c8b4a96e734640ce957296db44e4953805923c62d2eaaa96770ff9247666d85351c0a609c101891c963f1bb43844b0f8036473249dc6c912752b8e2cd85c895c33fbc51744999e7212647a04adf80863fc2526cb6516ce17545264adb981a2b2656c8b9515730c1c4174a038cf6280a070c6ed04e20ca409b80e1064d08d614c8234954b15748444aa1a64e584c1b24a9f8de642ac0194a959e023aaa546c6f32de12a062c78c42949b2d545ae8b0916cd29263769442918f231c32840a98baa49a2027c04f015128ae82e8eec94470f1c7524a039436280c54c476784521d9a501cb550d822d32500c1371ac51ee637887b893f34e6c28b851d08910ea61a79701075125e63f486f11e1e25e46c649c98cfa0dfc35349b587021fce7e586f11e9d0cae3f9911484e30cac1948271134b08fc1934979a0564f6a195c97b12f20cac23280e1aca2428c98a835301c205824bdc327065204e409991792ca125e63ae827184e2584c75a965084e30d4c1a88271004525ce1e78a0e92df490c6cf4963aa261bcc80d4961a77e118a49dc6cb1d51239ea5284d8913b1b442c7862e8fe71fcca25488b82b626d2410c3dd03411f9e1e788e68c7b4c6c31e47b9aa3a0454b2847a7898600ca3ccc681078648823b3d4f9264a1aaa3a1d0a306a91a8e07080e30d451c7e1c0835084c7098c4bd46bb96d21fa2350c59d24bd1a66130859d042e42b22fac74312dd15ee36598e28af31a2c6cf45478cf23cc215fd247057e139449686210d321ab222bc3612fe10afe14e8e3708ae0d9449682be89cb0a7429842618bda098226dc3c70be9129614e97270d4214c21c1c681248e0a743d3431b84223822130c67704c20c6c3198641070603e47f290b306e22a521c1c0f912c628043f3431b84c20c6c90b80f9041208dc36b8d330b9e020218dc26101f219f448d826101f219dc104823722063f947e38f9912a90986104823704c218cc32080a50d9e0ec47f2850114560c6c54a435d8ab215e218dc303105d020614e9297010238bc017819c84c30d7436e80590cee082411b8d330dfa173c2e98871107217e41e383cf04c20c6c0a983b100b21a3c8228ce7287a477c571431ba0b650f48cc4261a20619f492f8fe52d8a246c2c3815307060c6c13090bc86ef0ca4bf88376888f25dc7a3883686bb08241ae83b11fca08dc36b8d330dfa174c4388ab918ca2dd21aec2370dae0d7433b8d332206174c5fd435d8dae19f448d867722061bf45f08871079e5be2104c44700ca0c440fb835d04121c4c4c1887d065a3f0436b812301f2029437e887110de202c4298feb09b60dc45748afb201e062c924938100de2bc42528af889b7029436b86fd10de3fac4388853101603e4196812310fa30746179169031649249c0806f184a30b4252d07f0c8d111e032831103ee0d7425284db01f202942238a5f0b26443c438886f10f6214c7f587e1242e297c7ab84bb2052272455295b306ea0d9c03f819b0c8e38e226dc31103ee111c3058f56888f111c4b044a580ca0c440fb835d0412227426d84a501f1136e367885d10e2307402196f7149112964b18ca4888f010c652835d92c219cc10481f700861c3c3378311221e21c4405832d0246111c2528fc11e520d72252c6d70cde246c7fc44479236403a1aec91b18e50d16228828d0cd50a9e337871110de21ec7f587e10e3e08f6aa783928413082411e82a7068a0c440fb806501f20d74052832d270232941b8887d15f6443c6b1887110de57c457c435d8c36297a1a2c2a7047a0824196812303ee0c447ab80a500ca03e4652910f06e221c456f89ff101615143dc84db15e20f245408a8c854f08f4052820903ee0c44388866f0e1e19ccb088afb221e0cb4438887b14fa048c3be87e10406230476481b8847b07dc0328311047a25841ae939d088e0d141534447a73a179c4e48a9e86bb07dc1888f5712c201947e082a78086260c652423d847a12e44b0939b054e0d1603793811fb10a9e25c939b0bce24ec7ee832c847b19ec0fb8311047a05147e08527175a3d84514423d83ee0c4456f8821206a485c19689a515e108260fb8065062225cc44e8209097208f407c80a5185e19cc8878ca510e221bc4c188531fd64e0403792490c8e30b211ec06503ee082418886f7097225cc9a78d8b026e0b8c9cd965c8413019418881f7113a304c10480f9014a37b43808871065a202c0918eed09b630941e48a81180d08260fb8065062208247e089828413019418881f70dae304c5628a492eba522c33d8c25242e2e020fbc961144601940fb8209047a4e04196813d054e368c43e837106de1c4c3888459238a2a847f4818b10e221bc55188531fd612ec92486471f310a9e43e8a2312c20cb411e820906e20dbc0fb83270e26019472b845915423fa40c58aa306ba12ec6a88609068a151c3e491ae847b288c104837103ee258419681230e26010c0328b0f1f821e6425289f915b63fa40c5921715b90826153820910fa288c4b0832d047a07dc02180650ab2166c4f984e5099e0a64223943b1ae61732272c71308b247148e791d12dee174c0c594e50ece4572153c20910fa288c4b0832d047a04f49c081f7064e1c4c02180651cae) (q (ReplayFast.packedGroup 6 0x3e2120d0010e01026602b83d7217d003e32f822b001e497cace87fd1f4d003e38b84eb0cbe5404115823701321abc353915f1fca4c94344905705f61a5c39485330aa6170c2de91710fd6112c1e38057217e24fc1e9800f11fa065c085400f8606161c14690c704821b24812811d23520d5c00783751fde19ec733828e8483161c14686cd0daa1bd4120836706ea5bbc2d38d6500860ad457090ff1d0d0ad62838a03051e34ac24b8d3f1a8a159c67a42418dea527c2f7800f0cf61bd436a828f00861c04120887108b25892147d5410a0e0ad43da87b1101a3fac2698c6f2b0a319a007c00f08d255042838ba115560a3c51744698086090422c8ca4801f0cc42b490ff00862a54234800e8ad30cc470187410086125c5d0856917551fae21f9889003e43aa394c6971fca0264394831b04a6041c7d7844d0a324afa18dc69711fa0c6c08581f30b951ca68b88d1289d7462c27587170abe1abc17490df04a513ae95684ea82a7010c0a9470587661bc47fa44eb8cbe08ac27546e782e205cc68446b58e4642fa32fc22b0b3a497c8af460f8b163f422f1c6d32a451606368867b10721ecc42e936708fe0aea29ac4010dde1faa18bc5ad0b2a171a077c0ef20cd02be0578b411dd2029418b804316d10c5e0578b41062e2cf2057c0af2652156c4648b37141a2cd458b85810296386472a81290a6a5a1454587170391160658b8a0d0d6a2cda29ac12913762a2a18bc043014a1fa480a94250a6a478c76891a70b0102be18b870b015d16063078ee2815f02bc77245358cfe1a9a1f9c8c918b509ee0489360807b00f403b97db01e63b520e8c2cd032500fe0e8805906c214d4902803f07e61ba42ce8efb04f617842f285e30d9601642c0830f1a322e1407287630b4b5a1cacc862a8a6b01641b0803f0dd216943b192012b123484bf685348b4b00fc02c83610dd20fcc5e586cd0bc2016477d862b0d361a745c286850c421aba29acf130ec513d61838fbc87e70cb40e8c05906c200fc0e880590dd21f3c13d887d0e9509ee36688cd2b15074643e832500b20d8401f86e904f607441f99381027a266a1f9c3f318822ab49cc84f50e52208227ac05903421024ac480e51281074619281d12b9113ae92f8fa687e7425c4028aad19da14cc9cc812300b23f947e184f50a6a0fcc68595cf0d590fce7f2853300b2445c3828685230a485c18e80ab07e613aa27aca4114a629447dd89f687e70fcc5578acf15a2209456b44eb99f63bcc77e84791b750fce1018bc1180630144128c0a84f701641b09193007d09b62ca8b9f0b9606362dc96c8807f01641b08b4b007e0c94136818d0dce167cb51855b09e90636136803f064a2d2c02c8361031a1c0c13d418d807e09b4192805913761674762867d03262e140c6819501ca16ec2e2427b93761674762867d03261194850819509963e32136c05906c209b42ad803f00b20d8413687030ae602145a583dd03422d2c01f826d00b20d8438188a5064a0fcc4fb8a4106e209ea1f9c05909d60f74042805907e6005a275ce5b29d6034429843f385fa039406984a30a62094c356426d807e2d2c13683f30807368cb5143f3807e0c947b8826d96960f7401f8085016200fc4528325010a2d2c02c8be107e624744fb8a4106e209b21f9c0591a421d3cb6489d10212169217ed3bf08ba051422f427b941a09b652b8a590c6e0bf201fc26d24b2487c02c836104da156c13d8863007d09b65a5826d00b2487c01f8ec51042103c97c8de084db09b4196427ba4a63c6c207426d807e2d2c4fd8c41081a4e640d0403f807e0cb2087c68505ad00fe01f8ec5021e00fc90b826d15162cd45068b17150e2cda136c10f188200fc90b902500b20d842068ced04da4e6434287f51696342c18e80ab05aa100c13d8375248e0d9c5cf85ef0d460fdc38d96e307e60de451f8bd488071c0cbf686cd0cbe17aa13dc03f00b24e640878ced04da342c18e8303242e5d945a588050fea161c7e08b9f1f8609ec496960d07ee5b8c806837115aa1a2c56b427ba73201641b38b6d0bde0324351827b07ee29643458a7085fb295c528889d14b109ee4a48d691a95043e6d1803f865a00fc5a58403007e2d2c02c8aad13f613ac8dd864504da043c59d8a8b141a2c5c59286d106f20bda087c0592d42342ca8a85cc807f0cb402c836104f61c0c2998b4b02464e6408788e124b219144dd82fd166a2c9459b836f0b1e00fa17ec2fd0cfa016468590c7118643b45e98a57188a31344128c5491c301648288805212e1914470875d04da01649cc8d0b0e0b431c94985ef028a56745cd427b865a09ec92c8b4b2eca1c145f0cb35141a2c5c59b872d029614e474b47058e0a0bf6bbe82fc8e0b09ec02c859d243e342c86385cd03764a4a13dc27b065914d629a8a8a84f72d2c02c83610e0a201484b864511c22d2c322805906c24e640878705212e33b413688051156342c13d90c70b9a16542f792928e0b1c1436488f291c32a2c5068535962e3a3c592427b83fa1d3c83188e12a3614d207ac59f1ae1016e66780f500b605b40bc8ce504f6338a02dc05b1a4a09ec69a40f581ea05b40bc8cf08bbf006c2ef4b9b86ca0bcc2984b7593de16445074b6d87e63ea216bd0fb05ae021a5a5c683137601641b08b6d16961c0c0e88b75065a092c8fd4b75a216) (ReplayFast.packedGroup 6 0x15642a98c79110e3232295c5cd222a14cc6be8c7889cb26ec38b8683042e327424bcb050b9911be55c8b648853246c63c42fd91822a0a138c4e5248e0c04735426d8cbe3c3a0f3c4b9111660ca0e2c35b0dda01647ed936f154a09c20d2c379162d03562e281c501aa422c02c85950b3a172c13696c90652527c0f3803f1fce1bac29540d5838a01640d280d50b8a16742e581fd0d12303456c82fd111a2f6217ec96701aa07140d28c430da6016460685c50b3a2b641b88b410b2a161c2e581fd05fa0c9c19482370b722b241b5836727ca0a741ba8f7922a90bf60d280d5038a17142ca8c5112ce310c02c8c0d0b3a2b642c385cb1a421d3c52e82fd06ce3ebc4e842fd82521b4c1b881fd06ea07ac1a082f7072a242417e846f0fb2202cb6d41c5838a172c7d282f5263e113425389d100d20d9a0e2c5cb22e6172c890832c834b259c2e58413038a3b740d241c58826172c21495c51dba0714ae144298826259c2e597e9049610a20d2c41307ba02c206ac5c50e2e1abc31085cb0b8a1674104849712ce0bd498f874100b2478412981f7047e09141ee8b9b00b21bdc02181a5226a200c77a902301aa270a3a0d31f0b9617142ce820912ce1d0498f85cb042241ac253887d11f918862e2859d0412259c2e58fa5263e18843a0821121020e8c7cf4741a3c207dc3a09749076a45cc2264741a2e6113a310c05923c2348431082088e6731bc1e48c508c63344c32c85c50b961674690457993c60a8443e863115420d642bc97f08e3f0e0482a871e8c63178437897df10fa0e041ac90270d9a236445d45a787020d643f945798bb60d64b9f8951116512a60528ff088e7016407c42ff80562d3a157d07d2cae093e01f963a83ef091c188410f81be1b843f4810f0d1207dc62d86fd15be21c442982ae83ef037c37087e9049e07dc5a08b3f0dfa19c4af9424f98ae315437e887110de214c7f58fc3249107de087868901be1b843f485d103ee0bfc9a190030b462254338824e85ff31744b786b283ef043c9e686a325f21a2406f86e10fd208dc043832d004611cc62e86710af207dc6b682ff09524e8a2bcc275106213fe422884910a6225c92444738dfa4d0c43b9533109209d470941f78d46342c3528e3109520cb40118d6c821f1fa402c81f709fe30345a08c5b18ae317408785d1172a0dbc11c9049298211cc3ab410f8fd23e8c5a08c5b18ae3174741810f06ea0d941468d9f046e0cb49cc83f6821f2d043598237021e0fda27fc7e903ee3e8c06f86e10dfa2b7c9a1887110ee214c42482af01be15e462a85d109fd15e606f85d509ff184c27f88a51d610abe1ba8c532e1a31620fbc0df0dc21fa423486fd10e220e40fb8c53167a3164b44939317221a1448d87e683ef037c37087e908d21bf443888390d162cfc62a942b17260abc1ba83650d0a26ec84f82bd03ed0abe7a585a3049f485c62740df8af20dd459b824f188e169c62286370c6201644c58327065208dc02980df06d638bc08b86b3189219f41718e43055e140c3448ff101c2312a359c68b0ce2111a06fc57906ea169c6228631049e576c623828d2fe2037c6244579966e093c62385a7188a18dc318832706ca08dc14697f10af231222d3c63127ca01645c585a70d661f3c3a045a78e6601646018b37049e311cad987db214a21cc2d34741966e01646018b8b060e18c41278c4717a2140c12a92d31e5d1ace1278631064e090c5508733166e311c35989a717a11cce02c8c030c62093c1ba837917a20d9499386b28c630164601824f2bb62cdc01f835b1896294c02186fd10f61f843188311048e2e2c18388c12b4e2b3a318c24f2bb600fc1ad8c4b00861bf44378feb10e2214c41c8b37188e3114a158b8b0c624c041ba924706ca5c2c6244631849e311caed803f06b6312c02186fd10e220e459b8c4528562e2c344868b0c623122394c35b007d169e80e8c4a849f093c62285a70d121a54624870118961b5c0528ff10dfa0dd443888532e191c06374865da14a1c02127c7290de2016459b8c032b362e2c18390a51896010c1888237224a093c32e8cca8e53566c2d386952b8a1a7402c8b848c4f0294a3d45a78b4e1ca402c8c4b16d203e22d3c627214a312c2d380430e811bd61ad85e10de20ca486187992c5a014c73a462798921bc402c8c03166e262c8528c4b014a443c36b887110f620e43f08741188a5a24a198b8b046e0cb4087832714a61bd419e873304120094378928701ea1d2c186899d0c4d1d06378805918062cdc2ec959b062218a45c58237049e55f2394c6e90e0300fc38346f5931618a4694874b11822b3a2d3cb3718963114320910f10e220e443b87a30b4e2e2c318d70528fe300c7358acf06e22a9c52945a78c825f1c11c942b1892311c33e80590de218c4601824f2add15a60b096b902bd13ae34186a709464ebc9fc928d2795134e02c8360892f0404a75446998b61a2c62e4459a03e44f47f0444b822a453c4d742fba20e621a120c51502c5064e1b7955882bb057405286f700861a6478781410cbe59720aecfe5051e1bc407ac13b1fca0a3c2cf85ed26a658ec19680f50cbe064c0a183652aca14cc68f9115067a5adc0ae944b1af218b207ac13b065a08dc9a9823f01ea01bc46983c72d6e14cc36685cf048107d60fa8022856b21f4323428f8d32))) (q (q (ReplayFast.packedGroup 6 0x78c759811b1cd9060639c87e6814302340318f3d082a1a340098f3d0142346c0838f2f05b63cb43cf8f3d01fb11e47bd83b71e6d02860ec80130d123cf424780e901a632b401b80610e8a20b4235847b08fa11e479d8f37076e4f2c7bd85631e5a12042d586e1111e0ab40d580a080c300dc03681fd082a3cf406780cb21ea1ce47058cf70fa205d438e8f3f1c42045401184f70de6142c0c083af135e0c9a009cf4500263cbc0838d1b02123b4403184151e7a0184a3388010d22105406790f50e72126c78a8e0b09ee39b40ba875680c33b440468f3d082a1a32009c08d00c63cf4247841501d2034c067830305c203f434688010ffe3b4439c883500c242bc08280c103c63cd475984431cda3cec08d847902be5a1479b834b1a6e40b44c7400d80f23ce47a0800d1e763cf47a084671e6e3cec04981011da2040c79780631e7a10540098f2d05b61a32009c10301fe3cf400980c10582197c9bb40c19a3634c40608f0480271cfc4038012801b3cf4247841501d200342564013882a3cf4247842a801b040476880ff1a36018c79e848f082a03a440087ff21ea06a4009875f215e00343e88eb307de13dcb4241a982063cbc07f8d1b1e7a034c17082db1e8a3cb4330845f075e2194304864c80f33d0403c82591e760ef40d48dc502060b7a0d4cf4100f2096479d83bd0352346c08382df8f6a3cba0d4c2591e76030c20a80e90fe63cbc0848ed105be38840ba81a921fa382a3f9c3bd0f6b0b8416d8f451ef63cb216fcf3d091e105407491eb1da200dc0368415019e0b7c70542599e7a123c3da88010e72096479781030fd50b7e67b87d11e7e145401142599e7a0b7c16d8f3504b21fae2358dc48fcf3a346f842599e5a0c0c20a8f3d01fe040468d8ed11e8638a474a8d5d20ea1f447828e21058209623dac4151e7a11ac6e2810331063cba03ccf3d1e82123c03c8dc501fe04043a08d1b00ba3b4479e848f082a03a43ff875f215e05ec3e88eb327aa3cfa3afc05d10021ffc39c8013000201da3a0c4151e7a10ae07484ac80f33cf47a0848f01d2034c04680791cda017c0f18751106611e42358f371e76404c2b185ab09ee13ec9168f3e80f33cf47a0848f082a03a406980d1019610ac76881050ebe346c79780370e82452403c47418e82346a3ccc1791c41110e2358f3c8857023479e8f4103fa10ac27b87990026110c3cfc46b1e75110e02e8d1b088640aa3ccc4151e7a03a4069873508f211ac79b8f3b245a40ac79f84411a3600dc442442b9e8207640468f3d091e03a43cc81fd082a017468d842b0887110c2e5442b930e14542e544159e7a105479f84351e8510562098f3d01a610547a184390856346c79b810701fe04141da922d289e3cbc6e28ed1081613dc28a85091e820764736805f0f3e0b849058f448f3f3cf4247808d01d21e66b27846b0ac6404c79d441588263cf41918f39082a5a8479b45118fa205d4288911f1c411d5e0118e208e833a34797471d9da2346c3e88175218a3882294cdfd2b9d13d63a99287019a0dd42d0842888df0654943836b06ea0a3427a442980863d2a1c3c5870e1e0e1c38e42fd8dd21bbc2b042bb88522ef433d846f193a0aec61a8b65060e14a45808371302231e4bd187d905f911be15d8c3516ca14a458086d1047211ba2fbc59f027635c21bdc1911b82356c1bd45298b3a4ab45b282bb186a327436886770a520a342148bbd06de08e418384f51ffe4a2464b4529993a19dc3688b65057630d41b2836b06ea065464b858b03262ef4214c68508520dd42fb891b18f21b4c9238367194206142c7867310d24194add928d192d10a63428429099a1d043428529193a09ae123826a8a532d947628b010b2213343a08c5b0c8614a23a0cec51602368c63c85910e8232747628757160114a636882bb186a3b1458083710a521a2490d86771122381a3abc6d1057630d41b886850d5e0c0c33b900c8e833b1458087a118f2164436989e704921ff418182bb186a0dc42948689057630d49f8900d0dc6399c3398bfd22c23282294c6850bee246c63c86d3057630d43a083030e3226ec2c38b010a521c543f082fc8e831a1435545f7857630d41b889bb160114a633b8673193a418465042bb87620aea272c19b0f3d0aee54180590e82323415d8c9d0a5231e45de84e51602027c33d85910da60dcc09485f7030a4d2a2fbc0590e82323415d8c9d0a5231e42728b0102522ef404f867b0b22154c1b989e706ce0dac2fb85cb04321cac94f892f000e23641fe94408bef0dd42948c790da60e145fe86e32c7d0aee2728bbd0bee0aea3a0c4e516022a0c3a0838517fa05143058c97293231e23a0c38517fa2a0c0a584f709ca2c04650874118f247a409493692672209440985a1192e1db42ca817c8e83016427291150f4217dc64e44e58d421392295cc3b00b10e162bc838113c614ac379974106b25cfc9938be7070914ae4f1838106b24c9c1a842bb96022d9411c80591506445463c809f0b260dcc09482bb192e05142ca852b19410aee90d8c790cf212ccb6d88e7101e32843db82bb0c430c0c28045f7960201645de81fd1506188454181fd16ca08e433c837300b2027c2fb8c792436221c0948c8d26fa435c2598c968bef164c305835d19420f1c2e985f71b0220fc22a8781192e06d40c287ae8c43) (ReplayFast.packedGroup 6 0x17047a0871903be00e479b8051229a279405680c11e5e0b1439c90671e5900e6006803d1da2070c71080951a3600e402f83231e72219c030803d1da200340e38719012a346c07b81c31c4206f47598111033e017c79c848d00c651840e88f2d1a62061c0348f34812b43ec006405f801a43ec006803d1da2017c041c5751c41017e68d805f1e6e05ac0bc8e6d1e7e1454041977100c1020e01e8ed11a3605ac73681e902f23cfc28a816500be3cdca3280c91276003404a800307fe020c90589150d590326815806188ce3cea02fc00d007a3b441da85751c4205ac0bc8e6d1e7e07a428a843f289e0594b42893b20564c1c7a08eb30b0a3cec2b38f43008610e43838c50801b00f4768963501d239b400680611e6e371401e8ed101de032479f82dd02da346c71090f91e86104c220805f1e6a0bcc1d0838c80bf3ce427e887d00be03c404681e101e63d044ba8f4504465c0c87a849a81e703cc3b0879e81e71c6c7a240c980c23cdc00680e91cda00f47688003216a346c0b58e2100d203cc064836681e700f476880611e6e00340748e6d216a346c0b58e2100d213a402a85c3250a1c6409f83270bfa0b2423240ef807a3b44034834e81d3003407980ff01fa03bc191803d1da237140f48161004e05940018f43008611ac79d80e9044618ac1f940ff807a3b440f481610036028207ec0ef007a3b440798dc5001a07a40b0802702ca000c7a1804308d63cec07482230c56406415d40ef807a3b4407997011c4237140308f3701fa10fc22080ef1e7d03f6815879e81e703cc006803d1da248441b381e902be009c1d0892d122903ce006803d1da201a4546803d1da207a442740ef82f2346a074c2f5094645ea062c3b907764e6a01ac4391e8500367a1800300c23cdc3018d1b1e5e371401e8ed126b6003421c87e70e7e1ab440380350b823d042479882806b21f416e870b03d22d041bf80a4801b104c79780611e6e371401e8ed11a364d6c01b988d001a1cfc2e0843f100e1264c41400d9a3600f47688f3f05ba11340bc80351c423d04006970080c311e46e2403d800600f468d80611cda05a489e8e208143000c80f4061807a346c0308e2102ee3cfc85a8f371e7a11e487d8dc480c300f468d800310c100f60fe806d02ea05ec3e88e211e7e045401e8515048205843dc80e3235a5dc479b8f3b08ce3cf201ec06d03fa1f440308bcd00da07f40bd8f3f035212647a081d902ea38843e8811501e6017438e81610de613dc28585170142371404a804d1312025479c8327205a396c8dc82c713263cb47978f3726ea00f483340a1822a058428b850b0de60c9c43e902d135e264c1e28f3708e23cea030c06d03fa05ec79f81a909323d040ec81751c421f4408a80f300ba000c04b81ef24225a1442784f700f237140468061033e527c1b185630c463cb4b2782e71e8a128c3cf8f3c80f306fc0554061ad0a142c908811500da00dc27b86f3012e3ce4193902d00a644644c991b91e6e4dd4152812f23b500f687a91da807711149cc400d8a1a148416e40039e7a00340628003092212342458f451e723cec28c851f2761000e0508dc500c23cfc03c8d1b02023b440bd8f3d1ee6031427b803d1e6e02846e281011da201e468d800d1e7a032c00180390076388478280e91e721e1c73685230a36112a074c0c509ee02846e281011da2040c03c8d1b00c23cfc006841501d214847368e2903aa4302062c0a11b8a0184080800d1dc2586201ec0611e7e01e468d80a11b8a0404768817b1e7a040c797800d082a0f1c077803d0e761cfc3c5880708ce3cec3a080c504160e3c1c88f350a0649fc227902a8143032c069800d01a2028476889191e5e01e468d808d00ba168420a8f3d01d232b4235847b08fa11e479d8f37076e5d9cbcb84930c963acc07e8f4509220b8407f8e0b0e6a1f8c41a869303ba1b7c80382b1034e21fa07fc0791a36018479f80cb05ba05e4710805501fe045417140fd801a3cf42358f3b08f23cdcbb3864b0196034c06880a11da2246479780791a36105407e8f2d05b60aa414981810f5503fe06781150ad1028603c8d1b006e018479f800d082a3cf467b817b0e761e2c12c40799e7a03fc6e2807908f23cda03cc0791e72041c00680d3076a1104afa84090a32482c356407981fe37140828ed100c23cfc0068f3d019601e479b804b08d63cec1db85772ece5e5c24985631d66068c0e980a10312043408982eb1cda148cc5040a18ef2201c786407981fe004c6e2406183c6371403c90b5001a078c0508f3900c2170476840619b8a346c79e81fd00c206a43c4825988f23cdc110cd6f08d63accbcc8f3a83c7003420a80ff0206040468d8f2f0352078c74a8f4283c73cf40508f39091a105407491ea83533b442888d1a81df03fc68d8f3902063cbc79e848d082a3d0c8a49222814314cc00685a1082a3cf4a27850d1e6e3d0c0508dc501fe040c0808d1b1c523cbc76892230e7a119c3e1884d1e762224bb886092d321922050c00d289e01e679b801388f23cf2006cf3d1e8201e479c800d1b8a0284768879f0026042479781051a3602340318f3d091e105407480d3019e11e407e93af1e6e3cb41db93cb05b6117c32580ef21c21eb43a493c303be39b4759811b0ad103be15482db00c60a44110821d1e0a263c0c080ef03be)) (q (ReplayFast.packedGroup 6 0x174048848f03b220043ff88350e7209ec1728e0b00063e1c1898349288903fe06281110d0604342a9855f27221ff418186a70d1203a408383b1254e566c0fb824705761a8cac386df0bde173c1b3837501fe04548748b0315de0df457b411586e24fc2083c0c502221a0c086855f27221ff435380e9020e0d84b3b95c52b6e090c7dc410781d21ff41ce810702460cb45f38364820f1ff41ce84eb01d20444062841327223334083831117ce0c9486c8114820f03a408880c5222a1ff49c88683021a157c2a986a706b214a42758e9b020d048613b8cb68227370c6e882751991041e666832d000e044c8b881070236337413e8e26823743a404f90fe822b0c440528be722e2387466f8e4f1c9638ac71a805d05ca1a32089cccd000e3f3405281079c9611ac72340c5820e21f43418113018a03a434180e32b3638c2062d555020e438c0f980e90d4621f4b0c89010d06571406283688227586447b410781d221f408385b30d0638c2083c6ef19961764ae285b50d0623dc3578107082e044c9a796e713d1044e02b85d907be56e417f41118222170c95641118d064044341810d81aa1a9a085c6c70cb9040e2ea8673118e184a080c5dd0c0903fe61b8c2b1612308a07ec5930cf61c9a07bcb9515b2303404f830719522b22074c0e90ff903c6bc58a0481d303a42ed86830bfe1a9c2eb903a81d3176c34196ad01e2470c6c6866b25161a5ca1085ff264a00a415e91710cbe015c8d680f701ce23f4084925f0b2a166c00785bb2542412c8fd8e7b06ce4a4c8e390a506823594590804305762d0469580e881ef508434185db0bfe015c33582bd2d5a470c0678321021601640cb8f1081e7384474840f18bb603cc0788e1a81e7470c34180590d4e1ff42a9831a81e3470c2ed89510d0626ec38c85950102166c2ff909b001e03c41b3850325a61aba078c0590d061c642ca89bb0bb602042cd85ff2096067486386ae81df0a7cab240eb805a3d4a062c22b018903a66808cf5197a34f40d180a081935a143ce9212818b0a8cace946e81870ccc4d289f28183038c06980e501b23c8c47b40b9814a4bd205ace7f125a491a050caef07d62b6204ece11218e24a204dc6d914ce185204ac25317350226793800280f7021416b4077a71250c468a80572379018e344837515bd01861b7830700bf0de49f84051a4225b84afd857e809b1604438403d8b3a082201cd5c307b65084ae283d30d0600d491c86a72fa638c201ac0392b86386c22083db088a50bc01a911d131100d601c8683004e00d201cc0390bfa02e201cc121052a012480f917123c657aa01bca8518f604a458140358c0e18041ed860301962622008c42509fa01dc00887348027046ca32400380060ca2006c43f2055000e79e8003006a3cda001cf3d006e000c006803900a21134b7a400d80263102001c013000600341db8f3b24561faa006c04d099a3ce401c8f3f083a1234006805f01be152480c83d7103a3d0c869803d07e9013627184cd1e7200e479f841d001a13dc2a4881d21a65ccc79d803b0b5a5d3201dd4410b9500de01b804d1a3500de79e803b1b8a00dc1da80391e7e00342358f3b0136127c80994d31ee6000c24784911e823d142d685b10d3e1042026c05500064f4201cc039009a018479b84e9076a5bd2030c0351e7901360098039087e3cf40308f368077000c00980aa807300e479e80351e6e13a401a8f370026000c91596f51b8a0edc3cf40399e723cf42098003227a346c24680f700c644ca01ac061002700340cf80131b8a01340e181bf1da23acc0e980351e6e3cf407d82070f121ce4bed80a11a3500d60098dc503863b440df8eb303a6067c0068f3d01f6081c3c68807006a3ce42468039064612b201ccf3d006a3ce424680131b8a070c768800d033e03ec001803b1e7e10740604035800600d40448d1a806b004c6e281c31da206fc75981d3001a067c79e80fb040e1e2439c8003006a5e74782914d137500d601a8f3c8027067c0098f370072346c04a8ed1013a3acc04b8f3d00f6104c1918437076a3cfc4ac87ee80f703ac0068e0b00f61cec7a0878b1265027604a809d0b3a52c204ac03900263cdc02a819f03763acc04a8e6d23225c049fd8f3d018a11ac91c8f3b0136118c809979703ce510446c83e4812b346c79e8f4303b603ac00684391c1611ac39a873f1e761dbc403979b0ac64f2c24484ac807300e479e80131e6e0254001803b1e7e067c00680b51e72107424680c18182218473640c183aa1ddc27e80110f0902d602a93d0812b03c479e4083983e18dc60e4011a1a61d6c1f7801102a101ee0068e0b0e761e2c11040639a36003439c8e0b00f6371471480291a1d018600184790156371202fc4f909fa3d0488f8e6c80a3000c89e403d969229ca01cd1211da1003679e800d007243ec68d403980a200e4006803d1da2000c2e18f3f01561e62028c039001a00f4768872b000600e401e8ed100c2086c02880b501860e3c00690f700be3ce41528719059a0b2c7978d3106160302030c00d21f600f476881e91cda003468d816b0105014601c800d007a3b44395800d007243dc68d80f7071e017c79c848d00c60b3438c8f05058a0b2c7978d3121623cb201cc00d007a3b440e18e21012a346c0bc8f3f01ee06f475981c700be3ce424680630006) (ReplayFast.packedGroup 6 0x92e3d7943a848327bc2c989ef06e21b4433b8b8d10d202bc7f5855f1d4e081c5fa8a0881c30d6c070419b86ca0d9c194832704564c9c0cd8053099108f62c5826880c31b8c03042238af2258a110c58f09b1082e7998f8283bb164c0ee420781aa5fba0f7c58923e907a62c496da83cf38bc6bd400590fa00120f1c6d10c5d07861808f5481af035c3d44075898601d20efcf830879077633d848683b70dc46dc41d984963c420eac58f19f9074e2a18b14834b104c450419d8abe01620b4c35b2d9606720afc35106a608a40af91e4815f02bc0b486a1167d05a60b480af055e2cd40d2823700b22c9402580710fe20dbc7628b06834f41f412741a5809602bc0b4962d162e1b8c02c8b25034a01c40e98677034e075459f81d927ce1a14583836f200e4c742d08b3d25de1c020ecc04b00e219dc0ea8b3f02d20164592962d034a22fc85d8b3d2326155438041d58d4202ba0d3c1a7015d074e05781690da60abc59a40af82d202bc0e1c35b033b4b6c01f40af838619bc545819d015e05a48c2870a83a31ac40e3c35b0f7e00fa0cec059033a2c920e1c169214a2a2c02c8b2506e24b6c06f803f0d6228343608b34833b080c5064169968201645928169167e19cc0ce8a8b06e2164c8c6419d82d22cfc5a080a500b203e40ce8237035221c441c94332b4e01c20cec169167e2d04052831100e21b5c97a92590e5905a602c8169046e597402c8b25033a2c1c1b78169168208dc18880710dae19dc1048043216e069e92c90ca833b2d040b482371cd208220b4cb4102d201c433b9103167a05045a08059164a05a4038867722062cf42f08b0706de06740a986f10b1e162c3668b3509762ce20cec07104c209b4b2e416996821b3c0fb85db0cfe2c1c0ce8ef7078e05a4ad38a8a833b2d040fb95a7120d06261ab83750851061e42b95ee80e306240d38bd3038606744028187171e0dbc322885d10e201c40d4c043221d069e0e181a7035219bc4dd41c3833a163c61e41a786f2061c5c7819d100a069a0d4c379033a201461e8187171e2b4c2c88645034f064c59d419d80b2301c0ce8bd306f21b8c0c38b8f06de069c5699083013e06a462b86450b36156c72f87bd1faa00fc65541a9834e420c0c3864500b2301c0ce8bd306f21b8c5c7836f0d9e444cc0b91550a661e420d3c059033a167c1578c5724be03e20cec059180e061c5c7819d00e3315c59d8a57034e01c456941a7860e0dbc2c9809f040623043ec877d210e06e20cec043221e21cc3678187171e0164603836f0c8a03f4b7e8ad3189a051473241878312061c1c782bf0d0a06744dd8ad2833b3f0c3fa8587030e2f4c1bc86e30d0a0dc448d8805111e553c806418780b2301c8528c57030e069c387819c834f010c342924d194901c6376835b211641bcb16897b027245e403891b883471bb4845835b0aaa22ea0c4c059180d061e1b78371171e2b4c0c48186833b010c652866f137606749468c4c833b2b4c1b880430b1a329436b86fd0316037c0d1819d06cd068e33780430dae1bf443d87e106ea08f47f8419d95a6158c36b819d187a522c52b419d8b5217bc9a7418980861b5c37e837513224a1c0c48365189a1dac61e819701be15349ce8d8b1ca60eec119894a832f162c0c541898b3a0dd438d818906de1fd45c74189a50e31341b2828d0b3a010c36b86fd10e2214c0c4925f0dae1bf443888531c1a315485b85650ca506261b2828d250e3134923900518a9061e02186851fe21a24a3f8c0713761a147f886890dae1bf443d87e115a60dc484641818ce64cda0bbc2371a6505be31b942b127a48520b4c1fb068a087a0b2d5b306de50d43ec416194ae08e4510415f95420d241a6967d117504fe311897e81fb0dcc07e404d860e0132097c67d0d2a3c0c76786a8823b32fc20c8cc0822b3c84577410b8ba63a92083c37b1f11040e1eb91e2818b15e434c404b8d064a3402540778d164854ba294ac80bb1b7c345810280971a0c08580fb0096041c02e887d018a464c2ad92a121de01da062c10b1c36017402c82470189042e02592db00ba042a088ca5508aa296a083c04b25b60174341810b0bfd03fe5098b09143103a67e78a8480970174074868300b2012c07c81f730224a84adb80c58d061c6407480ff0d5d012e02e95a70096031408880e90d06246c7a6805904d6141cac985cb0a66041c08a8a7918de1ccc0948772822b564c283811514ba29a408dc3c92a6d0456ac98507022a30646218ba1169a0c1c10180731182328c8ce4115ab26141c2ab410d94f231bc2a18c50820f3d3456c8af72b7e2b9207fd6772fd903eeb3a86008097017406281110d062aa430095c30bba012c57183de80bb031434187fd021a01748b890b52b8501760748111018a104c3fe86830d4e0bd407f9391021a157c9f28ccd00ba154c07d81071a8a37a47e680f1050609f47438f17000641ec0b0811d11024c92083c111018a4e44341810d0abe154c07f80e90ffa4f9466684130d4e0bd402e8107023632f2083c0e90222031420987fd0d061a9c17a80ff27224454086855f27ca333402e8553020e36dc1f68ab302de366a083c0e90222031420987fd0d061a9c17a80ff272204342af93e5199a01742a9811a81f737ac08d8fa080bb0c440528be722e23e746a38f671dd237ac7d080fb28ce))))) (q (q (q (ReplayFast.packedGroup 6 0x8820a6c04b052605340528339053e14ec14a82510b360a4c0aa8533042203e40d4887110460a8c92c813b054e3e2c27795bd2c4212bc0c28ff6854f49641319353047e465a151c98310fa093c267833284230a7c29d829504a205541518211042e0a9ca2590e328fd0a9e673904504110a8e29d911505290a4e128853323820a5414f829307ae23cc25f84bd06220a9c29f82a2854f234447242a39382239214fc14d053e02944aa429f8546470414a8155053e09440a680a5054e1b6c0c586fc854f1c4429980a5221e21c441c82a718420dc40a48aec854f2704388828f0a660294b9f8149049e2bb411f837317510a8e12882a3078e0d741e5829484a34a440258ed30ba619c414786f7029a0294887862710e208dc01e973f18be031c3fa8a2482ab055412885950a66029488788711072012c76985c52866168411b8f4b251208220aac2510a664cd492b943b078e1ebc08b8155052a1b5c05c853b06220f5447241558a66495ca1d87af022e015499a8597029a02941e883d700660a9c0aa8209047e584485f8ca51306173410c8e931ce10a9e299943b078e0a8c128c53325224704a1d829507ae0944149cc870a7e29f2128c0a5221e21c441c974b2876495c02a933507a21ebc08b803307ae0f1c0528209047e5844b79414d829a09440258ed284a314cc052910f10e2214c36b86f710064a4405c83c708da11fc23a82510d121ab4227914b1bfd053614985332e960532151c6d701710a56026853f01bd0a4e2c58295029a029436b86fd10e220e4149829f24b650ca14fcc810a7e29da14ac293029a26e463e853f14e90a4e2c58a6a841b08dc104414d829a08342c9858b15cd08360a6853f0b26162c4fe414d829a164c4ab414d8a660a4c29f86db041a50ec1e383d7236602e40a6420d841a012c7ab42938a660a4c025820d13e10a4e99a9257097650ec02a83c707a20f5c10490a7006626bc11686d522c61c3c13080b921aa35246454135805a04d46ab42918b364d3c88a944b301615646c884bb2305010626880410a96207c3ac427bafe22f9a01fc35b212a154401f427786b654142aa803e84db1a0c3428ce684d3202c959940715d1098e9a985f6835b0dbc33c87b3035a0c62097d0a5025d09662ac8262849f166c8cb918882c319dc41c858f079e093a036c06d2c5504464fe8371148d0136026804b00e1013612c811114b622e40268a5d04d2058452c812f0d2a1bd20b0c11114b619f40b08371137627da0b0c0ff0c6e174413487f50b0e058433b84de84d303fc0b0811114b628847f2836f0cf229642e886371bc6137a0b0c237009a29741c785ed0222296c07f81612c5a0afa026c5ed0222296c134804d046e03fc0b08e691f8109a632080fe809b443c07f804d144221bc7f5887110721b5c0888a5b248e0e0c1ba82a70be501361b7804c845f091cb16411182221a2411786850d4d08be0888689045e5554038422f80b208bc088868b14b2464c2998a2101fe08e4325814304d1044613687f50b0e012c02c8a410d0a01c4325928d137627dc0888371275509b602c80ff0096058451080710ce2192c520836f04d211bc52a81110b164eaa134c0ff14820c1c368882f13ed096602c8a40845f08bc3258a5d014a22e407f910f10e2569c41c807127265f1c1e38a210bee21e2125c671231908be4fb864b14ba0294367805914820dc478f910e8337065412540518ab6166c07f908b0b26066c057852f20d22a2486d8a8f00a21ca429e86bc8337066c2ad859b25b6089483492830c320ba43184225827608920cdc55b0dd24654384852f0e52436c83440ff81fe066c350804b142a19dc50d86d70336286405285d30c4e4bd411b925912e503fe0cd804b142a167492f8a190ba608bc36486e90dd63b1450b8a110d1603fc93887d30b5e3eac0188d828483156cba5422faa0a070c383419b845e066c0e3c16926dd066e11781c716ea066c0258a15143609840218ca50cf219c45038141143108be0e38a0f0336012c50a8a17045e286c319889c845f285c0e3804b045e282c0258241142908be1af826c838f012c50a822f015e071c31f910f10e227bc2cd819b00962854368925f2ff228620e3ca1b038e08bc02c8a0b0096285484c870104d1071e0e3822f845e096450d835f141615640258a15232609a61208a1684b309640cd804b142a28f4130422f809628541348a1b04c2010c11742698ab21c2a117c22f04b3164c4f7422f8dae066c0258a150cee42da0cdc04b142a22a4388826904b2283c2ac8277143608bc8878871107205244f7826106e2282c1ac83810e3e066c4da4149915e04ec0a4427784d209645078559115209dc4f7859f24b258ec09d8f8b06be098c50582ef06de281a13bc26904b2283c2ac837105d2282a136c3b11f6909661348259045e286c1368a0706de282c13ac35f203109b60258a1504da285c12c822f14361a144dd83b10482282a136c259045e286cb658268845f012c50a88a90dee09b405280430c66098434c8361142e08bc6c6845b0e09096626687130e22012c50a8259143625cc887825310e109b60258a15140e0dbc505826b8d32088e1ac822284b309647ed980906be284450b804b142a1744258832902460752134c05904b3282c1b889ef06de3b1450342539072093e46596390bf1) (q (ReplayFast.packedGroup 6 0x330a153c0b3001202340488cb91bb21d546ea417381660024047809302e507e6022855f089d05ce7638cf91c2a1d547614001800205cc09d81f884c717f496d8729064d05ce09d89bb0cde167400091a102e606ec0d185cd272215540d0870124c9047692f8263023a01cc45a830711590476046811d1991098e049808d0122534c6eb8cc31eea09e46e541ad812602340488ddb1bbe32ec6e9841b0cb6534c6ee41a3811a02444af892b015e26141b78307268e178a0b9c59d000246844dd808f011a02440b981cb1b5636cc6d78cb3042a196c7ba94d3013a36a46d88dad083609e405741738b3a00044dd80110aaa1ca4047809102e6518475c4173811e024c75f40018abe422c2ce86191376004400081bb0b9900462ba85cc800302cc00080bf0176023c0468091039636ac6d98db51966464432d8d9329a605cc0088db0831f063c0cec19d05d1063e0d181ad031e27ac95c885904c6246c4d8429fa572216c3dd86710536248a0d6c1a3124619bc0c789eb035a23e495c885b0f760a6c342894285370234048837314c5063e33e818f128619ec0d688f90b260dcc04780930e324a342cd89d3136248d43699008831f06b40c7868113624a3447c8591012602340408fc10b9e176c11b89df079e3602131c08f012620a491a81f5a51a274a0d6cec50d4227ac4a18923041626c40d688370096277c11c8f48835b023c049906510a248d495c89d30bae277a0d1c04b13bd065e0d181ad0096065a0d6c6d700863b14104823703ea1bf44388839286621bc7f581f7035a098c64583831a65098e0fa8ec50412091411f8237008621f415389c283eb3b141048245047e07dc0fa80430dee21f4a628af91fda06b41b88ca5190a19cc0138c9b18e229ec14e929709ca522c64842238dae0e0c0bb8e68832f06a443d87e110e621c402181f5070a088c0cb8599250e065414d8375085216841f3846104c5065e104819704461b5c0fa8043046e0a7c5da8ba72d720a9e2e78d32853f06a443d87e1053e2d7c53d950915f10a7e0d4887b0fc221c436b80430cf2400c2e796b916a6051c575422383ea06a411188730d9e0a7c5da836f1acd0a7e0fa81a90446065c4388839008619dc14f8ab11c46031c0b08b9c853f2e9c1b7858b2a8d065e0d481f5035a0a7c0cb8222853f06b427b81a910f61f84439887103ea010c1c2829b028a098e0a6961104c50a6e3678b5f176a56cc07e8375250e2be2131c83902863e64104918d046e43c4a198bbb028e2bfa111c87b0fc221c43d98baf16b23244183836f2b6608e433c9240835b06a443881f500861b3c1c2887d053608fc12281ad04462be414f83712ff2326c14e84e5252d088e1c2804303ea06a414d823709ee21c441c8223029a098a14fcc911fda062a0d6c385008606a415284f51b461bdc711818b18d6212c0d6429b865a0824091813b09ea388c0c5967318d5098e33b94330bf20f1c1e7935718ee098c57f4223835221bc7f586d700860e0c923837515be1a247358177041107d61c281f50446307c370829b046e091c616829f0576010c0d48d3310de174c7f5838318650a7e0fa829b048e088c070429b83ea58b415d8295807a1fd2111c38503ea009c60a82232c5a292c15d80430dae07dc2a2889f1859088e1c281f510fa08dc123823f048a30b44e185cf04460d6c15d80430dae34ca111c1f5048a21f411f89c30d962a841c28247185a08dc0138c150de60ca45468a9f06aa2acc09182eb277e30cc7d596e5184e12cc47341f584460a540d1c2bb06b658b483781a30dda4ca40fa8742852b2e0c5978043035221c441c804b185a5f1c619867d1376319456341ad85762ed427a8c9083330984147869904e1056e18092dc828f06b489140cb851a3e5a064c5450a7e2d0a055c03928161ef201dd20d0b5a534c01d403990fa00e4013823f1ca60f447848329076203241b04039865a21f430f8e5307b20f4478480390d020a6a01cc61f004e0c9c01c80ab25c6009c77893cd28fd00e619380270c3e394c1ec83d1099e07944c6829903320b3c1ce803881931bac84a40398a064b4423b4027804e00e40a380c91ca61bcc25c902d0a9e334c8bb815b1326032c8d295cc81930324013814700721bcc25c8cd31ca503262cd84b9019213cc43e8a008193009c25c81472abe4aa41f040278192187c06480270a9e1bcc25c859b09da3ecc1e88295234600e40a386f309724e7434282a6804f153c0a380390de612e4b48829f09e24e74b5b871707b2009c40c8d89054d0326196868500de032472988190de612e4274852d30660ed4afa84b9052a191a064c8190de612e40ad80c900aa453c019931b064e42e41b240c984c62064193815b0de612e41a190b917ee0d9c1b285972876032498d93bf1e11051e953939d0d0e091c40c8146854f17ac7c6801d0c790a8e3338ffb0cd50a7e1e884f084fb38a454d80ae80734d3c25c939b0bce17a443e8f08804f0a549a7917d0072006c013802d04f90a56149815b0de60a542628027005a45dc0178f09053e00e47ae429f864a1d1a14ac553052700bc0258137162105ee71286e702f509f62fd89c284df174431b854682430ff4ba187a70a59044e0898121196a09f46de412185060482128c26f01ca58220bdccf102f63972108c36d0d7e08820aac3cf2c0a) (ReplayFast.packedGroup 6 0x6a433988710caa208c2e786bf1fee271c7c789a31d3a163c477885d06de13d449c40b7800201141c780f90de20294049808d01221764ae28267016e25847b58dfb0582491205bd5c5000201141c780f901161494adb40b58126024432b4045800202d40258045014a04740c794ab12a5011602280b50002031402580b7016a00040c78ff5035f06c480e8916816f011402c811d016e000405a81a3a21e40740528fe5036102de00086cf0116024448b81f70622076447d8237016e07ec46d418f816a05b60d48000823b02d40228001018b06a434c40b5808a000443888731072202c429804b023a05b495c80c500021a64ba081232e7e08dc19d80430cee084405a8977135609340d884bb2aed05b6429816d028a27620b6c0010d9e024c04886730ca61a24a3f893901fa23bc95a8217092a1ab20b2c093011a19dc958411d90e2214c411800100ca0004047809302b61a6408e89c7246a182c4d1415b93c653d419d83592e8242fc13d8e5b058616e4a26411d80b20004047809301221a644e389d9246a15c432b89a3136e1c340d840b58002010c045808f0126023419d83592e7e5d0411f823712ee17cc0d885cf0de21b3405a8ebf1bca06fc4e540b58de252341e18032808b012c4b8804511c61674000925f01f225f4055c1a9247a4ae2022c19f0002082411b804b12e2098433b80430dae443c801804510de174c4938feb070625f2022c001033e082411b86cf012207ea000c045016a063c08e89650ab6240c05589270002012c0ad919312e206c414d962f2855056e05a818f015619ec493411d816a063c00080ab124e0dcc047808d116a04a42c881b70ef61dfc40680450126419491a896d26d2436c4b440b5816a02ac0008371008a023c04688ad0406047449294e70fb21df40da81af0b1a16440918937250624c208ec001015602d4456820306e20114047808d06b6292458f9329126214cc49a8591025212c426a906d036902d600080b5023a080c453411d816a00041b88045011e023408e81b5035e16342c8812312224a0c485411d8f021f7c05a811d11fe539c00040b580020dc4047808d01220c1c05a815b056e1c3c0da87810fbe448a05ac0b50002080c11c804b118902d6183800106e2023404882b302b6080c05a415b8f6e1f7489140b580020c1c1b8808d01220acc3db87dd023a053c4584001831e000447180ab11ba023404888db060e047446f8379016a1c3c0b2411da14a011205ac001031e238c05588dd016a23a436988db060e0dbc0468091029e556c3ec86750cf21ecc47a88ef056608dca1040b5831e000447188db015623741838045011a02442cd855b2116237c1bc925502c902ae02580b5242e02ac4e3818f242e25b41b887f50b36056c4cf40ab82da02d40478093011a068c0558371023a1fd42cd89a309661ae410188c4823b0dc42c6808f011a056c04e8783036a1fd4101859b117902ae0c7808f012602344b880ab0cee48d41e7811d104d068e047858d2e0a592a0b6c0b5242e023c049809102da216441481bd0096068c2c692350ae202ac1b8867328b502ae022818f12ca02ac4b441a3a42e063c049809112da271c1b8859328e105b6022921702da06f402581a2837b023c04989cd0b1a48d42b8856d135626fc0d6c5a11cb1068e047809301224ae432b89c7036248d43749051134505b60228093012220a4025816d0cae071c0d8416da42e063c4be89cd13b20dc42c686d10cee220a05ac0010346209c42b80b511ea4ae402588ee816b068c4138857105205b405a41a3808a485c00088ed011e024c91a857111d223ac055c59b015502d600088df0d02063c4719217113252b414e8689016905e64968e7e82e7023c04992350ae223a401388ea82db485c0228001045e0d6c4778377257223d20adc093011a19dc1e785e3023b1fe4250409d8da235da02ec6812519011600088f90096277c02289d30b2a01744f5829f0fea250a02ec67d03ea01160c78981000223e41b8808f011a1634022882b0f0606d410188d4808b000447c858d011e024c91a856d0ade26c42d084b70b3639444e240018002024c047805d0f62419404e89d3008a000404e89d300ba1ec48328093011e48d483b89b0813b000402e87b110a2012c4ef92b9028a27aa02ec0011d8a250c0c78981011a012c4ef937b124501162b889c480830d94298892d02b500062ce87f5031e010400080450aaa1ca41944045800226ec337819f011e024429781a302da0174022809d02e6518475e8ebb086233ca04ec59d037901764dd80010cde14bc0d1804b02da16740cf808d0122073c00382151dba0a9c154809d035a464c12f811d03620fa448b891f0c6a01720b6c26307b901060c780010b3a5b2c2af80412bc605b40bc81bd837a17320bcc59d2bc6024c0468091039e001c10a8603039a375c6619327013a05e46e58ddf04f2229a0b6c55f02d90736049808d1bf205b6bcc85c48083063cb6582250362157c209800120de26ec2ce819f011a02440fc81cd000e4844020816d1bb2196c7ba987d29a6373470086111be505b6337808d01220ab46ea8d9d0cb63dd40b68dc7114e095445842ad831e023404884d112622594485894d060e0de40b24041812602346f78df91b4205b402042a981660024049808d054e196c6f78df90eaa))) (q (q (ReplayFast.packedGroup 6 0xe9a00dc02b10fa0ed4983802300365e2405886651f0246f2058d78900360ed42f085db132a177cbe6938080570ed4983802b0162008c68c957301d6047c08b81910d9a0cb42fd8ce6816300ac04384a7005a007443e83b5004a1034adc8d5f273a29b4116823324b23e5a043c01d10fa0ed420584092aee12e44d083e280570ed4983808701a6102c204802b047e08d2015c027004600ac3f68b0e810f0ed404380b1065a4a9c77740b186d60ed443e8055022e1a14019823f00f20b52043c3b5260e0a64011829300360ed495383e0805721f40378119254e2c3a011c87d05e200ca010c021006200bc01583bf003e191c1e089c3081e038c069808724a648043768059016215842cd89dd02763fca010c11b0042008c069840b08121424286920b0d5a5fb403485c881b3322460e8ba506de4eda011c02110fa188c253838900b2554a010c10d1ac202c4086840901c603c41ad93070ac2036401080230af50366078835b021a158420480d9081a5624983805906ae1894132806f1bc10436983811b0a2a14241ab810d081603941f8411ba44a02c2086c515307a1874b8440f5969e176412640f1865e2a6a074c503012903162ad82e8817f0f3c5a2406f80de234a05ec35f3012022205dc30d043502de7ce91d51bd65a8423c8f90816b1b0c88440b3858642fa055c09b009618e4055814318ea3efc5dc8c951a5e202483281ef0b425124618836f016502ae00496c30136012c31c895d0a6602ac66380b50176150c65380b68177310c6068c5d28d62e5205bc543034a31ec60c9531206e1fec24140b598ea150c03840b3828631d464a811b00e102ae68185431efe043204dc04b1ef1024e0c29350812314cc0cd40678da6472a022c36f04dd002e1b9826e801303fc0058a69009629fc0228a2f001202340338a0505760dcc31b889c80130114517804b14fe002c534858f01fe293c004836f0139019e0258a7f01fe01145178239001629a40468a0506e61fc47f28a84808b1a144dd8067065a048c0228685001629a40258a7f079e19dc2c786d301fe28147e08c41150a3d7404882bb0762293c1b88727251a12ac76640918c6e096c12990cd106d019e0228685009629fc33b800b14d2163c07f88d7046e08fc1228ec500ce2a14923829d252e05041ba84e5030a527c15d8a790102592c31b8d7f0d8e29cc223853302421a2473f4067846e3b145028685009629fc0058a690fe20dc49258a4e808b002c534804b14fe0f3c33b858f01fe013402c8643149e011411b903106e23b14502404580b2293c342804b14fe002c534858f065a0c9c26989bb251a3f0450294c701d22a141b8957a8017002c0258a7e8017002c50285ed1b4628bc0338044811f13fc90a400b8016569c68f8a7e8017235cad3859f24b215640058f8b0cbe5d2c022846521420b8c33e82a2811b016407f8a2f0bda08e43508a85008a167410b8a691e9220fc4088c3b14e621ac096406781fe164c1b9867d28321c1413782ba808b29fc07f8a2f04721b4454285d3008a019c50280f10b262ae452780590ab20d7488a83c703fa4bb46c0883f01d21e0471f925680cf28bc02280ff0cee1b441058a4f00121c547328eca808b0dcc1b78a050416293a005c06f24b208fc12c4009847219e41b783070fc21eec92083928003000403388710352023447f808d00ce224c43880ab000201141c786f70dba1bf41bc94ad28c61a2400486090c1a023cb968fdf06c2000a004c06710e201140008fe30fb21f2c055864b0166002c00480bf017602f4349885f0faa43943cb87c504ba0cd427d815102e2089c1cc408f8002019c43894d9122d0236000806710e2068a033c08d015601141c7806704e2023a033c06702d9023e000808d03ee01141c780670156129413081ae811b019c0008045071e1bdc04682370121023604780670f6602340558001008a0e3c49888fb203a06a493981b10f9e14dc2a085e1126a5704495409183525972033c067011f182c055408b8d12026a033c86f1fd6000402286cf00ce02442c7808b011e0c4449c836f1c3d023e3d98237011a012c49c408b8126023c4118091246a022c05580010622082495b89c68117024c0478823012248d40558001011607dc1229705138e0b6434488b7053a233a048c7b30002268c1888237011a07dc498408d808a0234048836f3049019e4378feb0fee1ecc0228001011a024433b816500ce09844a694ad0d1202d4498836f057208e448540b5815601141c78681053a491c95b817880cf000402187f702ca19dc43d87e1104602ac022808b016a02dc652859311d2253c0ca8dc906d60a8403340b7815601141b7837112624adc47440b58002010c33b886f1fd621cc05580450d9e267cb7e836f06e224c41118172815702d405580c510e21fdc05b8165135503160008045071e06a407c40b7816a02ac33b8001008a0e3c07c80a50126023441c87f7016e0f1c6a485f1090a06c42e7858b0de23e3c4e640b7904602dc3fb8839016a02ac33b8001014a01141c780f9012602349aa899920720f2c0d884a10de203d447a40b78156023c04984af097627342c5856e815702d40008045071e02ac07c40b5816a012c4ec40b5800201141c780f9016a215443981a8816b0004022838f01f202d40d886f10d9e023c0498091016e) (ReplayFast.packedGroup 6 0x48402580710da20164337811f025a3024b5a8bd4825b047c05780c7214a012c0388059026201145e0411f815e031c85281210d0a19f43378b6b17222e4c08f808e800702bc09686850e2e031c025858f0b2604d409f82550262000c5c487bd0e5104c6057804b00e219f402c8bed0262302a09fc121018e30fc1578ad4826b031c8528bcf055e2aba098c0af018e4294090804b00e201645e0816f181104b60638059214a1f3a090c0c7009601c4342867d00b2464c2998143214a1f3c37491930d0a19f438b90a50e02101cb40845f198a1b2c2f293191a3209b42be850d0b49047e38b8637255a01c2087c14d0285031e01080c708e6012c063867d0042043a063c02117b2012c02c8c0d06f202bc09080c70d0a01c43688da313760afc621811f0c722b6462e809b06e21fc480682811c0d0486063804b00e2174c2e88c5d02820aea063cbd9009601c43688b950cf201646068379018e3144057858b0325031e0638ad9242e2e54057802117b20164606814f0fb21ecc18396791bed031e90b8b95015e00845ec8059181a053c3ec95a700e2031c3928a80823f246c540410f821e01c208eca290cea29f208cc58d10b9040605b8b2081f703ec08e8c850d0e26f412381f7057604644eb81010e522c6208ccc630da629bc08c8c1f023a321407d81f7057608bc5f48379048e1e54a108aeb243a322a08ec0fb023204743388c8b032e0afa08ec197023a03ec342811f13762baa08fc0fb0d0a2fa408c8c1f251a31fca5686890da20dc42c6954d2ab5047644980fb0232307c7628da315d63a7463140fb81f62e9c0258c850cf21b4408c8c1f06de42945a98be9060e053c9f9955b0fb2168408e864301be163ca258c62823b2e9c08c8c1f060e012c642823906de160207dc2bb009632145d380fb1e323f2207dcb530232307c0a780fa8233067415d804b190a065c34c40fb832e2fa2070c0e1183201b407d8237052903ee0708c1902322f0c0d488711072012c60980fb182a18cc2e8811b8cee17ca08cc0e1183201b4342804b18260cc408740e19486012c60980fb182a2c9c31b806d0d0a4b6c607921701c230445e197cb0b4609540a58f5f2dc239da036c04b023230645bd8c1301f630545938637047250ac41b884110861e940368c0100422f0c12a86170dca0a241438c0f07d2109418187cf0aaa0f745f5406d8096046460c8b7b182603ec60a918b1d4e157c5e1820700da196208ccc1316f619e407d8c151bce2c9a07dc04b1826071c60c8b270dae03ec5bd96891fca305a087c9bb04c103ee0e38c190096304c07d810d80420a3c350826081f7485c6088685038e30640258c13164e1904887886f1fd61b5c7f286a7182e1a2405c958f078e12ac60740f58d061764ae282432b3603ec07a410187aa0402084c6f10af253d41c089e31eea393207bc1951036166439140f1ae920822058c04b0042021e7eb84aa810b12e49a78d8b004e186c09a899680d30ec47ba402b847208dc0268b6b065a01645e086df0c6e0d941b39247051a2f5c345963310aa216c42387e11c2609cc46087f503822aba000c0012c9d00a60008750802b000400a4021805608dc00d8059214a0084014824700e2485c0348da31d0202146068ad90c720dc4867408580360134010802b0052091c03880691b46016404292171d0208dc3c7867718020dc40a940858f1e2b32034c029242e006c015824700e2091411f8021214a08dc02c804300d2303456c8c5d18a20dc433885d30b1a3a946d1863880d31fa443e8cff12f100a601090a5005608dc00d804d015e0164a808029181a2b6407b82032a2a01a2014c0290036016401088ab005608dc02580710c8a378c0a94029809600a2034cc0d15b22e543368ab880530084852802b003601c43688e0d00b222ac11b80af0052054c56d4029a142006c84b8e8110da3e14378810e804300ac762865f256a006c057802b214a569c0108085137619f476290a10cbe19142ce8071046e013402c8087220602c4b5e80290d4a065c0128fb100d20d92058c65f1c520c941b288c3067e14cc02d4087ab4e01c4762810c8043569c0158ec522f204e40108328805700ac762802b010e58b400d80590096368c03887e90412303415d8ad918860dc444e408780563b1401592172b361bc419693992c5a006c05789211b462c4410483b308c6340c31c8d4f1f6e0a0c78e402b865a4e64b1683270036013405780590056342c04386c70de61bc41a38e1b0fd2043c92f96c520c605ec2738560810f016400d80af065a4e640158d0b218e384443e962d009a04fc08481d7010e02c4ae280711c1a03c46068b95040608e456c846f021b347c05540f1807a463c314874b041102c6043801b015e0cb49cc802b1a160164863887d1c2204fc084962d0c9a38c41fb87170d0611a403884970411021e00d80af00560164b1694211dd6497c03881970b0e00f46068045172900ae1938021ab623f94741401b8042489400d81a080475a3c1964021804600aca79802b00460084196835b0ac21bcca48402bad42006c431402380420d6c00d80230de6012c01584030ac100aeb5088628047585c2fd86cd2c2e21f4b50802106b600ac00d8131004500ae2fd8057048621f446986cc804715844314021ad422c8400dc0210056006c2f480870542)) (q (ReplayFast.packedGroup 6 0x2d5c6128a7519222fbc1bc820304aa0bdc35b83368223005484a807a8197005456180cb214a2ad2065ca9100522a8c0258af1002a01ec5f696cb15e502e68528014805300a400a807b23161a142af909f040e0c7432c9153003e4102014c0152d9601ea00ac0b900523d3400a40298172012c33b8c94802b02e40888c2b16ba2bdc0258c9500f60114065830302422ecc182830916ba08e400489d5002a18dc35786ad0a020aec38b869d0d36326483985330ab235f46374015813e2d7411c89cf0826005463783cf02524d9c9c38155107e1afc3c08d810372122c0ff80290959005604f8b5d0472273c4ea8413222a0d7430581fd078e465c64c9367270e28c410e883f0916114c3c084ad0372200409381250029048605c8111076230aa065c0b9022230ac1d880b9009632545ae8bb304721b4402280ca822302e45ae804b192a1b4457b8111023e2eca065c0cb1ff9044605c8b5d009632544ea807b008a048431b82bb0d0a050464c812b06ea0d9414686a706561a24088412b8172012c64a807b16ba048431b82bb0282326433886850da2275402286af06560c0c289900c824302e400480b9009632543688af7008a080c09087db072a0dd49238c990ce23d3439341219b4602e4406883b15ee012c64a8c6f02520842088c513084501ee05c80030042016403d8af716ba30ac269800900e6080c1978d01031a0ca206fc37900e101ee0e880590042000c025812100f62bc45f78c2514ea31a410180730a8604a40c1876929cd01ee03d804503a229840908111074a000c02c8a470eea29dc0108a3906f201c415f8a2680f70744090811100b20084001804b00e6037c56180e1178e0f342a1812903a65d54614880f102620f43b696bf02fe2dfc0a5868118360f742aa807b1aa5037e00181d1024201cc01080df156a466c5ee8203079a150c68b40df83a20484088800301be080c56e85430b1e011433b8a9681bf01141bc83950fc2074406f809c82430164010800300962a445ab8b2b168a287c58d80ff04060f342a181292c02539a088c0590042000c02580450c862bc45f78c2514ea31a41bc82030a8604a403995190729037e2c7859315b902e636b80df04c2010c0d4886f1fd602e40888ed9070605dc19641118172037c13081a910e220e4021820d02221c3c4bb8fe5032d044606f82610bda010c02284e1194902e606f8261035221ec3f0887110a6169c2f686d7008a04447cb828d024202e4125846d246d04865d88af516b6051c614411181be09840d4886f1fd621c442985a70222065c0958af518521a1448d8c6d0cee3a72088c87d01d31a1435786a704121a6c48640df8096037c64980a5221e21c43678af1008a5fe206fc04b008a2bc45ab80df00be30945f78043035221ec53a87e11182080c1838fd32e0a2eb206fc67d16ae01142d387191fea2fbc2c38c910c76407412a8ca510de3fac270808b8706022ca3f4045808a012c0748371184a0dcc1d88bac808b037c02280e906e230ac1b983b11765037e074837100960984088832706ee26d406f8c28822309840d4886f1fd6010c074837106e61c441ac8b7f022202f405f8c2881d301140258af115ee098407485a7158503a61b78aa3008a2bdc0258af104c206a44378feb1522190438880bd15ea02fc4fe40bd8dae0a741c197bb00f101160e38045017a2bcc1b88c26808b02f4090804b0e261c440748ac315e2011431b8aa3214a2ad404782bf15e903a605e812100961c441b880e9184a18dc8528bc7011e0afc614412196560dc454840bd817a0ec407440bd9522012c0e280bd30122ad412a8af281d30dcc1b88b7f0dee6024074837306e22ecc5858b7f281e02f412a8b6e81d32ebc1b98af281bf06a443888390c96029411b943301be2bc41b885a71849037e38881a910de3fac43888530c9607dc12192491f7256dc0cb40bf8c961b5c05286fd10e220e4a19823725ea082492c80bf2d12037c7628b9881bf1514461405f866203e433e8209046e017c1308ac50d9e037c5c081fb051a031a06fd247053a140c0748eae80bf037c19880f90c420cc409083710dba017c3448e9e825b08ac104412184c23f9457c40df86f20cc407c8121060619f406f95811fe10486198837904c203e436e80df0dfa21ec3f08393057e416206fc67d0662098431d8a930d4e1a241b883790dba18849f840798d0a0dac19682d105aa0c7403c40c780964a344dd8f96815f1e84010404d86de0164599402ba13a37d2014c8070051000e09080c726de031c00181210e32166c99480df009a04c401080590056302456a8bd5015e30fa090c1c3018d047e11c8ab8815f080c9b493b529cd01c63688679032500ae02c813100420484422804b00e202bc31b811f242a00ac55783711781047e09087d9004204c40968bd715ae302ca738203009900ae02580710242224c0578637108a008408f868b298248549808375005504864298021026204b40908003009601c42e881350e2202bc31b813f0d161944b89828d173504fe56b8371181504d602580710da204b408f8fc310b904c600189ba825b048402c8021057d0486025804d015e047c0388121008a00845b583790da2000c32282f713762a72090c059009601c45bc811f000602bc00589bb1579047e2c387190007000c05780c7214a) (ReplayFast.packedGroup 6 0x1bc01a40778096307401a8077025e1ba49b79193184200fc59480e104721fc203ec3cf0796038484a800280ef012c60e80fb0ba201dc0258c1d0cee01ec7988b2880f700d42c9858f0b162b040708241000101cebaa8d2f15824f9c0004035806a308a037d0a5057d00d652286f700de012c60e803501c2317c0d48871008632ba01ac04b006a3072037c06f00963072037d59f0dee01cc01a80e118be227a01ac03524b22ca40398237221e21c433b806f220603ea03bc083165101ce05286331fca03ea037c83900de50cc7f28c2080df20e432186410006308c3749095025e03847a48c20806b2b0436786f7006a317c939887300de07dc07e8b7c80df2b0437b803518be49cc43880e110165d541e78c1c806b00d4031c02100c500d65608209006a098407c8103183900d60d48873008608dc367896b0dae03f45be81f7047e01bc60e8677220634cc07d85cf254900ae0a6802b0802116403e8076805714cc773814d006a1b2c2d0851b0de606a44378feb284610a434483752b8e0d5c01586ac806b053401a807b07f210049cd814d0de614cc2f58073046240842e585a10a42062203dc14d006a1bcc2998043270614b49cd85a1068601ec686862a80f701cc80f8077a79a21d2039c01d003e17aa031c04b021a002a030d55f2371002e030805901f21bdc35d800b00be014655b8051040628ea005c0590dee10f4005406180b21bdc0058bc9087a017a028c05f221e21ec3f086d7156e2f241b88b1d01f2498c891970516e1002e02c80f900a2002c51d405180b2000c7b486f724e621dc3d1836101f201445e48b1d0d7601cc0308b712e0a0bb47628ab680c30c1cb1b828a80a3016407c800b8d42017a000c04b00ee000461280610006002c523805101c2150c461405180a2018403181a7001501de030805880e32afc001406180c6462c02580632d9600042af82e9184e306c005859d00c2422c5958bc70c6e09540448a4723e6052c2af96cb0b3a5b1c10a8e7704a241aa030c00100c609d461240018002071c03140018096002c762800119222d5c0288bef04aa0e3c5d6962100c2053c20287db0fc2497c3e68587209e138435b87148003002c762800b0002018c368805116362dbc1b78679047257fc11281f080a3429403140018196018c000858700a2497c5858bb100e2071c5d740718c6e01da028c00100a22fb403181c700c6002c1128e2280a30004031858f00a22d12000c3790da2000433b8a27032603fa000c06306f21b8c368800b00f60dbc33c80710172401caad8727111e243c0fe820504021684170880d093a1674b6385c70002000c2ad904d168901ee005806306622c2c2ce925f17624b6c03d91f3017a190c31b80032d962eba05ecb0b00c601dc7448169175d02e6368873080f72dbc513814b1745018e03d80b900c6041c07c406380f61b5c03180bd02225a2403d80bf01fd044603180bd0cea0a9403d81a910f61f8405c800b13761a0c6129621004228d45ab89ad224607f488a40bd8196018c03d81a910de3fac43888531072010c00589bb0cde1a0c9248bad2fd62ebc0ae8b9880c702f4031807b0172002c0838c2918da2ec44dd836f0cde163c51a41078d42002a05ec0630016167c05e925f00f606a443888390086002c0a18bb1029a19e455840bd8016167cad3925f1925018e00580630b3e041c0104063822201ec00580bd192604940318e6a817b01ec0d48871008602f4382816118d902f603d8043022204840d4886f1fd621c441c80bd032e1f04636412180f604843448ff106ea19dc092d2471925048600586771cd6324a088c1f700f502e60058ec50016167492f807b00b2082c61d814d289216840329699001e543a046c3c707960d74001407b80160234637820b01960234637800b0276496403d859f2d4a320c3708c9516ba2ecc61580b906ca0dd4ad987d90fae20e47f596c10e425d5c00140b98016023463792590196197a046c07b192a2d740658bb3047219dc368858f011a30acb4695fe811b044464c807b192a0f3c5ae80cb176608e433b85790172032c03d8c95001602341e7858f107e204412b852b1905044603d8c95079e2d740658bb30472002c32592ed028620f42998cc7019601ec64a86772d1a178a06fc359070a0e04378815e8173096c05c82ba81973b1400540b980f632549768ff5193101eead3800a808b0254b2e401b8006016400d965c80530f3c7b28220802b1a2c15d400b809601ec00a802900160d7c174855d1f69002e03d80152d9602e4014804b008a037c0058b57175a30944fa8bef18d20c1c36984e12ab5002e06f80cb005204440908c2709ae002c5bf41218222037c05c80cb005204845b78bf12336002a090c11101be032c01481210b22383c5f68c6a82430de408880df005201140388b99175e18dc0f141118da2037c05c8029008a2cac50f8b1b16b22c2c1bc8679263a40343108b5a81bf02e406580290096011408886d509c2048436880df16562c6c07f90691d1d037e022804b019602e408886d500521384090812517e2309c5d7859301bd0496022804b019602e400a81110daa01ec01484e1024215748178637024a2f1c5bf960f04aa027c6e194251ba10496025802909c202e4065812516de164c00541258da200a40228bed06f2289c51688a28243)))) (q (q (ReplayFast.packedGroup 6 0x18c37b8ec50416167461d9449006603245a3925f16a2168458e84b1014a03b203dc6cf01f901d6080800280e70374000400580e6368c0024073800a06640d488711072010c0028075046e50cc03d80730cee25dc4d480e9032d01ce03a8043035221c441c823700e501ee762800480eb0a54002406f8de2191c3a5862d2b820fea030d73f0676037a019c0632e7e5d041ac976f08ca00cc2d0842906ea43741d4400584d60012020c57d000100ce1ac94492896610a015c59d21522ffa00cc1190001001600285ed0d9e006401585b7000200cc07c81a92c2221ccb7e40338d420062015c0190b3a497c08740198032000413081a910e20014367858b0cee217200cc01904c25ae42e78261035221c441c8043041208dc08d40198056006425d859b04c217b4104823700c21bc40d488711072010c031819709b64d5200cc02b0bda00640968f96805700cc33c82610086082411b81a910e220e44bb80050d9e00ac42e8fe51f8d00ce1308043035221c400285ed144a205465785272bc900ae41c94330bda584482d8318800b01040d48871008601ec00281610a1d001602081a910e220e4021807b0e2217b40028329065a08dc23290a1220617cc0cb85cf0de21b3401580f7099500ae0208711046e440c0cb81a910e220e402185f9078e018c2008033028600ac018403380821c4411b8063220635ac0cb40318aa61122002c87d008201ec09c8133010a0c940188033011e44bc1a08005138601d42f38b04800b0104042808f068204cc03d8325027221f40d4887110161c4c37b806f02860b8c0028bf301120002047c07b0082048c0d488711016018c38986f706ce4a1c0e081bb00022ffc0378eed011303841b7818b172d01be8ba9130806321f403185ed006201bc1b285f51eea050c0158f5d029a08cc4fc86c5273501be077803110fa018c2f6833d0f92050c0158533029a3d7403783fd1eb5021609c80410e2217b41938237049a08b41149103032e1bc4abb87b92a3a147431640418bda1bdc147826106c233a419383292fe24284029824d045a010203dc6d700c61c442f6859b0ab20064042807b0dfa50ecba58871078e036c1044085a4be029200cc0630ab2093c00c9353049a082203dc7110bda007437e88711072052410490bf1f2d01ce33b8a3280d7098402f8bc8802b00540398c310a5601cc61883b100d501a61ba949d0ad500560348b31000201ec6448073186200240358217041600542ce8c751b0e2fe203dc073076230c2039c07b15fa16743fa8085177201ec57e8b6300e600041c7832d046e02fc05e895d011e322459895d717f2008482f80890132543a05fc0730b160002042cbb906de01ec57e80730002048c09d800918ea1624259903f19d614e40428c88817b0dbc81f95fe80f7067c03580bf033e0e3c039807b0b422cc404d8377057e02f42a9802080f701cc00080bf0012080c1b88da318ea12cc2c6809b00f64a5c1ca818519a902fe0cf80bf1b4601aa05fc009040601cc000858d06e2067c4ae915500f601aa05ec081248e4a5c7b1902280d701a47cb8afd1772002439b809f00d60cb40038465045604a45b9860b18e901ae5dc8afd013e1cdc0348f9716c602f46208fb51d360c940358047017e044c6c69326817f3e5c22e80bf01c63412035ce9b0cfa3ed419287371f2e3a2c1b3806b0226410435740bf88ba198c748839d01e502f65dc8afd013e1cdc0348f9716c604f485f859b24be35d47ba811280d301cc61889e100d202ae25d859500b246bc2ac8e930156334477040ab81a2035a034cc7500d216540398c3101562bf43fa8bb906e601640558afd21ce00243608c8880ef04a49b485392a1901ce0558afd00e601a41c780ab15fa0dc45b180770fb21df474e8c75097601fc6d18bb9060e02f401085933016048ca9640bdacba0d8485f853117361d3c76d407796c6448c03b40ab8156278405e80a78b32065495a92870ea6033414b85af120a029c31140bd815630c45b18599177240fc1b78307032a4ad494386b506ea49641c98c750fc2019a055c38f002a2fe437182170156082c6448c750012052c29c84b127da048ca2485a10a0a163cb2488168157016410b8553062d01a62ca87f5207d005661897e118621674000925f193e0214a7a838113c62cc4b428185051a01a48f39709002902162db8001011e16743fa925f1772327c7df858b015630c4042836f030a54c4acb8829096615b40d68c748157167492f87f50b6e331c61d854d015502164dd8685010a4a4c067820f271902162ce89bb24be327c2db800113c230c43428bb906de023c30782bb0dde0214058408fa0ee2572044c58b0ac630c427b86e10b46592c39081851126226c41187e11dbe4a5c5b195b31771020e2cf852f027622bc19995e280fb16fc2e180d528fd01ee2b1858d06ea491c1b38365193e3efc04d8185051a516a03bd217177101ce1018a7e80df097c2248002803f157c001801f237e068201fc035038e00fc01a90a5178a2ca40378c2100961c4407d8083011d01be0378b7d00e630845948035009642940e38c1d178a05bc07d4073807e1a848e8403f80ee2df4342804b183a19dc03d86d1006a42945948bc50f8e1c9c424880d00de308404486e926de464c03e8533007e291403980e0811303ec041921480df) (q (ReplayFast.packedGroup 6 0xdc04bd2170001023e04b8029011e02640528e9d0fb200a404c8019060e2304004408f811e01f401b8001012e1b4c0148099014e4a1c1ba81930031029e2c78096811f00dc0008029011e029a01bc037019e00a404c803700fa0dbc04b85890da60064aff82390096005201bc09b012e1624369802901323b1405280db0e2a1e0c01b837522aa02f61018008806f0294014809906ce0614004803703b501a62d180692971001600280bc802b001400a404d800a013204dc005013503de0028e988013001400440f3800a045201bc005006d028600280a081e3001415d40ef800a2932076c0051f9903a60028f4c81bf001428340dd800a18e206dc00508750366002903c81af00145ed40d1800a40fa067c0052b250336002895a819700144d940c9800a319a061c005153102fe0028aaa814b00145814099800a30da04bc00518f5023e00289ec811700146474089800a2f92042c005174102060028b8680fb00145df407b800a2512037c00516ed01ae0028aca80cb00145d54063800a2d5202fc005162501760028b3280a300145914043800a2bba01ec005157500ee0028b4c806b00145724029876200a2019c5a1040d00a6002804b002a00a4018c2170b3a125a015c0590b3602ac2ac891b222a0d747cb81ed04da026494f8326805300145818b67177e012c00a82390da227b401480ab1a723e5a014c005009600545b38bbf075a3b5c81f86d10e4e203441d8c7b047200dc0144019800a2d9a005c4bb0001001600286a100150016019803b003207dc005867d041206a443b88490086018c0158005242e368c43e8197248e0a74040837705c61b641a0833f0d96173c8be82d300623b4c00580630066010c0d48877109219f401d921710fa00ac0cb829d0db207dc1bb924706820cfc04086cb0b9e368c00c82e322fa08241698031252e06141ba800500021d9c438882310de00d491a84511d6e19a2018c553006214b4a8f8e7e806b34b4630402f805e0764850403187fa00c2019c04b0066001401e863b006a017c028806a806b00ec9998035006600f480e886f1fd618ec005803b000a01740328ab704aa022a02ec05d0015019601d803d00661b5c000806504aa40744378feb0c76022c0054065800a3db45ef403d8076002c340802b0dae001457c928d12360004638948b14f500ee031800b0412003e33e80c7028a182c0074017a17e196c024801680573f940054019861e0914104400b80960294002800b005600f4032801911e22bec89b910f194a21c443788531fd600ec25d838715f2082443686f1015603e201dc00514bd006600c806500560294b088ca4803300f400c84b90056002c2c3858d00020824b52854d007500660318065007a00ac0058209214201bc00c81e480df0014052961114be329200cc0a5029a00ac01e800b041200642d081f319ce21b4ab086d5217e1bec1b2886f06ea424200cc02b001600f410490a12c220534032803300de06a4438801910da55846c790bf22f2117c069901f13c60d9470883410ab2588a00cc6cf003101be015800b007a082407c806f1b1e3552037c0f9012e00ac005803d04124284055846280cb00f4015800b000a260c43e820900ca1a3c0558ce6807b002c0528005007a01ec031910f10e221bc4298feb00de2bec9248af909565a04078406f814a0014005802b00de443c4378feb10e2214c36b803d00f6018c8b68373176e49245da90850002522c514406f801601ec01e80a5000a329403789f480f700ac01e800b226e3a84052910f10e2202c002811d0a8a3cac000806fa1ce018a01ec02b0016001401e807b2c2201ba03dc98302120e12037c14d014a57940028f56807b002c01580a5000a00f48b68ea1085900f60528005029a3eb437d8871101600f44ff913715d22adc0a58d3b114a3aac1048f572a02369c23c8268807b02940028591007a0dcc652811d0cea4da4643403d974a4da4514403580c60ccc0618325041100ae002802b006a31cc0058afb0dae485c7bb4035805600d40018685000a276c19540358826018a015c685014a443c438800b0fea4a342c3803d000200d40c5806f005600d4379887d0fea00f4342928d001603a43b38f5117ee0dd41c584a92e8e1a2495d86aa805700140158ae880df1fd403e95d8806b1fd405280f900fa51fc737973c80571bdc3678d590069002e05280050dee443c04480010056002c07c8c3b1f0651244d685a103161dac630402b8b3a1fd4044807b10fa0004052910f10de3fac00286f700c601bc232865f06ca55941ba802b211e05342d085a303ce07f406c406f80c621f400080a5221e21bc7f5887110a61b5c4dd866f000a0c3492c8327065a26b4ad881230266329403791d9032e1bfc0424089814a443c4378feb0b3a1fd40ca806501f24a1c1ba8389211e12a42d086890b92418c3564085a49229f2032d04500c901ee0ad8064806700cc0258005165a1b5c03d8a930b3a497c05287f52c222c341b790b70b1600042c78725168d01ee00286d7165a03fc0cf83710406017c58e80430352498c438887b10e60dd43f0836507360c0c0cf80050d9e082472d97f901fa2d8485e8b0c806703fc002804b0dae00cc549807b0b3616545a3948b000101ee025800501fe00cc549925f014a443c439807b07622c32019c0050096) (ReplayFast.packedGroup 6 0x1e406888691fd6214443e82b505d603c49248018803b46e4b16401b8de6009c25c8021004613c200bc2f7001100464dd8683000b1a8400a8ec5028614cc00280c10b3a21f41b3836b2ae60be400e95bd0022072c48280d50b8900167628015028614cc663801b0032162c00a8ec50286005c00284550b16174c2ce802520ee0174036823909660f3c01b808f01263602012c4550b1619e4368836f2a62183c39394710ff603c441d8025055612141e384ab008900962e985f325da0f1c25580e8800b005436880171d8a00fc00280628037006422a858b002a174ca5d882710ae06041468166802f3b1403d802f01e2012c00a88c300360614060858b002e0194886800922621a2406d8099004a077a00bc01b0182061402580150b3a497c00c80171d8a41dc3778085016259e401b401b8096005446185330b3a497c762807b06ce41141b5801b1eea0be47ac8f5a805f3b142ce807b1376497c025866f0032005446185330b8a1684aa484550182033c0419130802f16744dd8ec50d06497c0188014800b08e4002400780520d9a000c061002e012c02c8001014a001a00bc87d00b21e6c00f4001802a21f40008009005e01e401e8043006a052c052800f267a005c29c88130b421db40be402f802a029438c8217018221ac0e5836b0286396ca3082a122b602ac06b40178a72052c1e7936c8003029403e80610001001e06793b28003192c0cf8079014a1c643378009001e001c00b805910fa007c07b800101e601dc2588539035633aa000c0a5019e02842a9804122220002003c64b033e01e405287190cde003c017806f019a1cdc1b9801f000e02243ae9573030a06dc3c18066805f192c027819f014a003c02c8737000e10cc01780a10aa61be4020402f801e067c39b8007014a21f400f875d2ae63a2c02380551a7612d419284330012012c00a802f029617246cc8d95196207f413f80770075013e0cf8009001e033cb70887d0e6e001c00f8c411a761d74ae983252ae63a2c02a804b002a00bc0a58764805f018c0328dbf0191007e02c87a10055005e04f806e801f003c091807500b209d402b801f2e820224004805b0aa603240a580171a46170c38c80cb065a0d9411582c3009e012c92f802f049a5d24a2f8764801f005c02c812307560cb41b282bd001e2f9a00bc05904ea01d402b81232e82022402d801706ea028c00485530192052c29985c9014a168c05340a3873e0ca202dc05b002e048c194839f0b95016e051812300ea016413a805706520e8c10c97410012016c01d40a38b96005e00b85bf00b209d403a801f01460eac1818057007600d402583b1002a257466b80848147005c2de85bf0246028cc5d4017802e0dd42d0805904ea01d402b81232e8202240048329073e173429985530192052c053c0b50e5d028e1ce8328802f1c6400b805904ea01d409197410012015c01d83ab0432170402dc32d06ce3bec8d2921100b5005e02c8275003e048cba08009065a0d9c1b290f305922f9c908801680af048c196823700b209d41d8801f001204a405f9741007a030c43e807900ea012c007802f002a00647ae83cf02de4bb4078883f0956204412b8042802f19fc0598057002d007e09196dd2892007c8829345198e029c0518158814f048cb6e8ec5042e16740e49449015a034c29981f30096230c06080150aaa482200fccc70a664d146d2831f00963b14b6e90fb264602b4461801f002901d60628123269e002403a805920be156488a980b2896086425f98a10c060a1203ac12300b2445414883a30d59004e0538040801b3e741978d4701ce03f47cf8f950a9a0e5c006815700e9003605b8d47002600347ca810181fa3e72009c0131dd2040435884e9001205d471940139f423e6c2e181010d6213742748009008238cc2b3816b1d82004c74441018ac20bf438340ff88a236340784003883e000a07ec421000503ee21c800281f3109c00140ef886a000a075c643000503a6217800281cf10dc00140db8a7a000a000c57f0001035e2c1800081ab16bc00040cf8b5a0002060c195000102ae2638000814f165c00040a58b2a0002050c4c1000102763818276813315641274091818a082a047c58f11cd022e2c58ea280ff1b0400440798b26030c07480d71b4602fc025808b008612ec99a807900fe02ac0a280eb0012191c1b0806b02c600f4b2e8307029642fc5cd8e78811701e437780d71ca612e46c5854d269e03a43b893350bc252344a3407981ae03a47be804b00f2035c88a81fd0b26005407480d7266a287407880bf0056030c677806a80f303c400a858700f21a2c03ed25f003101e600180f10dbe164c81c80a10f2501a60149246808b0f2c001403789663a12014d09f00520e2c18e83b1008900a618e887d13921a140f083b1251a00a418e887d01ce0dd400c80370d0a01e4078804b00d2005203cc69b0d4d01a6359868b0dbe08dc6c2828d00f100de02580150d4e0304344869b0b9603c43f485530c6e03ba014c3b1005207ac18a8ef480531a143fa85bf0b86035435540198032368c01b401980d2029403e8593005202641b7804b002a02743dd8a65003101a60478001006e569c00a86d101b200a404c807d06de162c434906520ee01a4045408f806e569c00a8091028500de0478037019d023e047807d006f))) (q (q (ReplayFast.packedGroup 5 0x7401783b1000200bc0138fe5003200c438b804b002a003c01683cf03d200ac404868920ca1ab41d185c90b4208f2018c04b002a00bc007802d0e321a9c0528689079e00ae00a85d303d2203c42b84550c9d009e0258015005e003c1ac80f10ba2009c0288a370c6e410a013c3b101e2012c00a800f0062018c032942b02de20fc00c8811004e00aa018c00f00120ec400085391456084a00ec02f07620072017c007005a00bc008807901be012c00a895d006200cc040806b079e006e11c826f043e03fc00d4033805a004406f8079009625743e3883d1106204401780150062008c0198237003a019425895f9044100ce01683cf04b603c47f2801a80630214070811f006900be00880c3007600b402e805f06de007403f8062805b00a402580d08057029492f4003805603e40018d40805704046a340298762001e04b802906ca0a3400381850056005403480190ba63b1403c8031005a0dc40c088591052591cadd802e806300a41b2828d000e0614015801500d20064338808a805b01e40c088591052591cadd802d001a0382017c02d001a00d2016c03f06e2010a015c87d254e00a46a183670042045c124401d80220072011c2392bfd007643e8023003a03d46b58f0f0042016422b401d81e2008c33e8079001a012c068925f018e00544ae80a50ba20074091800f065a037c11b90a12f9a5d2426f80490fd2154c227401d80f200744418811004e00ec1378084804f12cc110401d8ba2007431b802709660752013c03506e60212011c00d0032012c04d801512ba00bc01380f1005a037c36f868b070a00ac011402f803200542e9895d00f2016406e80df1c0e006c3e380eb046e1fe401d805f01860cb40ee812301de1dca012d045004a3464bca402d803201e44ae80d90f8e061c434402b8d16174c03c802b06ea0d9414680a92c66007442a863710760db2015c0792602223c449801d107218dc1b640278dde00340434023807602240428f6f0fc900362a6800c8037042c00c400d80461efc0258015001a03ac00d80510dc61aec00c8da300be0134368805920f2017406197f906f2224c0198720801b008c3df801b1ca601641b0800c804b00b4823822b1c5e5e52011c7a1004a008c012801b00720cb42329092804b1efc2a790790072009443e802b01bd007600e805e804b1efc2a790790072006c012823710fa00acb2e40258f7e153c83c8079002a03c42e8803901a2288c72940238a9e006c25c8534803b0dcc061401b815e1bcc01384b9003604f400e91b92e7e005401380210c3e12e4379801b027a007406f86d10972009c379801b0042187c09e8137003a) (ReplayFast.packedGroup 4 0x1ca40028d3c80130004394800501f203ec7c94007a5b60002002c001038600049948001064e0ca4029805900421f3c43e80050dd2103c1cb80d30e9a025413e4005a40215cc3b1958901c6244c8a3400180960014014800700160054368800900f2037c0078375000212dc2d1949d2bd1000600980290012037c00a86d1000e01e438a87bb0002003403280f326f6018a007c029001d001e0048006801700240058007800e0342005c009000e0014000800b0026005c00a86d1001201e406f87150fc21e0cc0591150246003c0fe83750032448c07681b90021006600b8001222a07f400480df002a1b4403c87150f0602fca4e81b2802f00042cd8009001a001c00280212cba497cb5190a108ca00945c2807301ca4e64192840900e1004e0048007000a002404080150cee0004368807900d6037c02e808d00350046004806b00f21b4401180c2801f0044068800901be01e400a86d1000200343e387f9002600fc03586e12972027c80385a1011a003c22884a08027034403c80150da2064c0618079002a02f405c401181a2002400a86d10102005c05f400f8016004a004c001012221f4014801e80030004025802f076200447da4001805e0ec41ac80090002021401d80890096003c00a8239003a03240a58011114a1cdc07b823a8003)) (q (ReplayFast.packedGroup 2 0x4400380050012003a003cf0b000d001600980048003071c0004013813a0002008d6c70001003ea448000801b464c000400b8abe0002004c00123161962003c007204204148b980ba800f0674000400580024064001c001000e1ca41949399000e000439480050012000c7ca400980021ca400480030002) (ReplayFast.packedGroup 0 0x10006001435782fb0006002c001800d0012081a002c717001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok45723 : (runProg 6 (evenMask 217) (s45723,get4 s45723 0) p45723).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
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
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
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
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4033 := (m.poolC true [11, 52] [2] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4157 := (m.poolC true [19, 44] [2] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [57] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 27] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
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
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h38 h63 h64 h76 h84 h90 h93 h94 h104 h112 h116 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u29 := (R u93 Z1447 93)
  have u102 := (R u38 Z1924 38)
  have u48 := (R u112 Z2454 112)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u128 := (R u126 (R u120 (R u112 Z3304 112) 120) 126)
  have u89 := (R u121 (R u93 (R u90 Z1268 90) 93) 121)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s45723 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3691,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z764,(R Z4746 u76 76),Z764,Z764⟩,⟨Z1799,Z5588,Z1799,Z1799⟩,⟨(R (R Z2608 u116 116) u122 122),Z7033,(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩⟩,⟨⟨(R Z189 u76 76),Z3873,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z983,(R Z4894 u76 76),Z983,Z983⟩,⟨(R u38 Z1943 38),Z5792,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u126 Z2807 126),(R Z7249 u28 28),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4138 u84 84),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1175 71),Z5049,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2209,(R Z6783 u28 28),Z2209,Z2209⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z7486 u116 116),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R Z571 u28 28),Z4463,(R Z571 u28 28),(R Z571 u28 28)⟩,⟨(R u93 Z1580 93),Z5241,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R Z2345 u125 125),Z6892,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3456,(R Z7733 u28 28),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3733,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u1 Z817 1),(R Z4772 u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1825,Z5621,Z1825,Z1825⟩,⟨Z2657,(R Z7097 u28 28),Z2657,Z2657⟩⟩,⟨⟨Z268,Z3955,Z268,Z268⟩,⟨(R u93 Z1067 93),Z4928,(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u71 Z2018 71),Z5864,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2864,Z7277,Z2864,Z2864⟩⟩,⟨⟨(R Z436 u89 89),(R Z4182 u84 84),(R Z436 u89 89),(R Z436 u89 89)⟩,⟨(R Z1229 u84 84),(R Z5098 u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2233,Z6812,Z2233,Z2233⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z7544 u116 116),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z653,Z4566,Z653,Z653⟩,⟨Z1640,Z5275,Z1640,Z1640⟩,⟨Z2401,Z6911,Z2401,Z2401⟩,⟨Z3509,(R (R Z7766 u28 28) u116 116),Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3783,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z897,(R Z4826 u76 76),Z897,Z897⟩,⟨Z1848,Z5668,Z1848,Z1848⟩,⟨Z2681,Z7154,Z2681,Z2681⟩⟩,⟨⟨(R u7 Z312 7),(R Z4018 u76 76),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1108,Z4982,Z1108,Z1108⟩,⟨(R u121 Z2121 121),Z6724,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2946 57),(R (R Z7360 u28 28) u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z493,Z4246,Z493,Z493⟩,⟨Z1374,(R Z5136 u84 84),Z1374,Z1374⟩,⟨Z2256,(R (R Z6843 u28 28) u104 104),Z2256,Z2256⟩,⟨Z3372,(R Z7594 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z685,Z4608,Z685,Z685⟩,⟨(R u65 Z1701 65),Z5431,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u112 Z2487 112),Z6955,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3547,(R Z7818 u104 104),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3823,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z942,(R Z4860 u76 76),Z942,Z942⟩,⟨(R Z1921 u102 102),Z5755,(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨Z2761,Z7207,Z2761,Z2761⟩⟩,⟨⟨(R u71 Z330 71),Z4070,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1139 7),Z5016,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2167,Z6749,Z2167,Z2167⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z7445 u28 28),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R Z541 u76 76),Z4424,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5179 u84 84),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R Z2292 u76 76),Z6868,(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z3427,(R Z7632 u116 116),Z3427,Z3427⟩⟩,⟨⟨(R u7 Z722 7),Z4688,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1761 u102 102),Z5468,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u121 Z2544 121),Z6988,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3707,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z782 u48 48),(R (R Z4753 u76 76) u84 84),(R Z782 u48 48),(R Z782 u48 48)⟩,⟨Z1813,Z5593,Z1813,Z1813⟩,⟨Z2613,Z7042,Z2613,Z2613⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3877,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R Z994 u28 28),(R Z4906 u84 84),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨Z1977,Z5805,Z1977,Z1977⟩,⟨Z2825,(R (R Z7255 u28 28) u116 116),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z368 71),(R Z4150 u84 84),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1194,(R Z5063 u84 84),Z1194,Z1194⟩,⟨Z2217,(R Z6791 u116 116),Z2217,Z2217⟩,⟨(R (R Z3120 u122 122) u128 128),Z7498,(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩,⟨⟨Z621,Z4478,Z621,Z621⟩,⟨(R u93 Z1590 93),Z5248,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u62 Z2354 62),(R Z6896 u104 104),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3471,(R Z7741 u28 28),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3739,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z840 65),(R Z4778 u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1829,Z5628,Z1829,Z1829⟩,⟨(R Z2661 u116 116),(R Z7105 u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨Z294,(R (R Z3980 u76 76) u84 84),Z294,Z294⟩,⟨Z1079,Z4933,Z1079,Z1079⟩,⟨(R u71 Z2023 71),Z6057,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R u120 (R Z2926 u116 116) 120) u128 128),(R Z7284 u104 104),(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R u120 (R Z2926 u116 116) 120) u128 128)⟩⟩,⟨⟨Z453,Z4206,Z453,Z453⟩,⟨(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),(R Z5118 u84 84),(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122)⟩,⟨Z2237,(R Z6816 u116 116),Z2237,Z2237⟩,⟨Z3322,(R Z7562 u116 116),Z3322,Z3322⟩⟩,⟨⟨Z663,Z4572,Z663,Z663⟩,⟨(R (R Z1655 u94 94) u128 128),Z5281,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R u63 Z2420 63),Z6919,(R u63 Z2420 63),(R u63 Z2420 63)⟩,⟨Z3519,(R Z7794 u116 116),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3789,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z909,(R Z4832 u76 76),Z909,Z909⟩,⟨(R Z1866 u104 104),Z5676,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R Z2691 u56 56),(R Z7164 u104 104),(R Z2691 u56 56),(R Z2691 u56 56)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4031 u76 76),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1115,Z4987,Z1115,Z1115⟩,⟨(R u121 Z2128 121),(R Z6729 u116 116),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2956 121),Z7398,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z500,Z4322,Z500,Z500⟩,⟨Z1384,(R Z5152 u84 84),Z1384,Z1384⟩,⟨(R Z2264 u48 48),Z6849,(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨Z3384,Z7605,Z3384,Z3384⟩⟩,⟨⟨(R Z701 u94 94),Z4628,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u38 Z1723 38),Z5437,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R (R u112 (R Z2504 u104 104) 112) u128 128),Z6964,(R (R u112 (R Z2504 u104 104) 112) u128 128),(R (R u112 (R Z2504 u104 104) 112) u128 128)⟩,⟨Z3572,(R Z7824 u104 104),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3833,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z964 u84 84),(R Z4866 u76 76),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u38 Z1927 38),Z5762,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R Z2769 u125 125),Z7211,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨Z334,Z4083,Z334,Z334⟩,⟨(R u7 Z1146 7),Z5023,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2177,Z6755,Z2177,Z2177⟩,⟨(R u121 Z3046 121),(R (R Z7451 u28 28) u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z547,Z4435,Z547,Z547⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),Z5209,(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨(R Z2316 u61 61),(R (R Z6876 u104 104) u116 116),(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3434,(R Z7668 u104 104),Z3434,Z3434⟩⟩,⟨⟨(R u71 Z736 71),Z4714,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1765,Z5476,Z1765,Z1765⟩,⟨(R u121 Z2551 121),(R Z6998 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3713,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u112 Z794 112),(R (R Z4759 u76 76) u84 84),(R u112 Z794 112),(R u112 Z794 112)⟩,⟨Z1817,Z5609,Z1817,Z1817⟩,⟨Z2632,Z7049,Z2632,Z2632⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3881,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1046,(R Z4913 u84 84),Z1046,Z1046⟩,⟨(R u7 Z1987 7),Z5823,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u63 Z2843 63),Z7265,(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4159 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1207 u56 56),(R Z5069 u84 84),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2222,Z6802,Z2222,Z2222⟩,⟨(R u62 Z3192 62),(R Z7512 u28 28),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u93 Z631 93),Z4492,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1614,Z5253,Z1614,Z1614⟩,⟨(R u62 Z2367 62),Z6900,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3491,(R (R Z7746 u28 28) u116 116),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3756,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z853 65),(R Z4800 u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1833,Z5641,Z1833,Z1833⟩,⟨Z2665,(R Z7133 u28 28),Z2665,Z2665⟩⟩,⟨⟨(R Z298 u102 102),(R Z3991 u76 76),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1090,Z4956,Z1090,Z1090⟩,⟨(R u57 Z2086 57),Z6714,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2933 57),(R Z7292 u116 116),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R Z466 u26 26),Z4215,(R Z466 u26 26),(R Z466 u26 26)⟩,⟨Z1341,(R Z5123 u84 84),Z1341,Z1341⟩,⟨Z2241,(R Z6829 u28 28),Z2241,Z2241⟩,⟨Z3337,Z7584,Z3337,Z3337⟩⟩,⟨⟨Z674,Z4583,Z674,Z674⟩,⟨(R u1 Z1663 1),Z5288,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u112 Z2431 112),Z6925,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3527,Z7800,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3801,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z919,(R Z4839 u76 76),Z919,Z919⟩,⟨Z1871,Z5685,Z1871,Z1871⟩,⟨(R Z2741 u61 61),Z7181,(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4036 u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1124 u94 94),Z4994,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2151,Z6737,Z2151,Z2151⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7413 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z515,Z4338,Z515,Z515⟩,⟨(R Z1389 u89 89),(R Z5159 u84 84),(R Z1389 u89 89),(R Z1389 u89 89)⟩,⟨Z2271,(R Z6858 u104 104),Z2271,Z2271⟩,⟨Z3390,Z7612,Z3390,Z3390⟩⟩,⟨⟨Z705,Z4642,Z705,Z705⟩,⟨Z1740,Z5445,Z1740,Z1740⟩,⟨(R u57 Z2509 57),(R Z6969 u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3610,Z7831,Z3610,Z3610⟩⟩⟩,⟨⟨⟨Z160,Z3859,Z160,Z160⟩,⟨Z969,(R Z4872 u76 76),Z969,Z969⟩,⟨(R u38 Z1931 38),Z5774,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u62 Z2777 62),Z7220,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u7 Z338 7),Z4100,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1161 71),Z5030,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2186 u122 122),(R Z6762 u116 116),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u121 Z3059 121),(R Z7463 u104 104),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z553,Z4447,Z553,Z553⟩,⟨(R u62 Z1516 62),Z5216,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R Z2321 u61 61),Z6884,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3443,(R Z7693 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u71 Z745 71),(R Z4734 u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1788,Z5483,Z1788,Z1788⟩,⟨Z2581,(R Z7017 u104 104),Z2581,Z2581⟩,Z3658⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3719,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u112 Z804 112),(R (R Z4764 u76 76) u84 84),(R u112 Z804 112),(R u112 Z804 112)⟩,⟨Z1821,Z5615,Z1821,Z1821⟩,⟨Z2651,(R Z7072 u28 28),Z2651,Z2651⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3885,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u93 Z1054 93),(R Z4919 u84 84),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u7 Z1995 7),Z5833,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u120 Z2855 120),(R Z7270 u116 116),(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4170 u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1222,(R Z5092 u84 84),Z1222,Z1222⟩,⟨Z2226,Z6807,Z2226,Z2226⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R (R Z7529 u28 28) u116 116),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u93 Z641 93),Z4499,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R (R Z1631 u28 28) u64 64),Z5269,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u126 Z2384 126),Z6906,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3503,(R (R Z7754 u28 28) u104 104),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3776,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z877,(R Z4805 u76 76),Z877,Z877⟩,⟨Z1837,Z5663,Z1837,Z1837⟩,⟨Z2674,Z7146,Z2674,Z2674⟩⟩,⟨⟨(R u7 Z306 7),(R Z4004 u76 76),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1101,Z4962,Z1101,Z1101⟩,⟨(R u121 Z2112 121),Z6719,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z2939 57),(R Z7333 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u90 Z483 90),Z4231,(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R Z1364 u28 28),(R Z5130 u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2246,(R Z6839 u28 28),Z2246,Z2246⟩,⟨Z3353,(R Z7590 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z678,Z4602,Z678,Z678⟩,⟨(R u65 Z1694 65),Z5301,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2440,Z6942,Z2440,Z2440⟩,⟨Z3533,(R Z7808 u104 104),Z3533,Z3533⟩⟩⟩,⟨⟨⟨Z87,Z3808,Z87,Z87⟩,⟨Z935,(R Z4844 u76 76),Z935,Z935⟩,⟨Z1897,Z5698,Z1897,Z1897⟩,⟨Z2749,Z7195,Z2749,Z2749⟩⟩,⟨⟨(R u71 Z326 71),(R Z4050 u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1129,Z5000,Z1129,Z1129⟩,⟨Z2161,(R Z6743 u104 104),Z2161,Z2161⟩,⟨(R u57 Z3020 57),(R Z7421 u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z531,Z4362,Z531,Z531⟩,⟨(R u90 Z1421 90),(R Z5167 u84 84),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u112 Z2279 112),(R Z6864 u104 104),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3420,Z7620,Z3420,Z3420⟩⟩,⟨⟨(R u7 Z714 7),Z4679,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1753,Z5452,Z1753,Z1753⟩,⟨(R u121 Z2535 121),Z6978,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3615,(R (R Z7846 u104 104) u116 116),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z164,Z3863,Z164,Z164⟩,⟨Z976,(R Z4881 u76 76),Z976,Z976⟩,⟨(R u38 Z1937 38),Z5781,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u62 Z2790 62),(R Z7238 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 Z342 7),Z4115,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1169 71),Z5042,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2194,Z6773,Z2194,Z2194⟩,⟨Z3079,(R Z7477 u116 116),Z3079,Z3079⟩⟩,⟨⟨Z561,Z4452,Z561,Z561⟩,⟨(R u63 Z1560 63),Z5235,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2334,Z6888,Z2334,Z2334⟩,⟨Z3449,Z7708,Z3449,Z3449⟩⟩,⟨⟨(R u71 Z751 71),(R Z4741 u76 76),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1793,Z5497,Z1793,Z1793⟩,⟨Z2586,Z7023,Z2586,Z2586⟩,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3692,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z770,(R Z4747 u76 76),Z770,Z770⟩,⟨Z1803,Z5589,Z1803,Z1803⟩,⟨(R (R Z2610 u116 116) u122 122),(R Z7034 u116 116),(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩⟩,⟨⟨(R Z190 u84 84),Z3874,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z986,(R Z4896 u76 76),Z986,Z986⟩,⟨(R u38 Z1945 38),Z5794,(R u38 Z1945 38),(R u38 Z1945 38)⟩,⟨(R u126 (R u120 Z2809 120) 126),(R Z7250 u28 28),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4139 u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1182,Z5052,Z1182,Z1182⟩,⟨Z2210,Z6784,Z2210,Z2210⟩,⟨Z3107,Z7490,Z3107,Z3107⟩⟩,⟨⟨(R Z572 u28 28),Z4474,(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R u93 Z1581 93),Z5242,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R Z2346 u125 125),Z6893,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3458,(R Z7734 u28 28),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3735,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u1 Z823 1),(R Z4774 u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1826,Z5623,Z1826,Z1826⟩,⟨Z2658,Z7100,Z2658,Z2658⟩⟩,⟨⟨Z284,Z3967,Z284,Z284⟩,⟨Z1072,Z4929,Z1072,Z1072⟩,⟨(R u71 Z2019 71),Z5969,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z2877 u127 127),(R Z7278 u104 104),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨Z440,(R Z4183 u84 84),Z440,Z440⟩,⟨(R (R Z1256 u26 26) u29 29),(R Z5100 u84 84),(R (R Z1256 u26 26) u29 29),(R (R Z1256 u26 26) u29 29)⟩,⟨Z2234,(R Z6813 u104 104),Z2234,Z2234⟩,⟨Z3318,(R Z7547 u104 104),Z3318,Z3318⟩⟩,⟨⟨Z654,Z4567,Z654,Z654⟩,⟨Z1649,Z5277,Z1649,Z1649⟩,⟨(R u63 Z2413 63),(R Z6912 u104 104),(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3512,(R (R Z7768 u28 28) u116 116),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3784,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u90 Z899 90),(R Z4828 u76 76),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1853,Z5670,Z1853,Z1853⟩,⟨Z2682,(R Z7156 u116 116),Z2682,Z2682⟩⟩,⟨⟨(R u7 Z314 7),(R Z4026 u76 76),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1109,Z4983,Z1109,Z1109⟩,⟨(R u121 Z2123 121),Z6725,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2947 57),Z7371,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z496,Z4247,Z496,Z496⟩,⟨Z1375,(R Z5148 u84 84),Z1375,Z1375⟩,⟨Z2257,(R Z6844 u28 28),Z2257,Z2257⟩,⟨Z3373,(R (R Z7595 u28 28) u116 116),Z3373,Z3373⟩⟩,⟨⟨Z689,Z4614,Z689,Z689⟩,⟨(R u65 Z1703 65),Z5433,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u112 Z2493 112),(R Z6957 u116 116),(R u112 Z2493 112),(R u112 Z2493 112)⟩,⟨Z3550,Z7820,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3824,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z943,(R Z4862 u76 76),Z943,Z943⟩,⟨(R Z1922 u102 102),Z5756,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2764,Z7208,Z2764,Z2764⟩⟩,⟨⟨(R u71 Z331 71),Z4071,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1141 7),Z5017,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2171,Z6751,Z2171,Z2171⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7446 u28 28),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R Z543 u76 76),Z4430,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u93 Z1487 93),(R Z5181 u84 84),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2295,(R Z6869 u104 104),Z2295,Z2295⟩,⟨Z3428,Z7636,Z3428,Z3428⟩⟩,⟨⟨(R u7 Z723 7),Z4695,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1762,Z5469,Z1762,Z1762⟩,⟨(R u121 Z2547 121),(R Z6993 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3708,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z783 u48 48),(R (R Z4755 u76 76) u84 84),(R Z783 u48 48),(R Z783 u48 48)⟩,⟨Z1814,Z5594,Z1814,Z1814⟩,⟨Z2619,(R Z7043 u28 28),Z2619,Z2619⟩⟩,⟨⟨Z194,Z3878,Z194,Z194⟩,⟨(R Z996 u28 28),(R Z4909 u84 84),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R u7 Z1981 7),Z5807,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u63 Z2836 63),Z7258,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R Z386 u104 104),(R Z4151 u84 84),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨Z1203,(R Z5065 u84 84),Z1203,Z1203⟩,⟨Z2219,Z6793,Z2219,Z2219⟩,⟨(R (R (R Z3123 u116 116) u122 122) u128 128),(R Z7499 u116 116),(R (R (R Z3123 u116 116) u122 122) u128 128),(R (R (R Z3123 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R Z625 u29 29),Z4480,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u93 Z1591 93),Z5249,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u62 (R u38 Z2356 38) 62),Z6897,(R u62 (R u38 Z2356 38) 62),(R u62 (R u38 Z2356 38) 62)⟩,⟨Z3472,(R Z7742 u28 28),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3741,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z843 65),(R Z4779 u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1830,Z5630,Z1830,Z1830⟩,⟨(R Z2662 u116 116),(R Z7116 u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R Z295 u102 102),(R Z3982 u76 76),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1082,Z4935,Z1082,Z1082⟩,⟨(R u38 Z2031 38),(R Z6061 u28 28),(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨(R (R u120 (R Z2928 u104 104) 120) u128 128),(R (R Z7285 u104 104) u116 116),(R (R u120 (R Z2928 u104 104) 120) u128 128),(R (R u120 (R Z2928 u104 104) 120) u128 128)⟩⟩,⟨⟨Z455,Z4207,Z455,Z455⟩,⟨(R (R u90 (R Z1338 u89 89) 90) u122 122),(R Z5119 u84 84),(R (R u90 (R Z1338 u89 89) 90) u122 122),(R (R u90 (R Z1338 u89 89) 90) u122 122)⟩,⟨Z2238,Z6817,Z2238,Z2238⟩,⟨Z3326,(R Z7566 u116 116),Z3326,Z3326⟩⟩,⟨⟨Z666,Z4575,Z666,Z666⟩,⟨(R (R Z1656 u94 94) u128 128),Z5283,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R Z2423 u48 48),Z6920,(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3521,Z7797,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3795,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u90 Z910 90),(R Z4833 u76 76),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R (R Z1867 u104 104) u116 116),Z5678,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨Z2719,(R (R Z7165 u104 104) u116 116),Z2719,Z2719⟩⟩,⟨⟨(R u71 Z318 71),(R Z4033 u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1118,Z4989,Z1118,Z1118⟩,⟨Z2131,Z6731,Z2131,Z2131⟩,⟨(R u121 Z2961 121),Z7407,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z503,Z4330,Z503,Z503⟩,⟨Z1386,(R Z5153 u84 84),Z1386,Z1386⟩,⟨(R Z2268 u48 48),Z6852,(R Z2268 u48 48),(R Z2268 u48 48)⟩,⟨Z3385,(R Z7607 u104 104),Z3385,Z3385⟩⟩,⟨⟨(R Z702 u94 94),Z4631,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u38 Z1724 38),Z5438,(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨(R (R u112 (R Z2505 u104 104) 112) u128 128),Z6965,(R (R u112 (R Z2505 u104 104) 112) u128 128),(R (R u112 (R Z2505 u104 104) 112) u128 128)⟩,⟨Z3574,(R (R Z7825 u104 104) u116 116),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3835,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z966 u84 84),(R Z4868 u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u38 Z1928 38),Z5763,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R Z2770 u125 125),(R Z7213 u116 116),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u7 Z335 7),Z4087,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1148 7),Z5024,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2180,Z6756,Z2180,Z2180⟩,⟨(R u121 Z3047 121),(R Z7459 u116 116),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z548,Z4436,Z548,Z548⟩,⟨(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),Z5210,(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125)⟩,⟨(R Z2318 u61 61),(R Z6879 u116 116),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3437,(R Z7676 u116 116),Z3437,Z3437⟩⟩,⟨⟨(R u71 Z739 71),Z4715,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1773,Z5477,Z1773,Z1773⟩,⟨Z2556,(R (R Z6999 u28 28) u116 116),Z2556,Z2556⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3715,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z798,(R (R Z4760 u76 76) u84 84),Z798,Z798⟩,⟨Z1818,Z5611,Z1818,Z1818⟩,⟨Z2634,(R Z7051 u116 116),Z2634,Z2634⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3882,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1047 u29 29),(R Z4915 u84 84),(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨(R u7 Z1990 7),Z5824,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z2848 u56 56),Z7266,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4165 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1210,(R Z5071 u84 84),Z1210,Z1210⟩,⟨Z2223,Z6803,Z2223,Z2223⟩,⟨(R u62 Z3193 62),Z7518,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨Z632,Z4494,Z632,Z632⟩,⟨(R (R Z1628 u28 28) u64 64),Z5254,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u62 (R u38 Z2368 38) 62),Z6901,(R u62 (R u38 Z2368 38) 62),(R u62 (R u38 Z2368 38) 62)⟩,⟨Z3498,(R (R Z7749 u28 28) u104 104),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3757,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u65 Z856 65),(R Z4801 u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1834,Z5643,Z1834,Z1834⟩,⟨Z2668,(R (R Z7135 u28 28) u116 116),Z2668,Z2668⟩⟩,⟨⟨(R u7 Z302 7),(R Z3998 u76 76),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1097,Z4957,Z1097,Z1097⟩,⟨(R u57 Z2089 57),Z6715,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2935 57),(R Z7322 u28 28),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u90 Z472 90),Z4218,(R u90 Z472 90),(R u90 Z472 90)⟩,⟨Z1358,(R Z5125 u84 84),Z1358,Z1358⟩,⟨Z2242,Z6832,Z2242,Z2242⟩,⟨Z3341,(R Z7586 u116 116),Z3341,Z3341⟩⟩,⟨⟨Z675,Z4584,Z675,Z675⟩,⟨(R u1 Z1672 1),Z5290,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u112 Z2432 112),Z6926,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3528,(R Z7801 u116 116),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3803,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z924,(R Z4840 u76 76),Z924,Z924⟩,⟨(R u38 Z1877 38),Z5693,(R u38 Z1877 38),(R u38 Z1877 38)⟩,⟨(R Z2743 u61 61),Z7189,(R Z2743 u61 61),(R Z2743 u61 61)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4042 u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1126 u94 94),Z4996,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2157,(R Z6738 u28 28),Z2157,Z2157⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7416,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z517,Z4347,Z517,Z517⟩,⟨(R Z1390 u89 89),(R Z5160 u84 84),(R Z1390 u89 89),(R Z1390 u89 89)⟩,⟨(R u112 Z2273 112),Z6859,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3412,(R Z7613 u104 104),Z3412,Z3412⟩⟩,⟨⟨(R u7 Z707 7),Z4643,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1741,Z5448,Z1741,Z1741⟩,⟨(R u57 Z2512 57),Z6971,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3611,(R Z7834 u104 104),Z3611,Z3611⟩⟩⟩,⟨⟨⟨Z161,Z3860,Z161,Z161⟩,⟨Z971,(R Z4874 u76 76),Z971,Z971⟩,⟨(R u38 Z1933 38),Z5775,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u62 (R u38 Z2780 38) 62),(R Z7222 u104 104),(R u62 (R u38 Z2780 38) 62),(R u62 (R u38 Z2780 38) 62)⟩⟩,⟨⟨(R u7 Z339 7),Z4103,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1163 71),Z5031,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2187 u122 122),Z6767,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u121 Z3060 121),(R Z7466 u116 116),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z555,Z4448,Z555,Z555⟩,⟨(R u62 Z1520 62),Z5217,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2323,Z6885,Z2323,Z2323⟩,⟨Z3445,(R (R Z7695 u28 28) u116 116),Z3445,Z3445⟩⟩,⟨⟨(R u71 Z746 71),(R Z4736 u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1789,Z5484,Z1789,Z1789⟩,⟨Z2582,Z7018,Z2582,Z2582⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3722,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z805 u76 76),(R (R Z4766 u76 76) u84 84),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1822,Z5617,Z1822,Z1822⟩,⟨Z2652,Z7078,Z2652,Z2652⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3886,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1056,Z4922,Z1056,Z1056⟩,⟨(R u7 Z1996 7),Z5853,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u120 Z2857 120),(R Z7273 u104 104),(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4171 u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u120 Z1223 120),(R Z5094 u84 84),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2228,(R Z6808 u28 28),Z2228,Z2228⟩,⟨(R u63 Z3231 63),Z7539,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u93 Z644 93),Z4506,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R (R Z1632 u28 28) u64 64),Z5271,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R u126 (R u112 Z2386 112) 126),(R Z6907 u28 28),(R u126 (R u112 Z2386 112) 126),(R u126 (R u112 Z2386 112) 126)⟩,⟨Z3505,(R (R Z7757 u28 28) u116 116),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3778,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z885 u26 26),(R Z4807 u76 76),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1838,Z5664,Z1838,Z1838⟩,⟨Z2675,(R Z7147 u104 104),Z2675,Z2675⟩⟩,⟨⟨(R u7 Z308 7),(R Z4010 u76 76),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1102,Z4964,Z1102,Z1102⟩,⟨(R u121 Z2115 121),Z6720,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z2940 57),Z7335,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u90 Z485 90),Z4232,(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R Z1366 u28 28),(R Z5132 u84 84),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2250,(R Z6840 u28 28),Z2250,Z2250⟩,⟨Z3355,(R Z7591 u28 28),Z3355,Z3355⟩⟩,⟨⟨Z679,Z4603,Z679,Z679⟩,⟨(R u65 Z1695 65),Z5303,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2453 u127 127),(R Z6944 u116 116),(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3534,(R Z7809 u104 104),Z3534,Z3534⟩⟩⟩,⟨⟨⟨Z88,Z3809,Z88,Z88⟩,⟨Z938,(R Z4845 u76 76),Z938,Z938⟩,⟨Z1914,Z5700,Z1914,Z1914⟩,⟨Z2755,Z7198,Z2755,Z2755⟩⟩,⟨⟨(R u71 Z327 71),(R Z4051 u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1132 7),Z5012,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2162,Z6744,Z2162,Z2162⟩,⟨(R u57 Z3021 57),(R Z7434 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z535,Z4364,Z535,Z535⟩,⟨(R u90 Z1424 90),(R Z5168 u84 84),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u112 Z2280 112),Z6865,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3422,(R Z7624 u104 104),Z3422,Z3422⟩⟩,⟨⟨(R u7 Z716 7),Z4680,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1754,Z5464,Z1754,Z1754⟩,⟨(R u121 Z2538 121),Z6984,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3616,(R Z7852 u116 116),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z166,Z3864,Z166,Z166⟩,⟨Z977,(R Z4889 u76 76),Z977,Z977⟩,⟨(R u38 Z1939 38),Z5784,(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u62 (R u38 Z2792 38) 62),Z7241,(R u62 (R u38 Z2792 38) 62),(R u62 (R u38 Z2792 38) 62)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4123 u84 84),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1171 71),Z5043,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2196,Z6779,Z2196,Z2196⟩,⟨(R Z3092 u64 64),(R Z7480 u104 104),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z564,Z4454,Z564,Z564⟩,⟨(R u63 Z1571 63),Z5237,(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨Z2336,Z6889,Z2336,Z2336⟩,⟨Z3451,(R Z7713 u104 104),Z3451,Z3451⟩⟩,⟨⟨Z754,(R Z4742 u76 76),Z754,Z754⟩,⟨Z1794,Z5499,Z1794,Z1794⟩,⟨Z2596,(R Z7025 u116 116),Z2596,Z2596⟩,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3694,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z775,(R Z4749 u76 76),Z775,Z775⟩,⟨Z1805,Z5590,Z1805,Z1805⟩,⟨(R Z2611 u122 122),Z7038,(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3875,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z989,(R Z4899 u76 76),Z989,Z989⟩,⟨(R u38 Z1949 38),Z5802,(R u38 Z1949 38),(R u38 Z1949 38)⟩,⟨(R u126 (R u120 Z2813 120) 126),(R Z7253 u28 28),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4142 u84 84),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1183,(R Z5058 u84 84),Z1183,Z1183⟩,⟨Z2212,Z6786,Z2212,Z2212⟩,⟨(R (R (R Z3118 u116 116) u122 122) u128 128),(R Z7491 u28 28),(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R (R Z3118 u116 116) u122 122) u128 128)⟩⟩,⟨⟨Z599,Z4475,Z599,Z599⟩,⟨(R u93 Z1582 93),Z5243,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R Z2347 u125 125),Z6894,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3469,(R Z7737 u28 28),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3737,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u1 Z825 1),(R Z4775 u76 76),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1827,Z5626,Z1827,Z1827⟩,⟨Z2659,Z7103,Z2659,Z2659⟩⟩,⟨⟨Z285,(R (R Z3978 u76 76) u84 84),Z285,Z285⟩,⟨Z1076,Z4931,Z1076,Z1076⟩,⟨(R u71 Z2021 71),Z6029,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u120 Z2908 120),(R Z7281 u116 116),(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨Z441,Z4195,Z441,Z441⟩,⟨(R u90 Z1328 90),(R Z5115 u84 84),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2235,Z6814,Z2235,Z2235⟩,⟨Z3319,(R Z7555 u116 116),Z3319,Z3319⟩⟩,⟨⟨Z657,Z4570,Z657,Z657⟩,⟨(R Z1653 u94 94),Z5279,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u63 Z2415 63),Z6913,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3515,(R Z7777 u104 104),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3786,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u90 Z907 90),(R Z4829 u76 76),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1859,Z5674,Z1859,Z1859⟩,⟨Z2686,(R Z7158 u104 104),Z2686,Z2686⟩⟩,⟨⟨(R u7 Z315 7),(R Z4027 u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1112,Z4985,Z1112,Z1112⟩,⟨(R u121 Z2125 121),(R Z6726 u104 104),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z7378 u104 104),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z497,Z4248,Z497,Z497⟩,⟨Z1376,(R Z5149 u84 84),Z1376,Z1376⟩,⟨Z2258,(R Z6845 u28 28),Z2258,Z2258⟩,⟨Z3375,(R Z7596 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z691,Z4615,Z691,Z691⟩,⟨(R u65 Z1704 65),Z5434,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R u112 (R Z2501 u104 104) 112) u128 128),(R Z6961 u28 28),(R (R u112 (R Z2501 u104 104) 112) u128 128),(R (R u112 (R Z2501 u104 104) 112) u128 128)⟩,⟨Z3551,(R Z7821 u116 116),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3825,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z958,(R Z4863 u76 76),Z958,Z958⟩,⟨Z1923,Z5757,Z1923,Z1923⟩,⟨(R Z2766 u125 125),Z7209,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u71 Z332 71),Z4074,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1143 7),Z5019,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2173,Z6753,Z2173,Z2173⟩,⟨(R u57 Z3033 57),(R Z7449 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z544 u76 76),Z4431,(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R Z5185 u84 84),(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125)⟩,⟨Z2297,(R Z6872 u116 116),Z2297,Z2297⟩,⟨Z3430,Z7639,Z3430,Z3430⟩⟩,⟨⟨(R u7 Z725 7),Z4703,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1763 u102 102),Z5471,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u121 Z2548 121),(R Z6995 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3710,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z787,(R (R Z4756 u76 76) u84 84),Z787,Z787⟩,⟨Z1815,Z5596,Z1815,Z1815⟩,⟨Z2620,Z7046,Z2620,Z2620⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3879,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1023,(R Z4911 u84 84),Z1023,Z1023⟩,⟨(R u7 Z1984 7),Z5809,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u63 Z2839 63),Z7261,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨Z387,(R Z4154 u84 84),Z387,Z387⟩,⟨(R Z1205 u56 56),(R Z5067 u84 84),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2220,Z6795,Z2220,Z2220⟩,⟨(R u62 Z3188 62),Z7500,(R u62 Z3188 62),(R u62 Z3188 62)⟩⟩,⟨⟨(R u93 Z628 93),Z4482,(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R Z1604 u127 127),Z5250,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u62 Z2358 62),Z6898,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3475,(R (R Z7743 u28 28) u104 104),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3753,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z847 65),(R Z4780 u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1831,Z5638,Z1831,Z1831⟩,⟨(R Z2663 u116 116),Z7124,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R Z296 u102 102),(R Z3983 u76 76),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1084,Z4953,Z1084,Z1084⟩,⟨(R (R Z2055 u48 48) u56 56),(R Z6409 u28 28),(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,⟨(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128),(R Z7288 u116 116),(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128),(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128)⟩⟩,⟨⟨(R Z461 u26 26),Z4208,(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122),(R Z5121 u84 84),(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122)⟩,⟨Z2239,Z6818,Z2239,Z2239⟩,⟨Z3328,(R Z7568 u28 28),Z3328,Z3328⟩⟩,⟨⟨Z667,Z4576,Z667,Z667⟩,⟨(R (R Z1658 u94 94) u128 128),Z5286,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u112 Z2428 112),Z6921,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3524,(R Z7798 u104 104),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3799,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z913 u84 84),(R Z4834 u76 76),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R (R Z1869 u104 104) u116 116),Z5681,(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨Z2735,(R Z7168 u116 116),Z2735,Z2735⟩⟩,⟨⟨(R u71 Z319 71),(R Z4034 u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1121,Z4992,Z1121,Z1121⟩,⟨Z2136,Z6733,Z2136,Z2136⟩,⟨(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),(R Z7409 u116 116),(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125)⟩⟩,⟨⟨Z512,Z4331,Z512,Z512⟩,⟨Z1387,(R Z5155 u84 84),Z1387,Z1387⟩,⟨(R u112 Z2269 112),Z6856,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3386,Z7608,Z3386,Z3386⟩⟩,⟨⟨(R Z703 u94 94),Z4635,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1726,Z5439,Z1726,Z1726⟩,⟨(R (R u112 (R Z2506 u104 104) 112) u128 128),Z6967,(R (R u112 (R Z2506 u104 104) 112) u128 128),(R (R u112 (R Z2506 u104 104) 112) u128 128)⟩,⟨Z3575,(R Z7828 u116 116),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z141,Z3854,Z141,Z141⟩,⟨(R Z967 u84 84),(R Z4870 u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u38 Z1929 38),Z5764,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R Z2771 u125 125),(R Z7217 u28 28),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u7 Z336 7),Z4091,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1149 7),Z5025,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2183 u122 122),Z6757,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u121 Z3048 121),Z7461,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z550,Z4439,Z550,Z550⟩,⟨(R (R u93 (R Z1499 u89 89) 93) u125 125),Z5212,(R (R u93 (R Z1499 u89 89) 93) u125 125),(R (R u93 (R Z1499 u89 89) 93) u125 125)⟩,⟨(R Z2319 u61 61),(R Z6881 u116 116),(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3439,(R Z7688 u28 28),Z3439,Z3439⟩⟩,⟨⟨(R u71 Z740 71),Z4716,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1782,Z5479,Z1782,Z1782⟩,⟨Z2560,(R Z7007 u116 116),Z2560,Z2560⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3716,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u112 Z799 112),(R (R Z4762 u76 76) u84 84),(R u112 Z799 112),(R u112 Z799 112)⟩,⟨Z1819,Z5612,Z1819,Z1819⟩,⟨Z2635,Z7062,Z2635,Z2635⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3883,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1049 u29 29),(R Z4916 u84 84),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u7 Z1992 7),Z5826,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u120 Z2852 120),(R Z7267 u104 104),(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4166 u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u120 Z1212 120),(R Z5089 u84 84),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2224,(R Z6804 u116 116),Z2224,Z2224⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R Z7520 u116 116),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u93 Z635 93),Z4495,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R (R Z1629 u28 28) u64 64),Z5256,(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R u126 (R u112 Z2377 112) 126),Z6903,(R u126 (R u112 Z2377 112) 126),(R u126 (R u112 Z2377 112) 126)⟩,⟨Z3500,(R (R Z7752 u28 28) u116 116),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z35,Z3763,Z35,Z35⟩,⟨(R Z859 u89 89),(R Z4803 u76 76),(R Z859 u89 89),(R Z859 u89 89)⟩,⟨Z1835,Z5645,Z1835,Z1835⟩,⟨Z2669,(R Z7143 u116 116),Z2669,Z2669⟩⟩,⟨⟨(R u7 Z304 7),(R Z3999 u76 76),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1098,Z4958,Z1098,Z1098⟩,⟨(R u57 Z2091 57),Z6717,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z2936 57),Z7325,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z473,Z4219,Z473,Z473⟩,⟨(R Z1362 u28 28),(R Z5128 u84 84),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2244,Z6835,Z2244,Z2244⟩,⟨Z3351,(R Z7588 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z676,Z4590,Z676,Z676⟩,⟨(R u65 Z1689 65),Z5298,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u112 Z2434 112),Z6928,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3530,(R Z7803 u104 104),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3805,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z926,(R Z4841 u76 76),Z926,Z926⟩,⟨(R u38 Z1879 38),Z5694,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R Z2744 u61 61),(R Z7192 u28 28),(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4043 u76 76),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1127 u94 94),Z4997,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2159,Z6740,Z2159,Z2159⟩,⟨Z3018,(R Z7418 u104 104),Z3018,Z3018⟩⟩,⟨⟨Z518,Z4351,Z518,Z518⟩,⟨(R Z1391 u89 89),(R Z5163 u84 84),(R Z1391 u89 89),(R Z1391 u89 89)⟩,⟨(R u112 Z2274 112),(R Z6861 u116 116),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3413,Z7614,Z3413,Z3413⟩⟩,⟨⟨(R u7 Z710 7),Z4644,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1746,Z5449,Z1746,Z1746⟩,⟨(R u57 Z2518 57),Z6974,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3613,(R (R Z7835 u104 104) u116 116),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z162,Z3861,Z162,Z162⟩,⟨Z973,(R Z4877 u76 76),Z973,Z973⟩,⟨(R u38 Z1935 38),Z5777,(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u62 Z2781 62),Z7223,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u7 Z340 7),Z4107,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1165 71),Z5032,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2188 u122 122),(R Z6769 u28 28),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R Z3069 u127 127),(R Z7469 u104 104),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z557,Z4450,Z557,Z557⟩,⟨Z1553,Z5218,Z1553,Z1553⟩,⟨Z2325,Z6886,Z2325,Z2325⟩,⟨Z3446,Z7698,Z3446,Z3446⟩⟩,⟨⟨(R u71 Z748 71),(R Z4738 u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1790,Z5486,Z1790,Z1790⟩,⟨Z2584,(R Z7020 u116 116),Z2584,Z2584⟩,Z3671⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3725,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z811,(R Z4769 u76 76),Z811,Z811⟩,⟨Z1823,Z5619,Z1823,Z1823⟩,⟨Z2655,(R Z7080 u116 116),Z2655,Z2655⟩⟩,⟨⟨Z247,(R Z3895 u76 76),Z247,Z247⟩,⟨(R u93 Z1058 93),Z4925,(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u7 Z1997 7),Z5855,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u120 Z2858 120),Z7275,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4174 u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u120 Z1224 120),(R Z5096 u84 84),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2230,Z6810,Z2230,Z2230⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7540,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z647,Z4554,Z647,Z647⟩,⟨Z1637,Z5272,Z1637,Z1637⟩,⟨(R u126 (R u112 Z2390 112) 126),Z6909,(R u126 (R u112 Z2390 112) 126),(R u126 (R u112 Z2390 112) 126)⟩,⟨Z3506,(R (R (R Z7761 u28 28) u104 104) u116 116),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3780,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z888 u26 26),(R Z4809 u76 76),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1844,Z5666,Z1844,Z1844⟩,⟨Z2676,Z7148,Z2676,Z2676⟩⟩,⟨⟨(R u7 Z309 7),(R Z4011 u76 76),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1103,Z4979,Z1103,Z1103⟩,⟨(R u121 Z2117 121),(R Z6721 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2941 57),Z7339,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u90 Z486 90),Z4235,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨Z1372,(R Z5133 u84 84),Z1372,Z1372⟩,⟨Z2251,(R Z6841 u28 28),Z2251,Z2251⟩,⟨Z3357,(R (R Z7592 u28 28) u104 104),Z3357,Z3357⟩⟩,⟨⟨Z680,Z4604,Z680,Z680⟩,⟨(R u65 Z1698 65),Z5305,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u112 Z2481 112),Z6946,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3545,(R (R Z7810 u104 104) u116 116),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3818,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z940,(R Z4847 u76 76),Z940,Z940⟩,⟨(R Z1919 u102 102),Z5703,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2757,(R Z7200 u116 116),Z2757,Z2757⟩⟩,⟨⟨(R u71 Z328 71),Z4055,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1135 7),Z5013,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2164,Z6745,Z2164,Z2164⟩,⟨(R u57 Z3022 57),(R Z7442 u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z538,Z4422,Z538,Z538⟩,⟨Z1427,(R Z5170 u84 84),Z1427,Z1427⟩,⟨Z2282,Z6866,Z2282,Z2282⟩,⟨Z3424,(R Z7628 u116 116),Z3424,Z3424⟩⟩,⟨⟨(R u7 Z719 7),Z4686,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1759 u102 102),Z5465,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u121 Z2541 121),Z6985,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3617⟩⟩,⟨⟨⟨Z180,Z3866,Z180,Z180⟩,⟨Z980,(R Z4890 u76 76),Z980,Z980⟩,⟨(R u38 Z1940 38),Z5790,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u126 (R u120 Z2800 120) 126),Z7244,(R u126 (R u120 Z2800 120) 126),(R u126 (R u120 Z2800 120) 126)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4130 u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1172 71),Z5045,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2198,Z6780,Z2198,Z2198⟩,⟨(R (R Z3093 u28 28) u64 64),(R (R Z7481 u104 104) u116 116),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R Z569 u28 28),Z4455,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R u63 Z1572 63),Z5238,(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨(R Z2342 u125 125),Z6890,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3452,Z7714,Z3452,Z3452⟩⟩,⟨⟨Z758,(R Z4743 u76 76),Z758,Z758⟩,⟨Z1796,Z5501,Z1796,Z1796⟩,⟨Z2605,(R Z7028 u104 104),Z2605,Z2605⟩,Z3679⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3696,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z780 u48 48),(R (R Z4751 u76 76) u84 84),(R Z780 u48 48),(R Z780 u48 48)⟩,⟨Z1808,Z5592,Z1808,Z1808⟩,⟨(R (R Z2612 u116 116) u122 122),Z7040,(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3876,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R Z992 u28 28),(R Z4904 u84 84),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u38 Z1950 38),Z5803,(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨(R u126 Z2816 126),(R Z7254 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4143 u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1193,(R Z5061 u84 84),Z1193,Z1193⟩,⟨Z2216,Z6789,Z2216,Z2216⟩,⟨(R (R (R Z3119 u116 116) u122 122) u128 128),Z7497,(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R (R Z3119 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R Z620 u29 29),Z4477,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1585,Z5245,Z1585,Z1585⟩,⟨Z2348,Z6895,Z2348,Z2348⟩,⟨Z3470,(R (R Z7739 u28 28) u116 116),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3738,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u1 Z827 1),(R Z4776 u76 76),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1828,Z5627,Z1828,Z1828⟩,⟨(R Z2660 u116 116),Z7104,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨Z287,(R (R Z3979 u76 76) u84 84),Z287,Z287⟩,⟨Z1077,Z4932,Z1077,Z1077⟩,⟨(R u71 Z2022 71),Z6041,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128),(R Z7283 u104 104),(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128),(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128)⟩⟩,⟨⟨Z451,Z4203,Z451,Z451⟩,⟨(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),(R Z5117 u84 84),(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122)⟩,⟨Z2236,Z6815,Z2236,Z2236⟩,⟨Z3321,(R (R Z7559 u104 104) u116 116),Z3321,Z3321⟩⟩,⟨⟨Z660,Z4571,Z660,Z660⟩,⟨(R (R Z1654 u94 94) u128 128),Z5280,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u63 Z2418 63),(R Z6915 u116 116),(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3517,(R Z7792 u116 116),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3787,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u90 Z908 90),(R Z4830 u76 76),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R (R Z1865 u104 104) u116 116),Z5675,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R Z2689 u56 56),(R Z7161 u116 116),(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4030 u76 76),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1114,Z4986,Z1114,Z1114⟩,⟨(R u121 Z2126 121),Z6727,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2955 121),Z7384,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z499,Z4318,Z499,Z499⟩,⟨Z1377,(R Z5151 u84 84),Z1377,Z1377⟩,⟨Z2262,(R (R Z6846 u28 28) u116 116),Z2262,Z2262⟩,⟨Z3382,(R Z7603 u116 116),Z3382,Z3382⟩⟩,⟨⟨Z693,Z4627,Z693,Z693⟩,⟨Z1712,Z5435,Z1712,Z1712⟩,⟨(R (R u112 Z2503 112) u128 128),Z6963,(R (R u112 Z2503 112) u128 128),(R (R u112 Z2503 112) u128 128)⟩,⟨Z3555,(R Z7823 u104 104),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3830,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z961,(R Z4864 u76 76),Z961,Z961⟩,⟨(R u38 Z1925 38),Z5759,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R Z2767 u125 125),(R Z7210 u104 104),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u71 Z333 71),Z4081,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1145 7),Z5021,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2175,(R Z6754 u28 28),Z2175,Z2175⟩,⟨(R u57 Z3034 57),(R Z7450 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z545,Z4434,Z545,Z545⟩,⟨(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),(R Z5188 u84 84),(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125)⟩,⟨Z2310,(R Z6874 u104 104),Z2310,Z2310⟩,⟨Z3433,(R (R Z7650 u28 28) u116 116),Z3433,Z3433⟩⟩,⟨⟨(R u71 Z733 71),Z4704,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1764 u102 102),Z5475,(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R u121 Z2550 121),(R (R Z6996 u28 28) u104 104),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3712,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u112 Z788 112),(R (R Z4758 u76 76) u84 84),(R u112 Z788 112),(R u112 Z788 112)⟩,⟨Z1816,Z5608,Z1816,Z1816⟩,⟨Z2623,(R Z7048 u104 104),Z2623,Z2623⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3880,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1044 u29 29),(R Z4912 u84 84),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u7 Z1986 7),Z5812,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u63 Z2840 63),(R Z7263 u116 116),(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4157 u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1206 u56 56),(R Z5068 u84 84),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2221,(R Z6796 u28 28),Z2221,Z2221⟩,⟨(R u62 Z3191 62),Z7508,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z629,Z4490,Z629,Z629⟩,⟨Z1606,Z5252,Z1606,Z1606⟩,⟨(R u62 (R u38 Z2365 38) 62),(R Z6899 u116 116),(R u62 (R u38 Z2365 38) 62),(R u62 (R u38 Z2365 38) 62)⟩,⟨Z3489,(R Z7744 u28 28),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3754,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z849 65),(R Z4782 u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1832,Z5639,Z1832,Z1832⟩,⟨(R Z2664 u116 116),(R Z7126 u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R Z297 u102 102),(R Z3990 u76 76),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1088,Z4954,Z1088,Z1088⟩,⟨Z2083,Z6713,Z2083,Z2083⟩,⟨(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128),(R Z7290 u116 116),(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128),(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128)⟩⟩,⟨⟨Z462,Z4214,Z462,Z462⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R Z5122 u84 84),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨Z2240,Z6822,Z2240,Z2240⟩,⟨Z3333,(R Z7578 u28 28),Z3333,Z3333⟩⟩,⟨⟨Z673,Z4582,Z673,Z673⟩,⟨Z1659,Z5287,Z1659,Z1659⟩,⟨(R u112 Z2429 112),Z6924,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3525,Z7799,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3800,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z917,(R Z4836 u76 76),Z917,Z917⟩,⟨(R (R Z1870 u104 104) u116 116),Z5683,(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R Z2740 u61 61),(R Z7170 u116 116),(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4035 u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1123 u94 94),Z4993,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2147,Z6735,Z2147,Z2147⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7412,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z514,Z4334,Z514,Z514⟩,⟨(R Z1388 u89 89),(R Z5157 u84 84),(R Z1388 u89 89),(R Z1388 u89 89)⟩,⟨Z2270,Z6857,Z2270,Z2270⟩,⟨Z3388,(R Z7610 u116 116),Z3388,Z3388⟩⟩,⟨⟨(R Z704 u94 94),Z4641,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u38 Z1729 38),Z5444,(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨Z2507,Z6968,Z2507,Z2507⟩,⟨Z3609,(R Z7830 u116 116),Z3609,Z3609⟩⟩⟩,⟨⟨⟨Z156,Z3858,Z156,Z156⟩,⟨(R Z968 u84 84),(R Z4871 u76 76),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u38 Z1930 38),Z5766,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨Z2772,Z7218,Z2772,Z2772⟩⟩,⟨⟨(R u7 Z337 7),Z4099,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1158 71),Z5027,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2185 u122 122),Z6760,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u121 Z3058 121),Z7462,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z551,Z4446,Z551,Z551⟩,⟨(R u62 Z1515 62),Z5214,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R Z2320 u61 61),(R Z6883 u116 116),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3441,(R Z7690 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4733 u76 76) u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1787,Z5482,Z1787,Z1787⟩,⟨Z2576,Z7010,Z2576,Z2576⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3718,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u112 Z800 112),(R (R Z4763 u76 76) u84 84),(R u112 Z800 112),(R u112 Z800 112)⟩,⟨Z1820,Z5613,Z1820,Z1820⟩,⟨Z2637,Z7069,Z2637,Z2637⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3884,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u93 Z1051 93),(R Z4917 u84 84),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u7 Z1993 7),Z5830,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u120 Z2854 120),Z7268,(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4167 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u120 Z1217 120),(R Z5090 u84 84),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2225,Z6805,Z2225,Z2225⟩,⟨(R u126 Z3207 126),(R Z7528 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u93 Z637 93),Z4498,(R u93 Z637 93),(R u93 Z637 93)⟩,⟨(R Z1630 u64 64),Z5268,(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R u126 Z2380 126),Z6904,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3501,(R Z7753 u28 28),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3775,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z864,(R Z4804 u76 76),Z864,Z864⟩,⟨Z1836,Z5648,Z1836,Z1836⟩,⟨Z2670,Z7145,Z2670,Z2670⟩⟩,⟨⟨(R u7 Z305 7),(R Z4002 u76 76),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1100,Z4960,Z1100,Z1100⟩,⟨(R u57 Z2095 57),Z6718,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2937 57),Z7329,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u90 Z476 90),Z4223,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R Z1363 u28 28),(R Z5129 u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2245,(R Z6837 u116 116),Z2245,Z2245⟩,⟨Z3352,(R Z7589 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z677,Z4599,Z677,Z677⟩,⟨(R u65 Z1692 65),Z5299,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2438,(R Z6936 u28 28),Z2438,Z2438⟩,⟨Z3531,(R Z7806 u116 116),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3806,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z930,(R Z4843 u76 76),Z930,Z930⟩,⟨Z1885,Z5696,Z1885,Z1885⟩,⟨(R Z2745 u61 61),Z7193,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4044 u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1128 u94 94),Z4998,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2160,Z6741,Z2160,Z2160⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7419,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z519,Z4356,Z519,Z519⟩,⟨(R Z1393 u89 89),(R Z5166 u84 84),(R Z1393 u89 89),(R Z1393 u89 89)⟩,⟨Z2276,Z6863,Z2276,Z2276⟩,⟨Z3415,Z7615,Z3415,Z3415⟩⟩,⟨⟨(R u7 Z713 7),Z4675,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1752,Z5450,Z1752,Z1752⟩,⟨(R u57 Z2521 57),Z6976,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3614,(R (R Z7844 u104 104) u116 116),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z163,Z3862,Z163,Z163⟩,⟨Z974,(R Z4879 u76 76),Z974,Z974⟩,⟨(R u38 Z1936 38),Z5779,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u62 (R u38 Z2789 38) 62),(R Z7225 u116 116),(R u62 (R u38 Z2789 38) 62),(R u62 (R u38 Z2789 38) 62)⟩⟩,⟨⟨(R u7 Z341 7),Z4114,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1167 71),Z5034,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2189,Z6772,Z2189,Z2189⟩,⟨Z3071,(R Z7472 u116 116),Z3071,Z3071⟩⟩,⟨⟨Z559,Z4451,Z559,Z559⟩,⟨Z1558,Z5220,Z1558,Z1558⟩,⟨Z2332,Z6887,Z2332,Z2332⟩,⟨Z3447,Z7705,Z3447,Z3447⟩⟩,⟨⟨(R u71 Z749 71),(R Z4739 u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1791,Z5495,Z1791,Z1791⟩,⟨Z2585,(R Z7022 u104 104),Z2585,Z2585⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3732,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u1 Z814 1),(R Z4771 u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1824,Z5620,Z1824,Z1824⟩,⟨Z2656,Z7096,Z2656,Z2656⟩⟩,⟨⟨(R u38 Z267 38),(R Z3903 u84 84),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R u93 Z1060 93),Z4927,(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u71 Z2016 71),Z5858,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2863,(R Z7276 u116 116),Z2863,Z2863⟩⟩,⟨⟨(R u65 Z431 65),(R Z4175 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u120 Z1228 120),(R Z5097 u84 84),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2232,Z6811,Z2232,Z2232⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7541 u104 104),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z652,Z4559,Z652,Z652⟩,⟨Z1638,Z5273,Z1638,Z1638⟩,⟨(R u126 Z2393 126),Z6910,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3508,(R (R Z7764 u28 28) u116 116),Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3782,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u90 Z895 90),(R Z4811 u76 76),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1846,Z5667,Z1846,Z1846⟩,⟨Z2680,(R Z7153 u104 104),Z2680,Z2680⟩⟩,⟨⟨(R u7 Z310 7),(R Z4014 u76 76),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1105,Z4981,Z1105,Z1105⟩,⟨(R u121 Z2119 121),Z6723,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2945 57),(R Z7356 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z488 u76 76),Z4240,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1373,(R Z5134 u84 84),Z1373,Z1373⟩,⟨Z2252,(R Z6842 u28 28),Z2252,Z2252⟩,⟨Z3359,(R Z7593 u28 28),Z3359,Z3359⟩⟩,⟨⟨Z683,Z4607,Z683,Z683⟩,⟨(R u65 Z1700 65),Z5308,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u112 Z2484 112),Z6951,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3546,(R Z7813 u116 116),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3821,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z941,(R Z4859 u76 76),Z941,Z941⟩,⟨(R Z1920 u102 102),Z5753,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2758,Z7202,Z2758,Z2758⟩⟩,⟨⟨(R u71 Z329 71),Z4063,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1137 7),Z5015,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2166,(R Z6746 u116 116),Z2166,Z2166⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7444 u28 28),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R Z540 u76 76),Z4423,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u90 Z1433 90),(R Z5178 u84 84),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u112 Z2285 112),(R Z6867 u116 116),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3425,(R Z7630 u116 116),Z3425,Z3425⟩⟩,⟨⟨(R u7 Z720 7),Z4687,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1760 u102 102),Z5467,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u121 Z2542 121),Z6986,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3618⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3868,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z982,(R Z4892 u76 76),Z982,Z982⟩,⟨(R u38 Z1942 38),Z5791,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u126 Z2803 126),(R Z7248 u28 28),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4131 u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1174 71),Z5047,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2207,Z6782,Z2207,Z2207⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7484 u116 116),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R Z570 u28 28),Z4462,(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R Z1574 u29 29),Z5239,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R Z2344 u125 125),(R Z6891 u28 28),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3454,(R Z7728 u116 116),Z3454,Z3454⟩⟩,⟨⟨Z759,(R Z4745 u76 76),Z759,Z759⟩,⟨Z1797,Z5504,Z1797,Z1797⟩,⟨(R (R Z2607 u116 116) u122 122),(R (R Z7029 u104 104) u116 116),(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,Z3689⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p45723 ok45723)
