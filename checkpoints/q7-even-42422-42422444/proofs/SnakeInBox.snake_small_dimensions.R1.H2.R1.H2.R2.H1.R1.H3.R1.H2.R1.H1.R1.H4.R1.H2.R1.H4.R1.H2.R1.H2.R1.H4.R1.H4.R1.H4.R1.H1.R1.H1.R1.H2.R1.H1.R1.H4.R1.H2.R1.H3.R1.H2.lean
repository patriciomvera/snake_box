import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1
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
private def s24392 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 900819990092513334) (lf 90117) (lf 90117)) (node (lf 88859811120685952352403462) (lf 7822320301741961707564) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 132506252353743) (lf 828744803935240200) (lf 132506252353743) (lf 132506252353743)) (lf 811091)) (node (node (lf 1400971) (lf 1035945571099918422) (lf 1400971) (lf 1400971)) (node (lf 132504104607919) (lf 8486484158687564480566) (lf 132504104607919) (lf 132504104607919)) (node (lf 2040009) (lf 7674737329858134196246) (lf 2040009) (lf 2040009)) (lf 3162383)) (node (node (lf 10537312403) (lf 1008892084881031196) (lf 10537312403) (lf 10537312403)) (node (lf 141300197744825) (lf 8855401035659521736776) (lf 141300197744825) (lf 141300197744825)) (lf 17248821409) (lf 3490133)) (node (node (lf 990879889489084556) (lf 136352864600136) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 44535120453641) (lf 8855473099850629562452) (lf 44535120453641) (lf 44535120453641)) (lf 131407411765419) (lf 123154362793995))) (node (node (node (lf 1335431) (lf 1008911876090232843) (lf 1335431) (lf 1335431)) (node (lf 8633859947400709554314) (lf 8265096202707324796972) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14698586323) (lf 8781397851398063046664) (lf 14698586323) (lf 14698586323)) (lf 974935)) (node (node (lf 1302673) (lf 1053965467167572064) (lf 1302673) (lf 1302673)) (node (lf 1499191) (lf 8412616123096857378880) (lf 1499191) (lf 1499191)) (node (lf 1810525) (lf 7305766425083811184672) (lf 1810525) (lf 1810525)) (lf 3162395)) (node (node (lf 10256632915856606773254) (lf 9150593952646429409308) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 15235326147) (lf 8855491107652069310536) (lf 15235326147) (lf 15235326147)) (lf 1876069) (lf 3375461)) (node (node (lf 10671579287) (lf 131955623329876) (lf 10671579287) (lf 10671579287)) (node (lf 99740291233317385788735498) (lf 8855491115348650704982) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 7315693613) (lf 1080949679992307723))) (node (node (node (lf 9463472261) (lf 1117002667811340360) (lf 9463472261) (lf 9463472261)) (node (lf 1062946280693907620) (lf 8634085127377715462188) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 990909030104334484) (lf 8191237149027105013768) (lf 990909030104334484) (lf 990909030104334484)) (lf 761917)) (node (node (lf 3288473613) (lf 119857237147676) (lf 3288473613) (lf 3288473613)) (node (lf 12953526455) (lf 9150548936441364922432) (lf 12953526455) (lf 12953526455)) (node (lf 14832803997) (lf 7674737340853250474026) (lf 14832803997) (lf 14832803997)) (lf 3244331)) (node (node (lf 1515669) (lf 128654404042796) (lf 1515669) (lf 1515669)) (node (lf 125908377215173) (lf 1080983764853276748) (lf 125908377215173) (lf 125908377215173)) (lf 131407143297191) (lf 3285391)) (node (node (lf 123705863954589) (lf 126458870415456) (lf 123705863954589) (lf 123705863954589)) (node (lf 1695823) (lf 9150612004428334268512) (lf 1695823) (lf 1695823)) (lf 132507192090855) (lf 14362402902))) (node (node (node (lf 1237127) (lf 136348502523980) (lf 1237127) (lf 1237127)) (node (lf 11879702695) (lf 8412616117599299239990) (lf 11879702695) (lf 11879702695)) (node (lf 16711868629) (lf 909828289194442764) (lf 16711868629) (lf 16711868629)) (lf 17248821441)) (node (node (lf 14027071633) (lf 8855256896282189807644) (lf 14027071633) (lf 14027071633)) (node (lf 12953575607) (lf 954873077803089992) (lf 12953575607) (lf 12953575607)) (node (lf 1008928926440472734) (lf 999910180299456586) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3162439)) (node (node (lf 8043492070650799079562) (lf 117660629778496) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 127007083520195) (lf 8412679184486756958292) (lf 127007083520195) (lf 127007083520195)) (lf 8121000009) (lf 3219847)) (node (node (lf 15235113123) (lf 8043600165833586163756) (lf 15235113123) (lf 15235113123)) (node (lf 16040714443) (lf 792710508083281932) (lf 16040714443) (lf 16040714443)) (lf 132507192107217) (lf 16644137080)))) (node (node (node (node (lf 155659) (lf 981884783385329718) (lf 155659) (lf 155659)) (node (lf 1035923583015338118) (lf 8633977040986658373676) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1080987069898670280) (lf 7305604282303086018568) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 2023635)) (node (node (lf 80999653353768227677749252) (lf 1008926169741606923) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 132504104607889) (lf 8412724203990356328502) (lf 132504104607889) (lf 132504104607889)) (node (lf 12765570287955625000986) (lf 7674737332057157451802) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3293455)) (node (node (lf 117108525670547) (lf 1116978477548535836) (lf 117108525670547) (lf 117108525670547)) (node (lf 141300197695665) (lf 8634058121173113978952) (lf 141300197695665) (lf 141300197695665)) (lf 7181475939) (lf 3359067)) (node (node (lf 2214846491) (lf 15033172044) (lf 2214846491) (lf 2214846491)) (node (lf 4899512329) (lf 8412697199984778100822) (lf 4899512329) (lf 4899512329)) (lf 1071986469458493610) (lf 819740897712504843))) (node (node (node (lf 1597579) (lf 1080969471201902603) (lf 1597579) (lf 1597579)) (node (lf 24741897609229) (lf 8855392013067104190508) (lf 24741897609229) (lf 24741897609229)) (node (lf 14430134467) (lf 7305703361494888349704) (lf 14430134467) (lf 14430134467)) (lf 16712130791)) (node (node (lf 1433739) (lf 1117015861950873696) (lf 1433739) (lf 1433739)) (node (lf 135802505339063) (lf 1008911876090331200) (lf 135802505339063) (lf 135802505339063)) (node (lf 6241869853) (lf 7305676356389798494246) (lf 6241869853) (lf 6241869853)) (lf 3391773)) (node (node (lf 12282159251) (lf 9150638988642703196188) (lf 12282159251) (lf 12282159251)) (node (lf 14161633475) (lf 981901273039798348) (lf 14161633475) (lf 14161633475)) (lf 129757741858980) (lf 3506533)) (node (node (lf 14966841503) (lf 125358687682646) (lf 14966841503) (lf 14966841503)) (node (lf 981897982089117834) (lf 8486511200076538052698) (lf 981897982089117834) (lf 981897982089117834)) (lf 15906726061) (lf 11543863340))) (node (node (node (lf 10000375941) (lf 117653516156939) (lf 10000375941) (lf 10000375941)) (node (lf 1433647) (lf 8855464070661142249516) (lf 1433647) (lf 1433647)) (node (lf 12618104422856248672278) (lf 8191246156226359771144) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 1941725)) (node (node (lf 5435957257) (lf 128653330300956) (lf 5435957257) (lf 5435957257)) (node (lf 2039993) (lf 8634058116775067467840) (lf 2039993) (lf 2039993)) (node (lf 6510338139) (lf 7674737344151785357360) (lf 6510338139) (lf 6510338139)) (lf 3457325)) (node (node (lf 1269787) (lf 12214435894) (lf 1269787) (lf 1269787)) (node (lf 1026937276696404162) (lf 1053965465221333068) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 1071983720075411622) (lf 3457393)) (node (node (lf 106113677893777) (lf 126459138850916) (lf 106113677893777) (lf 106113677893777)) (node (lf 5302214727) (lf 9150639026026098540640) (lf 5302214727) (lf 5302214727)) (lf 132507192058031) (lf 15033171979))) (node (node (node (lf 9740205138888510980100) (lf 1008922873824018516) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12819226795) (lf 1080963973643862070) (lf 12819226795) (lf 12819226795)) (node (lf 1843415) (lf 828750302298767380) (lf 1843415) (lf 1843415)) (lf 3285391)) (node (node (lf 1812111379) (lf 7896071240443822080028) (lf 1812111379) (lf 1812111379)) (node (lf 106115691372703) (lf 1035937872303718472) (lf 106115691372703) (lf 106115691372703)) (node (lf 53332689952801) (lf 7674755366246876266558) (lf 53332689952801) (lf 53332689952801)) (lf 3342663)) (node (node (lf 18143888187405) (lf 126456722931776) (lf 18143888187405) (lf 18143888187405)) (node (lf 127008023044291) (lf 8265123246295321624660) (lf 127008023044291) (lf 127008023044291)) (lf 1621361843396968520) (lf 3441021)) (node (node (lf 55528357404677) (lf 8855256905078282829868) (lf 55528357404677) (lf 55528357404677)) (node (lf 1712209) (lf 122058139672670) (lf 1712209) (lf 1712209)) (lf 132507057660081) (lf 954857684640038923)))) (node (node (node (node (lf 548899) (lf 1116992772206690358) (lf 548899) (lf 548899)) (node (lf 10994466657705893576714) (lf 981879282807177260) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 8855446076609906933904) (lf 7305631303900850290696) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 958565)) (node (node (lf 6346382602072256233604) (lf 1053962166686400523) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1080969475564880016) (lf 8486529194683838267446) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 121510733373595) (lf 828759099197227040) (lf 121510733373595) (lf 121510733373595)) (lf 3227925)) (node (node (lf 1220741) (lf 9150539909450900865052) (lf 1220741) (lf 1220741)) (node (lf 1153027620231053472) (lf 8634085142770878251080) (lf 1153027620231053472) (lf 1153027620231053472)) (lf 15772459235) (lf 3490139)) (node (node (lf 2080595991) (lf 16107044940) (lf 2080595991) (lf 2080595991)) (node (lf 14027399367) (lf 9150566962934502342742) (lf 14027399367) (lf 14027399367)) (lf 7584194667) (lf 954848891969896476))) (node (node (node (lf 7158066364012550996100) (lf 954873077803057163) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 90673421238059478307602444) (lf 9150548925446248644652) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1744981) (lf 936849886690279432) (lf 1744981) (lf 1744981)) (lf 16577781943)) (node (node (lf 1695879) (lf 1117024658312331376) (lf 1695879) (lf 1695879)) (node (lf 855785096552431766) (lf 8043735284817523802176) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 6241820749) (lf 1071957877524906022) (lf 6241820749) (lf 6241820749)) (lf 3178785)) (node (node (lf 118209782145171) (lf 109962706092076) (lf 118209782145171) (lf 118209782145171)) (node (lf 46734412161093) (lf 1053958868151468108) (lf 46734412161093) (lf 46734412161093)) (lf 1892455) (lf 3342697)) (node (node (lf 35736342732817) (lf 136353804124246) (lf 35736342732817) (lf 35736342732817)) (node (lf 44535388921925) (lf 8855464095949909688410) (lf 44535388921925) (lf 44535388921925)) (lf 1080994218402152620) (lf 12885426187))) (node (node (node (lf 13221666949) (lf 123151745384459) (lf 13221666949) (lf 13221666949)) (node (lf 7449485359) (lf 9150638997438796218412) (lf 7449485359) (lf 7449485359)) (node (lf 16577650887) (lf 828744804203675660) (lf 16577650887) (lf 16577650887)) (lf 210014640521278)) (node (node (lf 9731940489) (lf 7379472334386467536924) (lf 9731940489) (lf 9731940489)) (node (lf 12752076954) (lf 8634085138372831739968) (lf 12752076954) (lf 12752076954)) (node (lf 6376087639) (lf 999903583229689918) (lf 6376087639) (lf 6376087639)) (lf 3350935)) (node (node (lf 10671595675) (lf 123157516910646) (lf 10671595675) (lf 10671595675)) (node (lf 1026937276495052932) (lf 1080989262411497548) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 7584145509) (lf 3252619)) (node (node (lf 15101075617) (lf 128658296356966) (lf 15101075617) (lf 15101075617)) (node (lf 7449731143) (lf 8855491123045232099428) (lf 7449731143) (lf 7449731143)) (lf 1080995317913796782) (lf 15301959780))) (node (node (node (lf 900799099506311300) (lf 1053958868151468043) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 16040583343) (lf 8486457137089800208438) (lf 16040583343) (lf 16040583343)) (node (lf 15101239497) (lf 8191246162823429537812) (lf 15101239497) (lf 15101239497)) (lf 3178761)) (node (node (lf 14161191059) (lf 8855301932278463594524) (lf 14161191059) (lf 14161191059)) (node (lf 1581121) (lf 8412670170690432434248) (lf 1581121) (lf 1581121)) (node (lf 1585320401323032608) (lf 7674755370644922777670) (lf 1585320401323032608) (lf 1585320401323032608)) (lf 3391821)) (node (node (lf 85837127663781805736230924) (lf 116561655005256) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 8486466154191170060422) (lf 9150566961834990714964) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 13355938164705535475786) (lf 3359103)) (node (node (lf 11611185285) (lf 7822284272944942678060) (lf 11611185285) (lf 11611185285)) (node (lf 53331750395977) (lf 5534689829625983565832) (lf 53331750395977) (lf 53331750395977)) (lf 1085498367919390896) (lf 1008900880973791243)))) (node (node (node (node (lf 1204357) (lf 954868679756480523) (lf 1204357) (lf 1204357)) (node (lf 129204227498147) (lf 1080958476085723180) (lf 129204227498147) (lf 129204227498147)) (node (lf 6107603027) (lf 7305658325498614562824) (lf 6107603027) (lf 6107603027)) (lf 8121147495)) (node (node (lf 774704907278172292) (lf 1117012563415990362) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1507476) (lf 900825483691229248) (lf 1507476) (lf 1507476)) (node (lf 999920078253867162) (lf 909828290536620064) (lf 999920078253867162) (lf 999920078253867162)) (lf 3227927)) (node (node (lf 117108525670533) (lf 8634058096983858167836) (lf 117108525670533) (lf 117108525670533)) (node (lf 5033746499) (lf 9150611991234194735176) (lf 5033746499) (lf 5033746499)) (lf 15504007363) (lf 3408225)) (node (node (lf 6375858207) (lf 123159530176596) (lf 6375858207) (lf 6375858207)) (node (lf 14027399305) (lf 8855464093750886432854) (lf 14027399305) (lf 14027399305)) (lf 7584194661) (lf 981870486713761803))) (node (node (node (lf 4630585349) (lf 1026930672914726923) (lf 4630585349) (lf 4630585349)) (node (lf 130303739125925) (lf 8634058105779951190060) (lf 130303739125925) (lf 130303739125925)) (node (lf 102762974726246480931749908) (lf 8191210127429340741640) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 206716307161204)) (node (node (lf 7600842271574581133446) (lf 109961632350236) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1107989974220062870) (lf 8855392024062220468288) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 14832853205) (lf 8781559997477323096102) (lf 14832853205) (lf 14832853205)) (lf 3309863)) (node (node (lf 1237129) (lf 119858310889516) (lf 1237129) (lf 1237129)) (node (lf 97926681115941660810297348) (lf 1117010363385823308) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 61029808136231) (lf 3457387)) (node (node (lf 10625756950164884652048) (lf 128657491050586) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 100344827939109294114947140) (lf 8855491117547673960538) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 7449960551) (lf 622603))) (node (node (node (lf 188423) (lf 125353654517836) (lf 188423) (lf 188423)) (node (lf 4228243495) (lf 9150449851752004452406) (lf 4228243495) (lf 4228243495)) (node (lf 135804116066455) (lf 7305631306099873546252) (lf 135804116066455) (lf 135804116066455)) (lf 17249018081)) (node (node (lf 10805715081) (lf 8633850931400998748188) (lf 10805715081) (lf 10805715081)) (node (lf 4094009373) (lf 9150611986836148224064) (lf 4094009373) (lf 4094009373)) (node (lf 123710025195727) (lf 1071964475802632260) (lf 123710025195727) (lf 123710025195727)) (lf 3506497)) (node (node (lf 10671579283) (lf 136351656640566) (lf 10671579283) (lf 10671579283)) (node (lf 98530627489893313900199942) (lf 1080992560946430028) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 7584145481) (lf 3449251)) (node (node (lf 11208532131) (lf 136355146301546) (lf 11208532131) (lf 11208532131)) (node (lf 14966989007) (lf 9150639029324633423974) (lf 14966989007) (lf 14966989007)) (lf 1974385) (lf 16107233392))) (node (node (node (lf 352267) (lf 981902375571374166) (lf 352267) (lf 352267)) (node (lf 62126769446929) (lf 8412679167994082541622) (lf 62126769446929) (lf 62126769446929)) (node (lf 2040021) (lf 7305658333195195957270) (lf 2040021) (lf 2040021)) (lf 3326217)) (node (node (lf 1220629) (lf 8265042150715703230492) (lf 1220629) (lf 1220629)) (node (lf 11806208975238779502624) (lf 8043744296414825070664) (lf 11806208975238779502624) (lf 11806208975238779502624)) (lf 15101305041) (lf 3375445)) (node (node (lf 86322065875085) (lf 125357748158536) (lf 86322065875085) (lf 86322065875085)) (node (lf 44535120453701) (lf 9150593983432754987092) (lf 44535120453701) (lf 44535120453701)) (lf 13355938164155175485482) (lf 3473791)) (node (node (lf 1026915284114751620) (lf 8633941012189639344172) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 62128917192777) (lf 7305577260705321746440) (lf 62128917192777) (lf 62128917192777)) (lf 958563) (lf 1053936880133685292))))) (node (node (node (node (node (lf 155653) (lf 954863185621057590) (lf 155653) (lf 155653)) (node (lf 127005875298467) (lf 8043681230626878980140) (lf 127005875298467) (lf 127005875298467)) (node (lf 132506252353737) (lf 7231799291609604079624) (lf 132506252353737) (lf 132506252353737)) (lf 679987)) (node (node (lf 1663115) (lf 1053959967663112203) (lf 1663115) (lf 1663115)) (node (lf 106114751766673) (lf 8634058111277509328950) (lf 106114751766673) (lf 106114751766673)) (node (lf 1117015867253227720) (lf 8191246163922941165590) (lf 1117015867253227720) (lf 1117015867253227720)) (lf 3211535)) (node (node (lf 1220755) (lf 1026906483658948636) (lf 1220755) (lf 1220755)) (node (lf 106115691323553) (lf 9150548940839411433544) (lf 106115691323553) (lf 106115691323553)) (lf 9445746397716005126304) (lf 3359063)) (node (node (lf 990878240020267148) (lf 14227767372) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4899528713) (lf 8855491114249139077204) (lf 4899528713) (lf 4899528713)) (lf 129207851638955) (lf 10470088732))) (node (node (node (lf 1597575) (lf 1026926274868150283) (lf 1597575) (lf 1597575)) (node (lf 1417261) (lf 8412670155297269645356) (lf 1417261) (lf 1417261)) (node (lf 14295916739) (lf 7231889363602151653384) (lf 14295916739) (lf 14295916739)) (lf 974903)) (node (node (lf 1433745) (lf 1053965465221333003) (lf 1433745) (lf 1433745)) (node (lf 34638307680279) (lf 9150485886046581620800) (lf 34638307680279) (lf 34638307680279)) (node (lf 6510321755) (lf 7453340377673756033056) (lf 6510321755) (lf 6510321755)) (lf 3244315)) (node (node (lf 10256777031044682629126) (lf 8634103132980131954716) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 13624729795) (lf 9150639012831959007304) (lf 13624729795) (lf 13624729795)) (lf 107598678076771388835266596) (lf 3391845)) (node (node (lf 12819095707) (lf 136353669906516) (lf 12819095707) (lf 12819095707)) (node (lf 120410416439491) (lf 9150639020528540401750) (lf 120410416439491) (lf 120410416439491)) (lf 7315497005) (lf 1116978478555529244))) (node (node (node (lf 10000343173) (lf 116557292929100) (lf 10000343173) (lf 10000343173)) (node (lf 1062946280693907596) (lf 8855446056262632734764) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1761367) (lf 8781532959386884407304) (lf 1761367) (lf 1761367)) (lf 1711431637323710524)) (node (node (lf 5435957261) (lf 123155772080156) (lf 5435957261) (lf 5435957261)) (node (lf 16711622839) (lf 8265123235300205346880) (lf 16711622839) (lf 16711622839)) (node (lf 1008927827197329564) (lf 8781541985277836836906) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 3309867)) (node (node (lf 1515681) (lf 131952938975276) (lf 1515681) (lf 1515681)) (node (lf 117111478853765) (lf 1117012562409111628) (lf 117111478853765) (lf 117111478853765)) (lf 135805189808295) (lf 3309935)) (node (node (lf 12953329823) (lf 128657893703776) (lf 12953329823) (lf 12953329823)) (node (lf 5436465223) (lf 8855473106447699329120) (lf 5436465223) (lf 5436465223)) (lf 132507192090831) (lf 14630838362))) (node (node (node (lf 1368199) (lf 963886877550231636) (lf 1368199) (lf 1368199)) (node (lf 12819243183) (lf 9150485880549023481910) (lf 12819243183) (lf 12819243183)) (node (lf 1761493) (lf 1071957875780075532) (lf 1761493) (lf 1761493)) (lf 1157561459784024256)) (node (node (lf 14027202705) (lf 9150404801462079504412) (lf 14027202705) (lf 14027202705)) (node (lf 12953575599) (lf 981894675969966152) (lf 12953575599) (lf 12953575599)) (node (lf 1004422578034032798) (lf 1071978769453793374) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3227975)) (node (node (lf 1286173) (lf 119859653066816) (lf 1286173) (lf 1286173)) (node (lf 127007486189767) (lf 8486466160781729382484) (lf 127007486189767) (lf 127007486189767)) (lf 8121098313) (lf 3375485)) (node (node (lf 1017906985415508131) (lf 8264961094718503436332) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 14966972615) (lf 855780694075883568) (lf 14966972615) (lf 14966972615)) (lf 132507192107185) (lf 900814492534374444)))) (node (node (node (node (lf 286731) (lf 981884780365135883) (lf 286731) (lf 286731)) (node (lf 1035927981061849222) (lf 8855337969871575646252) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1008921229322158224) (lf 7674539163777948139528) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 1859795)) (node (node (lf 81000833945388945089052676) (lf 1008926172627337306) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 864788446912544912) (lf 8486511180285328752694) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 12765570287955624935450) (lf 828753601639006240) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 3326223)) (node (node (lf 14295408787) (lf 8265096193911231774748) (lf 14295408787) (lf 14295408787)) (node (lf 869299194036617376) (lf 8855419050058031251528) (lf 869299194036617376) (lf 869299194036617376)) (lf 6778806307) (lf 3391835)) (node (node (lf 2214846487) (lf 15301640268) (lf 2214846487) (lf 2214846487)) (node (lf 5436416009) (lf 8486484176279750525014) (lf 5436416009) (lf 5436416009)) (lf 1062978719843958954) (lf 864776894657298443))) (node (node (node (lf 1335443) (lf 1116998269764829248) (lf 1335443) (lf 1335443)) (node (lf 90673421238059478307651620) (lf 9150539918246993887276) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14430134419) (lf 7674638242969750470664) (lf 14430134419) (lf 14430134419)) (lf 16712130775)) (node (node (lf 1695883) (lf 1053967664244621323) (lf 1695883) (lf 1695883)) (node (lf 135802102669479) (lf 1053947873035124800) (lf 135802102669479) (lf 135802102669479)) (node (lf 6510321749) (lf 855785095410728998) (lf 6510321749) (lf 6510321749)) (lf 3473693)) (node (node (lf 14429642899) (lf 9150666010240467468316) (lf 14429642899) (lf 14429642899)) (node (lf 15235375299) (lf 1008922871206674508) (lf 15235375299) (lf 15235375299)) (lf 125909249589412) (lf 3178857)) (node (node (lf 1318945) (lf 126458199326806) (lf 1318945) (lf 1318945)) (node (lf 1053955576127045770) (lf 9150593986731289870426) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 16175177957) (lf 12214919222))) (node (node (node (lf 11074117765) (lf 119852807847947) (lf 11074117765) (lf 11074117765)) (node (lf 3288719403) (lf 9150611975841031946284) (lf 3288719403) (lf 3288719403)) (node (lf 12618104419007622332438) (lf 8781541966586139164680) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 17181802716)) (node (node (lf 3288604689) (lf 131951865233436) (lf 3288604689) (lf 3288604689)) (node (lf 12819194011) (lf 8855419045659984740416) (lf 12819194011) (lf 12819194011)) (node (lf 6510338135) (lf 8781560002974881234992) (lf 6510338135) (lf 6510338135)) (lf 3522861)) (node (node (lf 10404098780955983101962) (lf 116560447045686) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 954873085387358340) (lf 1080987063388209228) (lf 954873085387358340) (lf 954873085387358340)) (lf 1108012517094375590) (lf 3482023)) (node (node (lf 123705863938193) (lf 128658162139236) (lf 123705863938193) (lf 123705863938193)) (node (lf 6375989323) (lf 9150666047623862812768) (lf 6375989323) (lf 6375989323)) (lf 131407411994831) (lf 15301640199))) (node (node (node (lf 9740205138888510980100) (lf 1026937272333533268) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 16040452267) (lf 1116992771199696950) (lf 16040452267) (lf 16040452267)) (node (lf 16711868617) (lf 891813891221798932) (lf 16711868617) (lf 16711868617)) (lf 3318163)) (node (node (lf 1812127763) (lf 8043645193033766928412) (lf 1812127763) (lf 1812127763)) (node (lf 12819292335) (lf 1053952271081635912) (lf 12819292335) (lf 12819292335)) (node (lf 1585320401457348688) (lf 8191264200311683235902) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3195211)) (node (node (lf 85837127663781805736280084) (lf 131954281152576) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 127008023109831) (lf 8412697198885266473044) (lf 127008023109831) (lf 127008023109831)) (lf 1621361844068073544) (lf 3473789)) (node (node (lf 11611185315) (lf 9150404810258172526636) (lf 11611185315) (lf 11611185315)) (node (lf 53331750412365) (lf 7231754255613330292744) (lf 53331750412365) (lf 53331750412365)) (lf 141303419117745) (lf 963864887317676076)))) (node (node (node (node (lf 77978150488493595035746308) (lf 900825487650652224) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10994736874783047434250) (lf 1008900880974053420) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1080987069898621072) (lf 7674566185375712411656) (lf 1080987069898621072) (lf 1080987069898621072)) (lf 958549)) (node (node (lf 702640716170477700) (lf 1080983766396960858) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1080969475564863632) (lf 9150611981338590085174) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 122610245001371) (lf 7305703374689027883040) (lf 122610245001371) (lf 122610245001371)) (lf 3277077)) (node (node (lf 14295408773) (lf 8043744272225569259548) (lf 14295408773) (lf 14295408773)) (node (lf 1153027619828400288) (lf 8855446071655795523656) (lf 1153027619828400288) (lf 1153027619828400288)) (lf 15369789635) (lf 3539291)) (node (node (lf 4228112411) (lf 16643981388) (lf 4228112411) (lf 4228112411)) (node (lf 14027399365) (lf 8486511197877514797142) (lf 14027399365) (lf 14027399365)) (lf 7315742821) (lf 954848888546885643))) (node (node (node (lf 872488965) (lf 963880280480464968) (lf 872488965) (lf 872488965)) (node (lf 97318390292645) (lf 8265123224305089069100) (lf 97318390292645) (lf 97318390292645)) (node (lf 46734814781461) (lf 999900281473581064) (lf 46734814781461) (lf 46734814781461)) (lf 16577650871)) (node (node (lf 1433759) (lf 94568469331996) (lf 1433759) (lf 1433759)) (node (lf 1107989974287311014) (lf 8265096213702441074752) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 6241820701) (lf 7453376409769309945894) (lf 6241820701) (lf 6241820701)) (lf 3211553)) (node (node (lf 10805764245) (lf 11543347244) (lf 10805764245) (lf 10805764245)) (node (lf 55530505183301) (lf 1080980466318344268) (lf 55530505183301) (lf 55530505183301)) (lf 7449927751) (lf 3359083)) (node (node (lf 53328528777233) (lf 123159932829786) (lf 53328528777233) (lf 53328528777233)) (node (lf 44535388921869) (lf 9150612001129799385178) (lf 44535388921869) (lf 44535388921869)) (lf 1957999) (lf 13422878792))) (node (node (node (lf 13221798021) (lf 123154631229516) (lf 13221798021) (lf 13221798021)) (node (lf 3154468903) (lf 9150666019036560490540) (lf 3154468903) (lf 3154468903)) (node (lf 118211661586583) (lf 7305604284502109274124) (lf 118211661586583) (lf 118211661586583)) (lf 210014103650366)) (node (node (lf 10805715085) (lf 7895981168451274506268) (lf 10805715085) (lf 10805715085)) (node (lf 1392794) (lf 8855446067257749012544) (lf 1392794) (lf 1392794)) (node (lf 6376087631) (lf 891820490707484740) (lf 6376087631) (lf 6376087631)) (lf 3408193)) (node (node (lf 10537361555) (lf 125356540198966) (lf 10537361555) (lf 10537361555)) (node (lf 1026937276696404100) (lf 1117018059967332428) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 8121016421) (lf 3375481)) (node (node (lf 8265006124671624773776) (lf 131956831289446) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 7449862223) (lf 9150639028225121796196) (lf 7449862223) (lf 7449862223)) (lf 1080995317913600174) (lf 15436144742))) (node (node (node (lf 1138699) (lf 1080980466318344203) (lf 1138699) (lf 1138699)) (node (lf 1450033) (lf 8634031089679745056822) (lf 1450033) (lf 1450033)) (node (lf 16711950549) (lf 828747003898052630) (lf 16711950549) (lf 16711950549)) (lf 3211529)) (node (node (lf 10403111059) (lf 9150449837458353291292) (lf 10403111059) (lf 10403111059)) (node (lf 35738356162593) (lf 8634031099575349706824) (lf 35738356162593) (lf 35738356162593)) (node (lf 15101321425) (lf 8191264204709729747014) (lf 15101321425) (lf 15101321425)) (lf 3457357)) (node (node (lf 88521223397525) (lf 117661166649416) (lf 88521223397525) (lf 88521223397525)) (node (lf 8486466157489772093574) (lf 8486511196778003169364) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 13355938164705535475754) (lf 3383707)) (node (node (lf 15369347237) (lf 8043645201829859950636) (lf 15369347237) (lf 15369347237)) (node (lf 62127843418185) (lf 6124985639985762959368) (lf 62127843418185) (lf 62127843418185)) (lf 1153054011731607728) (lf 1026915279751708683)))) (node (node (node (node (lf 1335429) (lf 963875879145439243) (lf 1335429) (lf 1335429)) (node (lf 15772000427) (lf 1116987273641558060) (lf 15772000427) (lf 15772000427)) (node (lf 6107619411) (lf 7453232278088559411208) (lf 6107619411) (lf 6107619411)) (lf 8121147479)) (node (node (lf 81605370723245044590002182) (lf 1026943869403299936) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12349374612) (lf 7822320312737077985344) (lf 12349374612) (lf 12349374612)) (node (lf 999920078253801626) (lf 936849888300892192) (lf 999920078253801626) (lf 999920078253801626)) (lf 3277079)) (node (node (lf 14295474325) (lf 9150566931048665137180) (lf 14295474325) (lf 14295474325)) (node (lf 13356277955) (lf 8634112164368642523208) (lf 13356277955) (lf 13356277955)) (lf 15504007331) (lf 3440993)) (node (node (lf 10805829787) (lf 125358553464916) (lf 10805829787) (lf 10805829787)) (node (lf 936859236700815496) (lf 9150611998930776129622) (lf 936859236700815496) (lf 936859236700815496)) (lf 7584194637) (lf 1008892084880637963))) (node (node (node (lf 1409392645) (lf 1035937874518523976) (lf 1409392645) (lf 1409392645)) (node (lf 130303739125901) (lf 8855419034664868462636) (lf 130303739125901) (lf 130303739125901)) (node (lf 12544308438262509764628) (lf 7305793433487435923464) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 16712130745)) (node (node (lf 1187857) (lf 10469605404) (lf 1187857) (lf 1187857)) (node (lf 12953526455) (lf 9150539929242110165056) (lf 12953526455) (lf 12953526455)) (node (lf 14832853149) (lf 7305703380186586021930) (lf 14832853149) (lf 14832853149)) (lf 3326247)) (node (node (lf 12416458901) (lf 123156845821996) (lf 12416458901) (lf 12416458901)) (node (lf 117111478853827) (lf 1008926169741606988) (lf 117111478853827) (lf 117111478853827)) (lf 131407143526599) (lf 3506539)) (node (node (lf 10625756967207516225552) (lf 131956025983066) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 100344827939109294114947084) (lf 9150639022727563657306) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 7449960527) (lf 14228185172))) (node (node (node (lf 319495) (lf 128649974611979) (lf 319495) (lf 319495)) (node (lf 7449468967) (lf 900819986133090358) (lf 7449468967) (lf 7449468967)) (node (lf 9076798001593970114710) (lf 7453250294686092181516) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 17249018049)) (node (node (lf 11879456905) (lf 8855211860285916020764) (lf 11879456905) (lf 11879456905)) (node (lf 1564735) (lf 8855491103254022799424) (lf 1564735) (lf 1564735)) (node (lf 122610245099727) (lf 936857586492899398) (lf 122610245099727) (lf 122610245099727)) (lf 3522881)) (node (node (lf 120407194820755) (lf 109964048269376) (lf 120407194820755) (lf 120407194820755)) (node (lf 98531217785703672605851654) (lf 1117021358502264908) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 8121016393) (lf 3506553)) (node (node (lf 11476967587) (lf 136355548954736) (lf 11476967587) (lf 11476967587)) (node (lf 16040730831) (lf 9150666050922397696102) (lf 16040730831) (lf 16040730831)) (lf 7584211025) (lf 16107266160))) (node (node (node (lf 614411) (lf 1008923973335646294) (lf 614411) (lf 614411)) (node (lf 11216124826914795126800) (lf 8855401025763917086774) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 16711950537) (lf 891813891356016662) (lf 16711950537) (lf 16711950537)) (lf 3178765)) (node (node (lf 1243008891726479364) (lf 8412616103305648078876) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 1441187619047604256) (lf 8265105225299742343240) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 15101304993) (lf 3391829)) (node (node (lf 121506572230805) (lf 126457259802696) (lf 121506572230805) (lf 121506572230805)) (node (lf 4899528773) (lf 8634103163766457532500) (lf 4899528773) (lf 4899528773)) (lf 131407546245347) (lf 3506559)) (node (node (lf 10846928735012479320070) (lf 8855301941074556616748) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 53331750363153) (lf 7674512142180183867400) (lf 53331750363153) (lf 53331750363153)) (lf 958547) (lf 1080958476085461003))))) (node (node (node (node (node (lf 286725) (lf 963870384875814966) (lf 286725) (lf 286725)) (node (lf 127005875364007) (lf 8265042159511796252716) (lf 127005875364007) (lf 127005875364007)) (node (lf 132505178546321) (lf 7305586267904576503816) (lf 132505178546321) (lf 132505178546321)) (lf 13651122103079349665842)) (node (node (lf 1155085) (lf 1117010364392734806) (lf 1155085) (lf 1155085)) (node (lf 132504104607917) (lf 8855419040162426601526) (lf 132504104607917) (lf 132504104607917)) (node (lf 1794139) (lf 7305631313796454940698) (lf 1794139) (lf 1794139)) (lf 3244303)) (node (node (lf 14295408787) (lf 1035913683047907356) (lf 14295408787) (lf 14295408787)) (node (lf 141300197744817) (lf 8265123239698251857992) (lf 141300197744817) (lf 141300197744817)) (lf 1859683) (lf 3424599)) (node (node (lf 990879889489035404) (lf 14362001484) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 5436416069) (lf 9150639019429028773972) (lf 5436416069) (lf 5436416069)) (lf 1071986469458690250) (lf 10469212171))) (node (node (node (lf 1204363) (lf 1035933476472012864) (lf 1204363) (lf 1204363)) (node (lf 33538393350187) (lf 8486457131592242069548) (lf 33538393350187) (lf 33538393350187)) (node (lf 14295916691) (lf 7305676339897124077576) (lf 14295916691) (lf 14295916691)) (lf 7986798679)) (node (node (lf 1695889) (lf 1080987064931844192) (lf 1695889) (lf 1695889)) (node (lf 34638307581975) (lf 954868679756578880) (lf 34638307581975) (lf 34638307581975)) (node (lf 6241869909) (lf 7674737335355692335136) (lf 6241869909) (lf 6241869909)) (lf 3277083)) (node (node (lf 10256777044238822162438) (lf 8855464061865049227292) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 14161600707) (lf 9150666034429723279432) (lf 14161600707) (lf 14161600707)) (lf 125909316706469) (lf 3424613)) (node (node (lf 14966579355) (lf 119861129461846) (lf 14966579355) (lf 14966579355)) (node (lf 129207314800843) (lf 9150666042126304673878) (lf 129207314800843) (lf 129207314800843)) (lf 16175177963) (lf 11543830572))) (node (node (node (lf 11074084997) (lf 116553870311435) (lf 11074084997) (lf 11074084997)) (node (lf 1062944631225090188) (lf 9150593961442522431532) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 52232641372183) (lf 7453376393276635529224) (lf 52232641372183) (lf 52232641372183)) (lf 2105581)) (node (node (lf 2214731785) (lf 125354795368476) (lf 2214731785) (lf 2214731785)) (node (lf 1581241) (lf 8412697187890150195264) (lf 1581241) (lf 1581241)) (node (lf 1826911) (lf 8781559999676346351658) (lf 1826911) (lf 1826911)) (lf 3391789)) (node (node (lf 1515657) (lf 136350985551916) (lf 1515657) (lf 1515657)) (node (lf 125907571875973) (lf 1026943867054456908) (lf 125907571875973) (lf 125907571875973)) (lf 1108016365720846534) (lf 3375473)) (node (node (lf 10805813393) (lf 131956428636256) (lf 10805813393) (lf 10805813393)) (node (lf 6376005711) (lf 9150621011627589025888) (lf 6376005711) (lf 6376005711)) (lf 132507192090799) (lf 15033171975))) (node (node (node (lf 1630343) (lf 981901276059746388) (lf 1630343) (lf 1630343)) (node (lf 16040468655) (lf 981884780365316150) (lf 16040468655) (lf 16040468655)) (node (lf 15101255881) (lf 7305793435686459179020) (lf 15101255881) (lf 15101255881)) (lf 3187075)) (node (node (lf 7674638256168252833928) (lf 7379562406379015110684) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12953575583) (lf 1008916274136842312) (lf 12953575583) (lf 12953575583)) (node (lf 1843297) (lf 7674737351848366751806) (lf 1843297) (lf 1843297)) (lf 3260743)) (node (node (lf 18143888236565) (lf 123158187999296) (lf 18143888236565) (lf 18143888236565)) (node (lf 127008023060679) (lf 8855401042256591503444) (lf 127008023060679) (lf 127008023060679)) (lf 13282196226605658701896) (lf 3391869)) (node (node (lf 1351717) (lf 8412535047308448284716) (lf 1351717) (lf 1351717)) (node (lf 16040714439) (lf 936845487368699952) (lf 16040714439) (lf 16040714439)) (lf 141303419363537) (lf 94563100622859)))) (node (node (node (node (lf 548875) (lf 1008906381149601846) (lf 548875) (lf 548875)) (node (lf 8486322024707295297670) (lf 9150485875051465343020) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1080978823360086160) (lf 828750301493461000) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 16510632146)) (node (node (lf 95118293082253) (lf 1026940568519524363) (lf 95118293082253) (lf 95118293082253)) (node (lf 1080969475564880044) (lf 8855446061760190873654) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 12765561280206010400794) (lf 7305658338692754096160) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 3178773)) (node (node (lf 10537312389) (lf 8412670146501176623132) (lf 10537312389) (lf 10537312389)) (node (lf 1153027620231119024) (lf 9150566955237920948296) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 7181492323) (lf 3440987)) (node (node (lf 4228128799) (lf 15435874380) (lf 4228128799) (lf 4228128799)) (node (lf 114912455614661) (lf 8634058128869695373398) (lf 114912455614661) (lf 114912455614661)) (lf 1071985919098699946) (lf 900805692213133323))) (node (node (node (lf 1597587) (lf 109960223096904) (lf 1597587) (lf 1597587)) (node (lf 90673421238059478307651596) (lf 8043744281021662281772) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14698569923) (lf 882806691161735176) (lf 14698569923) (lf 14698569923)) (lf 16712130743)) (node (node (lf 1302663) (lf 1080989262411497483) (lf 1302663) (lf 1302663)) (node (lf 135802505322663) (lf 1080969471202000960) (lf 135802505322663) (lf 135802505322663)) (node (lf 6510321741) (lf 891813892429758502) (lf 6510321741) (lf 6510321741)) (lf 3490077)) (node (node (lf 12282224791) (lf 100067101294636) (lf 12282224791) (lf 12282224791)) (node (lf 8338874188302428700867) (lf 1026937269984591948) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 1062975421309026468) (lf 3228009)) (node (node (lf 35736342749213) (lf 128657222615126) (lf 35736342749213) (lf 35736342749213)) (node (lf 1053962173398212746) (lf 8486529214475047567450) (lf 1053962173398212746) (lf 1053962173398212746)) (lf 16175177901) (lf 12214255627))) (node (node (node (lf 13221601413) (lf 119856096297036) (lf 13221601413) (lf 13221601413)) (node (lf 3288719399) (lf 8855473077860397006892) (lf 3288719399) (lf 3288719399)) (node (lf 14430134471) (lf 7674755336560062316552) (lf 14430134471) (lf 14430134471)) (lf 210014640652382)) (node (node (lf 5436088337) (lf 136349911810076) (lf 5436088337) (lf 5436088337)) (node (lf 1556650) (lf 9150566950839874437184) (lf 1556650) (lf 1556650)) (node (lf 6510338127) (lf 8191291214212866113584) (lf 6510338127) (lf 6510338127)) (lf 3178801)) (node (node (lf 85232590831888008332066826) (lf 117659958689846) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1026930679425286276) (lf 1117015860944044108) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 1108016365720617126) (lf 3359091)) (node (node (lf 123708011454621) (lf 131956697071716) (lf 123708011454621) (lf 123708011454621)) (node (lf 7449731147) (lf 8634112179761805312100) (lf 7449731147) (lf 7449731147)) (lf 131407411994799) (lf 15301927012))) (node (node (node (lf 1188989884648439812) (lf 1026937269984591883) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 12819226791) (lf 8043735279319965663286) (lf 12819226791) (lf 12819226791)) (node (lf 1761481) (lf 7305793440084505690132) (lf 1761481) (lf 1761481)) (lf 3482023)) (node (node (lf 3422740499) (lf 8265006121918684200988) (lf 3422740499) (lf 3422740499)) (node (lf 12819292319) (lf 1080973869248512072) (lf 12819292319) (lf 12819292319)) (node (lf 1585320401457348640) (lf 8191291221909447508030) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3342667)) (node (node (lf 85837127663781805736280076) (lf 136352327729216) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 7896134315035445444742) (lf 8634058127770183745620) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 1925227) (lf 3506557)) (node (node (lf 125905692565667) (lf 7379562415175108132908) (lf 125905692565667) (lf 125905692565667)) (node (lf 53331750412361) (lf 7305541231908302716936) (lf 53331750412361) (lf 53331750412361)) (lf 1153054011731837136) (lf 981879285827190828)))) (node (node (node (node (lf 1106053) (lf 900825483422728203) (lf 1106053) (lf 1106053)) (node (lf 11745468587) (lf 1026915279751970860) (lf 11745468587) (lf 11745468587)) (node (lf 1728595) (lf 6272640657369000624136) (lf 1728595) (lf 1728595)) (lf 2023543)) (node (node (lf 774698310208405636) (lf 1080983764853276683) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12416491669) (lf 9150639002936354357302) (lf 12416491669) (lf 12416491669)) (node (lf 120410684874907) (lf 882806692772347936) (lf 120410684874907) (lf 120410684874907)) (lf 3162391)) (node (node (lf 1745045) (lf 9150548916650155622428) (lf 1745045) (lf 1745045)) (node (lf 1597507) (lf 9150593976835685220424) (lf 1597507) (lf 1597507)) (lf 15369789603) (lf 3318163)) (node (node (lf 4228112407) (lf 117661971955796) (lf 4228112407) (lf 4228112407)) (node (lf 114912455598217) (lf 9150593984532266614870) (lf 114912455598217) (lf 114912455598217)) (lf 7315742797) (lf 963856091224653852))) (node (node (node (lf 1409359877) (lf 1008916276754251848) (lf 1409359877) (lf 1409359877)) (node (lf 97318390292621) (lf 8412697176895033917484) (lf 97318390292621) (lf 97318390292621)) (node (lf 12544308438262509879364) (lf 1071957875511640072) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 1117028512710705334)) (node (node (lf 1695903) (lf 100066027552796) (lf 1695903) (lf 1695903)) (node (lf 1107989974287310998) (lf 8412670166292385923136) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 6241755165) (lf 7674737338654227218470) (lf 6241755165) (lf 6241755165)) (lf 3244321)) (node (node (lf 1237141) (lf 116559775957036) (lf 1237141) (lf 1237141)) (node (lf 55531042054213) (lf 1117009263874179148) (lf 55531042054213) (lf 55531042054213)) (lf 7449927719) (lf 3391851)) (node (node (lf 53330676293661) (lf 125358956118106) (lf 53330676293661) (lf 53330676293661)) (node (lf 42336231399437) (lf 8855473103149164445786) (lf 42336231399437) (lf 42336231399437)) (lf 7584211051) (lf 622599))) (node (node (node (lf 1105927) (lf 125353386082380) (lf 1105927) (lf 1105927)) (node (lf 4228243499) (lf 8412580088802280210486) (lf 4228243499) (lf 4228243499)) (node (lf 135804653068487) (lf 7453178237092054122508) (lf 135804653068487) (lf 135804653068487)) (lf 1720439936224313406)) (node (node (lf 11879456909) (lf 8264916049926136627228) (lf 11879456909) (lf 11879456909)) (node (lf 4362575917) (lf 9150593972437638709312) (lf 4362575917) (lf 4362575917)) (node (lf 6376087583) (lf 909834889216999492) (lf 6376087583) (lf 6376087583)) (lf 3440961)) (node (node (lf 120407060603027) (lf 126456051843126) (lf 120407060603027) (lf 120407060603027)) (node (lf 1630279) (lf 1053968763756265548) (lf 1630279) (lf 1630279)) (lf 6913040457) (lf 3408249)) (node (node (lf 2617548835) (lf 136354877866086) (lf 2617548835) (lf 2617548835)) (node (lf 14027448523) (lf 9150666049822886068324) (lf 14027448523) (lf 14027448523)) (lf 1080995317645164718) (lf 15435874315))) (node (node (node (lf 106507) (lf 1117009263874179079) (lf 106507) (lf 106507)) (node (lf 35737416605713) (lf 9150539923744552026166) (lf 35737416605713) (lf 35737416605713)) (node (lf 1843413) (lf 828750302432985110) (lf 1843413) (lf 1843413)) (lf 3227913)) (node (node (lf 14161240211) (lf 900805692481929244) (lf 14161240211) (lf 14161240211)) (node (lf 1441187619047702576) (lf 8855392028460266979400) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15101321377) (lf 8191291228506517274698) (lf 15101321377) (lf 15101321377)) (lf 3490125)) (node (node (lf 88521223397517) (lf 119860189937736) (lf 88521223397517) (lf 88521223397517)) (node (lf 8486466157489704943750) (lf 8634085149367948017748) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 13355938164705535279146) (lf 3408255)) (node (node (lf 125905692565637) (lf 8265006130714777223212) (lf 125905692565637) (lf 125905692565637)) (node (lf 62128917192781) (lf 828743704423596040) (lf 62128917192781) (lf 62128917192781)) (lf 1153054011597390000) (lf 1026915282369413164)))) (node (node (node (node (lf 1597573) (lf 981890280943468608) (lf 1597573) (lf 1597573)) (node (lf 15772016811) (lf 7896161321232462676012) (lf 15772016811) (lf 15772016811)) (node (lf 5839151123) (lf 7674593206973476683784) (lf 5839151123) (lf 5839151123)) (lf 8121147447)) (node (node (lf 1187979) (lf 1026943867054456843) (lf 1187979) (lf 1187979)) (node (lf 1343636) (lf 8043681241621995257920) (lf 1343636) (lf 1343636)) (node (lf 990912328639266970) (lf 999900283084193824) (lf 990912328639266970) (lf 990912328639266970)) (lf 3293463)) (node (node (lf 14295408773) (lf 8412724189696705167388) (lf 14295408773) (lf 14295408773)) (node (lf 13624713411) (lf 8855473093253559795784) (lf 13624713411) (lf 13624713411)) (lf 15772442819) (lf 3490145)) (node (node (lf 12819112095) (lf 126458065109076) (lf 12819112095) (lf 12819112095)) (node (lf 1663051) (lf 8634112172065223917654) (lf 1663051) (lf 1663051)) (lf 7584194605) (lf 1026906483658555403))) (node (node (node (lf 4630618117) (lf 1053952273028038728) (lf 4630618117) (lf 4630618117)) (node (lf 97318390243469) (lf 9150566939844758159404) (lf 97318390243469) (lf 97318390243469)) (node (lf 14832804037) (lf 7453367386077380771848) (lf 14832804037) (lf 14832804037)) (lf 140754200477880)) (node (node (lf 1140957193) (lf 116558702215196) (lf 1140957193) (lf 1140957193)) (node (lf 1515703) (lf 8043744292016778559552) (lf 1515703) (lf 1515703)) (node (lf 15101305045) (lf 999900283755282474) (lf 15101305045) (lf 15101305045)) (lf 3162411)) (node (node (lf 1319061) (lf 125355869110316) (lf 1319061) (lf 1319061)) (node (lf 125907571876035) (lf 1035947767908483148) (lf 125907571876035) (lf 125907571876035)) (lf 127008828350631) (lf 3539307)) (node (node (lf 10805829789) (lf 136354072559706) (lf 10805829789) (lf 10805829789)) (node (lf 100344827939107644646129676) (lf 9150666044325327929434) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 7449960495) (lf 14227767307))) (node (node (node (lf 581639) (lf 128652189450316) (lf 581639) (lf 581639)) (node (lf 7449600047) (lf 7822320307239519846454) (lf 7449600047) (lf 7449600047)) (node (lf 15101255893) (lf 882806691430170636) (lf 15101255893) (lf 15101255893)) (lf 17248952545)) (node (node (lf 14026940553) (lf 9150359765465805717532) (lf 14026940553) (lf 14026940553)) (node (lf 4362592311) (lf 9150639008433912496192) (lf 4362592311) (lf 4362592311)) (node (lf 122610245099679) (lf 999907981276201030) (lf 122610245099679) (lf 122610245099679)) (lf 3547567)) (node (node (lf 14698143899) (lf 12885524544) (lf 14698143899) (lf 14698143899)) (node (lf 98531217821735768159698950) (lf 1117024657037197388) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 8121098341) (lf 3539321)) (node (node (lf 15235063971) (lf 819749695282135084) (lf 15235063971) (lf 15235063971)) (node (lf 13893198023) (lf 9150666053121420951658) (lf 13893198023) (lf 13893198023)) (lf 7584210993) (lf 16644104312))) (node (node (node (lf 1155211) (lf 1008923970718318603) (lf 1155211) (lf 1155211)) (node (lf 11216124835161333678096) (lf 9150548930943806783542) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1843401) (lf 1071957876451164182) (lf 1843401) (lf 1843401)) (lf 3195149)) (node (node (lf 10182981046450943836164) (lf 9150485866255372320796) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1441187618913386528) (lf 8412679177889687191624) (lf 1441187618913386528) (lf 1441187618913386528)) (lf 17248821457) (lf 3424597)) (node (node (lf 720662262378037388) (lf 128656283091016) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 40136939708425) (lf 8855464092651374805076) (lf 40136939708425) (lf 40136939708425)) (lf 131407411962059) (lf 3539327)) (node (node (lf 10847144907794593103878) (lf 9150449846254446313516) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 101553901350691461298454544) (lf 8191020976244990836744) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 974947) (lf 1116987274648551468))))) (node (node (node (node (node (lf 548869) (lf 981884780365135879) (lf 548869) (lf 548869)) (node (lf 819750800901554310) (lf 8412616112101741101100) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 132506252353681) (lf 7674521149379438624776) (lf 132506252353681) (lf 132506252353681)) (lf 2023651)) (node (node (lf 42334217805837) (lf 1008926172358901850) (lf 42334217805837) (lf 42334217805837)) (node (lf 132503030833297) (lf 9150566945342316298294) (lf 132503030833297) (lf 132503030833297)) (node (lf 12765570287955625001034) (lf 828759098794573850) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3260687)) (node (node (lf 10537312403) (lf 1080949679992700956) (lf 10537312403) (lf 10537312403)) (node (lf 141300197744801) (lf 8412697192288196706376) (lf 141300197744801) (lf 141300197744801)) (lf 6913040483) (lf 3490135)) (node (node (lf 1302559) (lf 14630469708) (lf 1302559) (lf 1302559)) (node (lf 44535120437257) (lf 9150666041026793046100) (lf 44535120437257) (lf 44535120437257)) (lf 1071986469458690218) (lf 10470121500))) (node (node (node (lf 1335435) (lf 1053947873035026443) (lf 1335435) (lf 1335435)) (node (lf 26941055131661) (lf 8634031084182186917932) (lf 26941055131661) (lf 26941055131661)) (node (lf 14698602707) (lf 7231916385199915925512) (lf 14698602707) (lf 14698602707)) (lf 7986798647)) (node (node (lf 1302667) (lf 1080987063388209163) (lf 1302667) (lf 1302667)) (node (lf 105015777091751) (lf 981890277923455040) (lf 105015777091751) (lf 105015777091751)) (node (lf 6241869901) (lf 7674737337554715590692) (lf 6241869901) (lf 6241869901)) (lf 3375389)) (node (node (lf 10671546515) (lf 9150611967044938924060) (lf 10671546515) (lf 10671546515)) (node (lf 15235342531) (lf 963886874261880908) (lf 15235342531) (lf 15235342531)) (lf 129757741859012) (lf 3457381)) (node (node (lf 12819095703) (lf 123159664394326) (lf 12819095703) (lf 12819095703)) (node (lf 129207314768067) (lf 8412724223781565628506) (lf 129207314768067) (lf 129207314768067)) (lf 15906726117) (lf 11543085067))) (node (node (node (lf 13221568645) (lf 117656804573260) (lf 13221568645) (lf 13221568645)) (node (lf 1062946280693858444) (lf 8634103141776224976940) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 12618104422856248672326) (lf 7674737322161552801800) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 2105565)) (node (node (lf 3288473609) (lf 126454307012636) (lf 3288473609) (lf 3288473609)) (node (lf 16711688377) (lf 8486484164185122619456) (lf 16711688377) (lf 16711688377)) (node (lf 53332690034775) (lf 7305766433879904206896) (lf 53332690034775) (lf 53332690034775)) (lf 3440941)) (node (node (lf 828750302433935496) (lf 109963377180726) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 125908377182341) (lf 1035951066443415628) (lf 125908377182341) (lf 125908377182341)) (lf 1108016365720846502) (lf 3408241)) (node (node (lf 15100813469) (lf 136354475212896) (lf 15100813469) (lf 15100813469)) (node (lf 7449747535) (lf 8855491120846208843872) (lf 7449747535) (lf 7449747535)) (lf 132507192058063) (lf 15033491552))) (node (node (node (lf 1188959098322862084) (lf 981901273039798283) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 11745452199) (lf 1026920777310109750) (lf 11745452199) (lf 11745452199)) (node (lf 16711950551) (lf 7674737324360576057356) (lf 16711950551) (lf 16711950551)) (lf 3227907)) (node (node (lf 1543675923) (lf 7822284264148849655836) (lf 1543675923) (lf 1543675923)) (node (lf 106115691372719) (lf 1026930672914759752) (lf 106115691372719) (lf 106115691372719)) (node (lf 53332690051105) (lf 8191246185913173721150) (lf 53332690051105) (lf 53332690051105)) (lf 3293511)) (node (node (lf 15944730714125) (lf 125357211287616) (lf 15944730714125) (lf 15944730714125)) (node (lf 118211393151171) (lf 9150548947436481200212) (lf 118211393151171) (lf 118211393151171)) (lf 1621357445350457416) (lf 3416479)) (node (node (lf 55528357404707) (lf 8486322023603420708908) (lf 55528357404707) (lf 55528357404707)) (node (lf 16040845519) (lf 1071953476190060592) (lf 16040845519) (lf 16040845519)) (lf 132507191877809) (lf 94567328743468)))) (node (node (node (node (lf 286739) (lf 1035927978913873974) (lf 286739) (lf 286739)) (node (lf 1400875) (lf 954857684640301100) (lf 1400875) (lf 1400875)) (node (lf 1080987069898670224) (lf 7231844327605877866504) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 991349)) (node (node (lf 95118293049477) (lf 1053962168632688730) (lf 95118293049477) (lf 95118293049477)) (node (lf 1080961229026328720) (lf 9150593966940080570422) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 12765570287405265141786) (lf 7305676353091263610912) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3195157)) (node (node (lf 1286293) (lf 8486457122796149047324) (lf 1286293) (lf 1286293)) (node (lf 1153027620231119008) (lf 8412724213885960978504) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 15504023779) (lf 3473755)) (node (node (lf 6375612447) (lf 15704342604) (lf 6375612447) (lf 6375612447)) (node (lf 13490512069) (lf 8855419057754612645974) (lf 13490512069) (lf 13490512069)) (lf 1941613) (lf 85767007469579))) (node (node (node (lf 1597603) (lf 954873081225707592) (lf 1597603) (lf 1597603)) (node (lf 90673421238057828838834188) (lf 8412679162496524402732) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14698569875) (lf 891813890416492552) (lf 14698569875) (lf 14698569875)) (lf 16577781975)) (node (node (lf 1433735) (lf 1080992560946429963) (lf 1433735) (lf 1433735)) (node (lf 135802505322647) (lf 1116998268757835840) (lf 135802505322647) (lf 135802505322647)) (node (lf 6510321693) (lf 999900283486847014) (lf 6510321693) (lf 6510321693)) (lf 3522845)) (node (node (lf 14429905047) (lf 105564659515436) (lf 14429905047) (lf 14429905047)) (node (lf 1613893) (lf 1035944469373550668) (lf 1613893) (lf 1613893)) (lf 129757741613220) (lf 3309929)) (node (node (lf 53328528793629) (lf 131955757547606) (lf 53328528793629) (lf 53328528793629)) (node (lf 1053962173196812426) (lf 8634103167064992415834) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 15906676909) (lf 12886007872))) (node (node (node (lf 11074183301) (lf 123154362794060) (lf 11074183301) (lf 11074183301)) (node (lf 4228259887) (lf 8855491092258906521644) (lf 4228259887) (lf 4228259887)) (node (lf 14967038151) (lf 8191291192222633558024) (lf 14967038151) (lf 14967038151)) (lf 210014640652350)) (node (node (lf 5436219409) (lf 6715389547731715719196) (lf 5436219409) (lf 5436219409)) (node (lf 1556634) (lf 8486511185782886891584) (lf 1556634) (lf 1556634)) (node (lf 6510338079) (lf 891817192172601406) (lf 6510338079) (lf 6510338079)) (lf 3309873)) (node (node (lf 87421711769747) (lf 119858981978166) (lf 87421711769747) (lf 87421711769747)) (node (lf 8412670170696942895236) (lf 1053967664244621388) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 9076870067985174806694) (lf 3424627)) (node (node (lf 12953329809) (lf 136354743648356) (lf 12953329809) (lf 12953329809)) (node (lf 6375989319) (lf 9150621013826612281444) (lf 6375989319) (lf 6375989319)) (lf 1080995317913796814) (lf 15301640203))) (node (node (node (lf 13490069641) (lf 1053958870097805396) (lf 13490069641) (lf 13490069641)) (node (lf 16040452263) (lf 8412670160794827784246) (lf 16040452263) (lf 16040452263)) (node (lf 2040023) (lf 7674737328758622568468) (lf 2040023) (lf 2040023)) (lf 3514795)) (node (node (lf 10403094675) (lf 8412580074508629049372) (lf 10403094675) (lf 10403094675)) (node (lf 864796144030826654) (lf 1117002666804346952) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 12986944728738600452128) (lf 7674737355146901635140) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3375437)) (node (node (lf 85837127663780156267462668) (lf 13422395464) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 8486430125394151096454) (lf 8855419056655101018196) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 61030076604459) (lf 3539325)) (node (node (lf 15369281699) (lf 864785691555921964) (lf 15369281699) (lf 15369281699)) (node (lf 62127843434569) (lf 7674476113383164837896) (lf 62127843434569) (lf 62127843434569)) (lf 1153054011731837104) (lf 981879282806915083)))) (node (node (node (node (lf 1138821) (lf 105558217064459) (lf 1138821) (lf 1138821)) (node (lf 11611234467) (lf 1053936877918847020) (lf 11611234467) (lf 11611234467)) (node (lf 5839167571) (lf 7231871349203642138632) (lf 5839167571) (lf 5839167571)) (lf 991351)) (node (node (lf 774704907479523466) (lf 1117012562409111559) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 1507492) (lf 9150666024534118629430) (lf 1507492) (lf 1507492)) (node (lf 999920078253867210) (lf 891813892027105312) (lf 999920078253867210) (lf 999920078253867210)) (lf 3211543)) (node (node (lf 10537312389) (lf 8412697168098940895260) (lf 10537312389) (lf 10537312389)) (node (lf 4765294659) (lf 8634103157169387765832) (lf 4765294659) (lf 4765294659)) (lf 15772475619) (lf 3375457)) (node (node (lf 6375596055) (lf 119860995244116) (lf 6375596055) (lf 6375596055)) (node (lf 13490495625) (lf 8634103164865969160278) (lf 13490495625) (lf 13490495625)) (lf 7315742765) (lf 963856087935844363))) (node (node (node (lf 2483101701) (lf 1026930675263766600) (lf 2483101701) (lf 2483101701)) (node (lf 95119232770189) (lf 8486484153190006341676) (lf 95119232770189) (lf 95119232770189)) (node (lf 12544308438262509879316) (lf 7305766411889671651336) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 2039929)) (node (node (lf 1695919) (lf 105563585773596) (lf 1695919) (lf 1695919)) (node (lf 1107986675685179542) (lf 8634031095177303195712) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 15101305051) (lf 8781541983078813581350) (lf 15101305051) (lf 15101305051)) (lf 3162407)) (node (node (lf 1319063) (lf 117659287601196) (lf 1319063) (lf 1319063)) (node (lf 55531042086981) (lf 1008923970718318668) (lf 55531042086981) (lf 55531042086981)) (lf 6912794663) (lf 3441003)) (node (node (lf 10625612834976808796176) (lf 126458467762266) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 44535388872717) (lf 9150621008329054142554) (lf 44535388872717) (lf 44535388872717)) (lf 7584211047) (lf 1105996))) (node (node (node (lf 73735) (lf 125351037075467) (lf 73735) (lf 73735)) (node (lf 7449468971) (lf 8855301946572114755638) (lf 7449468971) (lf 7449468971)) (node (lf 122609976533143) (lf 828750301761896460) (lf 122609976533143) (lf 122609976533143)) (lf 17249018097)) (node (node (lf 14026940557) (lf 8412490002516081475612) (lf 14026940557) (lf 14026940557)) (node (lf 4362575901) (lf 8855464081656258527296) (lf 4362575901) (lf 4362575901)) (node (lf 123710025195735) (lf 936856486981271620) (lf 123710025195735) (lf 123710025195735)) (lf 3473729)) (node (node (lf 14698127515) (lf 131953610063926) (lf 14698127515) (lf 14698127515)) (node (lf 56630687899719) (lf 1080990361923141708) (lf 56630687899719) (lf 56630687899719)) (lf 8121098343) (lf 3424633)) (node (node (lf 2886000675) (lf 131957099724906) (lf 2886000675) (lf 2886000675)) (node (lf 14027448519) (lf 8855491124144743727206) (lf 14027448519) (lf 14027448519)) (lf 1076488969238724782) (lf 15704342539))) (node (node (node (lf 221195) (lf 1117009264881107028) (lf 221195) (lf 221195)) (node (lf 62126769446957) (lf 8043744286519220420662) (lf 62126769446957) (lf 62126769446957)) (node (lf 1745097) (lf 7305631311597431685142) (lf 1745097) (lf 1745097)) (lf 3293449)) (node (node (lf 945840594210685075) (lf 7822320292945868685340) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 1441187619047702560) (lf 9150539933640156676168) (lf 1441187619047702560) (lf 1441187619047702560)) (lf 141302345490593) (lf 3178833)) (node (node (lf 121506840682651) (lf 123158724870216) (lf 121506840682651) (lf 121506840682651)) (node (lf 1646665) (lf 8855446078252865290324) (lf 1646665) (lf 1646665)) (lf 13355929156955920744490) (lf 3441023)) (node (node (lf 15369281669) (lf 8412580083304722071596) (lf 15369281669) (lf 15369281669)) (node (lf 53331750395921) (lf 7231790284410349322248) (lf 53331750395921) (lf 53331750395921)) (lf 974965) (lf 1053936877918584843)))) (node (node (node (node (lf 1204359) (lf 981890277923356683) (lf 1204359) (lf 1204359)) (node (lf 15771984035) (lf 8043735273822407524396) (lf 15771984035) (lf 15771984035)) (node (lf 14430150867) (lf 8191102041038283653128) (lf 14430150867) (lf 14430150867)) (lf 974951)) (node (node (lf 1187975) (lf 1035951068658057312) (lf 1187975) (lf 1187975)) (node (lf 12349374612) (lf 8265042170506912530496) (lf 12349374612) (lf 12349374612)) (node (lf 999919527894007962) (lf 1071957877122252832) (lf 999919527894007962) (lf 999919527894007962)) (lf 3326231)) (node (node (lf 1237015) (lf 8855446047466539712540) (lf 1237015) (lf 1237015)) (node (lf 14161584323) (lf 9150620998433449492552) (lf 14161584323) (lf 14161584323)) (lf 15772442787) (lf 3514795)) (node (node (lf 14966595743) (lf 128657088397396) (lf 14966595743) (lf 14966595743)) (node (lf 58829979623499) (lf 8855473100950141190230) (lf 58829979623499) (lf 58829979623499)) (lf 7315693645) (lf 1053928081825431563))) (node (node (node (lf 4630683653) (lf 1080973870792310856) (lf 4630683653) (lf 4630683653)) (node (lf 130304007577765) (lf 8412724198492798189612) (lf 130304007577765) (lf 130304007577765)) (node (lf 14295802005) (lf 7674728314962298044424) (lf 14295802005) (lf 14295802005)) (lf 892989)) (node (node (lf 2214731789) (lf 117658213859356) (lf 2214731789) (lf 2214731789)) (node (lf 16711622839) (lf 8412679173491640680512) (lf 16711622839) (lf 16711622839)) (node (lf 15101304989) (lf 1071957877793341482) (lf 15101304989) (lf 15101304989)) (lf 3195179)) (node (node (lf 1220745) (lf 126455380754476) (lf 1220745) (lf 1220745)) (node (lf 125908377182403) (lf 1053962166686400588) (lf 125908377182403) (lf 125908377182403)) (lf 135805726941383) (lf 3244399)) (node (node (lf 106113677910173) (lf 125359358771296) (lf 106113677910173) (lf 106113677910173)) (node (lf 100344827939109294114897932) (lf 8855464099248444571744) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 110620845065368920025317422) (lf 14228217940))) (node (node (node (lf 1122439) (lf 131948912148491) (lf 1122439) (lf 1122439)) (node (lf 11879702699) (lf 7896107283534492270646) (lf 11879702699) (lf 11879702699)) (node (lf 14430150857) (lf 891813890684928012) (lf 14430150857) (lf 14430150857)) (lf 17248952513)) (node (node (lf 11879587985) (lf 8412535038512355262492) (lf 11879587985) (lf 11879587985)) (node (lf 4362592303) (lf 9150666030031676768320) (lf 4362592303) (lf 4362592303)) (node (lf 1008928926708908190) (lf 1071965575314260038) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3260741)) (node (node (lf 14698111123) (lf 116561118134336) (lf 14698111123) (lf 14698111123)) (node (lf 118210990497987) (lf 8265105231896812109908) (lf 118210990497987) (lf 118210990497987)) (lf 7584129097) (lf 3187075)) (node (node (lf 11476983971) (lf 7822239236948668891180) (lf 11476983971) (lf 11476983971)) (node (lf 14966972619) (lf 720652914045222924) (lf 14966972619) (lf 14966972619)) (lf 13577312605488510795824) (lf 16643981323))) (node (node (node (lf 1269899) (lf 1026938371845161046) (lf 1269899) (lf 1269899)) (node (lf 132503030849709) (lf 8412697182392592056374) (lf 132503030849709) (lf 132503030849709)) (node (lf 2040033) (lf 7674728322658879438870) (lf 2040033) (lf 2040033)) (lf 3244301)) (node (node (lf 1243039678052057092) (lf 954848888547278876) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 106115691389105) (lf 8634040106774604464200) (lf 106115691389105) (lf 106115691389105)) (lf 15101206689) (lf 3473749)) (node (node (lf 990879889489084564) (lf 131954818023496) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 5436416071) (lf 9150611997831264501844) (lf 5436416071) (lf 5436416071)) (lf 131407411962027) (lf 117656804573195)) (node (node (lf 10847144912193109417990) (lf 900814488574951468) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 132505178595529) (lf 6124994647185017716744) (lf 132505178595529) (lf 132505178595529)) (lf 974931) (lf 864791188308672523))))))
set_option maxRecDepth 524288 in
private def p24392 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x7fc6cb835a8ccb0174332474b822234aa007c24f001d1d0606f8d2e8a4701943a0406780ae019a036c05700d901a602b806886bb1844291414d80ee05321adc05d06b5022603a808886b301741ac420180ba0d7202dc05b040107f602d81fc83ff016c0ff412380b2048a092c0590249048602c8120811701d4045443b8c2610ea21cc613087110de3098436874301ec1d044358c2610d23a1c8f111b51ce616a8cf88e5b1d643a747058eb21c12392c7590e491c7e3b387628de31d9c37846c58ece1b12354c7670d51004e3a880128dbb1d4439646918ea21a42179c75f05e51b6e36e86da8d971b7436546af8dba1aba38ec71f0e391c4638f87108e0f1c7c38347018e3e1c0237ac71f0de91ab638f86ac8e671d2c39c46f38e961bca393c74b0e4d06263b981888e631dcc39946d18da21cc238ac7150e851cbe38a872e8c871dbc32147658eda190a3b1c7650c851d363b186428ccf1dac32146058ed2190a0c4c74d0c09004e3338012829706240a54d51810235426a7c0811a9d0ea604183a8813301f404c409580fa0252103c063040d0eae04183aa875f020c1d7420b80c6082a104c06304110886040822086df01941b7409380fa024a048c07d0121025e03e809680e3017c0384d0580fe34120b0c07f02c10dc6032837086e701941b9436d80ca0db269bc3231a6d34b60228d2c841b018c10641b78d6a06da0a5c07701d205940a54d9d8a3a00c2347c035018e1a3c6ce46c98e961b226e8c0c71b39140627d85010c950dd603283749b9f137c2708dcd884e12726e5c5a904853726323830c8ddb1b4437646a18ebe1a82375c07f034a1baa35fc1d903f1084e35f82128ec309ac2eb468780be011403843fd86ee0ff204dc68701351d0607183d701711bae07183d901711a4e3a086928d071b84338468181361a0c3b086ea84fb020412f80b880d7015c04d86810ebe19c4035800504f9371e14380b89b27026c6c981228e6b1cd43b38d8b8eea1932001c2a50005360605282908d7319d4360468b89fe102a33bc68b01350bce340809a84fb36040fe403780ae00dc03341fb857a0ad2007c2f304f9000e02b80030e2a1ae40fd800f000a362a001c0570cee1a740014dc584460a2a351c6990d451b0e38a86c29b8709942eb46e98da21ba26e0c2650bd91a3e34780fa9b7f03541454dbd867a34726ddc6750cfd36e6251841b098e12226bcc0631af1084603c82109b6f0af414c4db581aa08f41454d7d80fa035411e8d7c9b671d5c36a4db183ca0a726d7c6430eaa1d9c3b24dad858a0a62337c66f0e0135e61308d789b57104c2764da9858a0a5a6d3c7750e171d9c38547578eb21d5a344c6890135369607c82989b471c1c38f877a8df71d9c37d4da1821e0a626cfc621099619423b8c7730ee235d2347c68f0ec219ca6c7c3db01711afe04d8d8f0d7d1af63af86bc8ceb1d4433a4d9d80b636725cec44517390eb604183ac9b3b00d4033467d8ec219f26bfcd7f04f5366e68b86509b33183c6ba8d178c86345c3b84d7d8096024235bc7610d7d19ee0e683128cd7026c04586810ebe19ea332c6b70d72199433586710dce35f2342c685013535f66be806a8dc71d443714d978d721c54373400380ce000c0904d9581060f5405c46698cd2026a34cc7510d31364e34c87510d0919a633486868d9f19ac3674d7d800e0d6a34ac75f0d291a96033809b1afa19c234dc7410d4919a6334869b024136266c486b69b231d7c35b46e18ebe1b826c7c7610d051ac635881b89b1b02841454d8b8242019c34a8d898ebe19c26c3c7610d1d36163ba8d838ece1cd26c0c6b9013619ac3444d7f81361b346bec75f0d0135ee031826d1af307641034749857e18f2336c66d0e9134860238d208cdf19bc3ad4d77825e0ada6bac6170ca135ce0e281848c4b18941ab84469ae307740184d6f89da184c20b871b0dfa10da6b6c1db009607e26b5c6230ca135a60878d649acf03e46b2c2c90531358e2758d618df61d9c38c4d5f858a357608a82988c73183c31c474f8e9e181237ec7590df9356e07083129ab3013c0fc4d578df21c263b987089aab037c14547038ee61c0a6a9c289050202e26a8c1e104d608826a7c267044135363b887730e89352e27584138eae1d6438d4409881202942094d498c26105c21a4d47803200b41a54d4583b60b4a6a1c2cf05a6350604081db04d20882693c3231a4d34fe032836f0c5e0db2372c6e51a7b1d0434d4d3b815602c40184d398c861c943ac876883bb07743064d3780ca0f741b64d35863e0c8430644ef899213ba699c09f015a074a698c3d9082134be14880b303a534b602f80db00e134ae08181eb006134a613285d49a4f020c1ee83a89a4b028426f4d2387ae01941c6831b06dd348602f80dd072a01c268fc64305ea1d943b386d29a3b07dc0f780309a37129c1cf8595090e346632187091a2f1dcc3b14d158b2a0e7c2ba47238ece1c8a689c22b1a23190c364874b0ed5343e253839f0919343625184889a17193c684c7531a0f1dcc3b84d0581ea0582681c60b0c12152c2a2826f040d3406307861d0c7127ee55c82d5145123c616b82d913f5236e47882d511b533fe2118425006133f667e859713ad33f60f98942841b077c133820c99f7128c263841b090d33e613b859d045533de1f983f91699) (q (ReplayFast.packedGroup 6 0x3cfe25d815702fd3cf6119828a901b12ec325480380c6018415b462590022034402862510053cee03280631e73143c2a546258956105c31284eb0e061c5a332c01b040d07f633281fc9e6f096c0fe4f35814a028c2eb46a3863a0ea22f9c4290be30cac30641918be219142f940eb832203ac0b286a281a3034403846898d1216fa799c6fd0da915f61f0857d06560eaa798c7330e1d3cbe2d183b89e5b107c795c6330c193ca60ce8ebe8e6b16442648f290c0217fc39a85709e5313242c88ea91e3d10ce300843306b93a6e2558e9a9e4b0b647924f278a1e149a73dc5290a4e014c73d4f258b46021c791c6670de60efa790c10b05393c7e25184c9090d3c7619e834500613b4616e8ed09e37013404c4ddb810602046ed4f198c523c5e32d863c9b1336240344f158c1e12bc7814f1381f210da788c08300fe12ec24d4f0f8c5218f2786cec109d93c2e0e883129e1307441874f078b56192a782c58b0b1a16942ea48598b4621623fcc5b30c9d1fd62e085ee8fcf1f9c04180810b3e16543fa8d970ff13bde03e80810b5e3bda38ac07d00fe130408d81828d131c543444f039c1e18126e6c0ab014e020c03f8dcd09c2126a71bc4ab0c1e1d9430287011c6d216604180810b2e168442c4f01873e121a77fc419086d3bee041807f09723bea77ec39f0aed3bee210849c9df31ccc2b94ef783e6091277ace2f0ae537766ee858890bb345c327466d8cce19b42ef485990ba365c42c4ef39a5a0c4a778c4c909113736041807f1b993bbe087817c9c8f391c3024e799cf210d2776c26703be0822770c2611dc13bae02680949dd3266c4c1833312e13b9e2cb85b90e3e1dd476c4ee58c1a07841694ee380f2092c3444ee183b2082276fc0e3081d3b76088829e9db7012406a823501293b6630f864e9daf037c76ac19d01713b4e1f283728ee31dc43a94ed185aa0bda767c4271c793b36284835c90ab3afc05c807f05a520b6766882d066a2152766c337066220da765c60f1b5f340416a8dae9d930b5413b8d1e9d8f369c2444ec584c60a2a761c26305dd3b0638e87649d7f020413480b89b2701646c946b98d720842113c2271d7b075c1084ebb80a600c275cc5191d6f18c43064eb5814a028c2e94eb387a214cc1ad444f889e0f8e1f1837286df0f741b74eb1896a0b6404383bf1c0e05ba757c5731d5b0b6c755c20f05993aa6388877b0e1e1ccc2da85710bfa1932149c45d08ca0d2a146c29301460a32753c2e105993a961d884ea9d47190475084cb0df2341c3264e118c82132c74d8d6f05b638426b7c6411add3a8620b84369d37105c74d4e9f89da3a7638e877a9d37367c21b86fd0eed3a66164830e9d2f196c3254e95897a192a749c4bd1c153a4631686570c793a3e2da864e9d1b1c4c3578e8b9ace05ba744c6a90e313a1e13482ee9d0b1694325436f86460dba741c5af0c953a0673c843a9cff16ac2fa43538cae192a1a4c349003a0d4a73ec04d1cf70c741a54e798e021d9273bc4c9094613b270ec5931c3939d610d8e7382ae0b4a247c4d1091d396e2c88e5a9ce310842204e6f83e60a72736c2c5053d39ae0ab81829cd307cc294445b825e18cc22d4e678c660ad2732c6670e6615da731c60b0a52149c029831f069539863aa8e409cbf07cc14b4e5d84360b4a72dc5b50ae9396628885849caf055c1674e558cc207341874e53877615dc728c7310ddd393e37d84cb0e3213aa209c4130c713936264848a9c97185c724c7010eb618e2723c6fd086d391630b81570c72185c3a98d070ca2390e16d82ce9c83185c31c4e3f897638f60ab84989c77197c3254e398e321c6c37d8e378eae10dc2ff86389c6b0fd4719c59b077538c628a8513006138662578e189c5f1cc43a64dc784fe371a704c4a51c1136ce6d982f68397072c0e080b89c5b046c14e4e2b84ee08b2714c21b0b0d389e14285f49c4b1abc3214e238a2214a2710c21b0599387e0ed82209c3701ec03a8e1a9c3b01ec03c8e0c9c370fd41dd4e1980ee01d416b8e17836a05b270acdb91c27383c3864e1183560c3a707c7570c71383628485769c1719843254e0988321232703c6f30d55381618d838f06d91a0e341835a9c07145c2c24e01897e0612341c68300d137fe26d8427092d37f628b85d29bf7065415281209bf3109c25b84d7092d365e2d38d969bef0a3c05b840c9b3b13f43254cf383521382678c51f1b390f1667983c5079e33c2679ccf5078633ca29dc53b0a7e18326fac07d030537ce260864a9be30c9c192860c842701e412a821280db0e0c29b806d1b1336240fe4def9a6a0d2a6f6c3d706dd1cb6396870d090d0c26184864a9bbf03546ef4dbb80660e1c1db80691b76022a6f5c5110a4d37a6132828a8bd717ac2f4864a9bcf02dc2054ddf8096377a6f2c0150125378e02480929bc30b9405c4ddf847a02526eec5d50ba6376e28b858a9bb30c5c1ac4dd78b8602e26eac0530695374e0dc808b0cfa1aca157c2af0c19365e288858a9a73361c07e4d2f8b4a162a695c3d706d933e618d834a8d630bcc35848f184e21752351c1230d46053246dc31b06e91dce1f2831b06dd1dbe20185f48edb166438f476b9a720d723b4c0d301291d9e06b80948ec7190c36d82f68ebf09c41774759894e1c7a3a8c7650e3a13aa3a7c0e1081519d633a806683ff) (ReplayFast.packedGroup 6 0x329c660803703aa094c35c400380c201946408063196a332412c8dd1000619c467286bd05963af466043fb8716015212cc065049a09641298cc7059632ea1f7c29301f2018402f8146803f007c0c5806100ca063c64184f31909007e1bb80b1013e007c20541b984b6094c661401f8372007a1dac4f918dd06e602a8293018a00d405fc6750d69007e2728055018a06e40568163003e01941498055011630240b084b702d20ddc6ce8c3307123192045c163013e379202ac06500be0a4c1bb8061185e3014073808b028630440c581230d321ad402a83b5188e13e41fd80bf07dd0fee27c84e500be01940308c05031606e40b483ef98de2fb21dac4e500be01940308c050316039c09186990d6a027c00a80cd0a9a06e202ac05f00ca01846028293185e022c0a18c110316039c09186990d6a0ddc3138c47019a09ec0dc816302d201545f6427b89d203aa02ac0cd00be01940308c050316039c091869d0d9e34f40318c19013e015400a809104460ed4612827b046a0fe41f78c290f02093404d43b580be01940308c050316039c09186970d6e018c60c82531d7909ee04f80150122088c031806500be306411a8c29049a032c13d408b87f611d404583b48a9b058c0b4809317d913f60b48dd2876b0ddc011801506963d52045c3fb09ca017c0328061180a0a4c1bb80b10046005427f8c11031613e427e847508fe2fdc1a5854d18762fb401f8c6b105a05a405f85270372144435983ab0cfa31141da808a97ef1f742b187d887f70ddc058809f0816017c0328c47185e050c6088f4f00ca017c22180b1015a1384624429380ca017c14983fb1e8a2fdc0a08bf89e8b0fec149806500be3d127aac06500be30fe61f8c3b070a311a5fbc05f06f605045fb4f459eb230ba637c4fd0162027c2a6840c98db0194031862f0a9531ae1bb80b1013e10342d5882c9807018402f8c0306f2301a61fc37f187d20b61bb882c97f7018402f837b18052fd627e84f90c950fee1c4838305260194669814118d90a4e1fd8bf507060a4a5f8c47508150a4e02f8377004600541a5843f0162027c0308bf11e8a11145fd840b05261f025fac06518d62fd4637806500be0e2c5fc4bf582822fd2635c377190a13e46354bf586ee008c00a8bf5069531ae6198d9c97eb017c032843f17ea0e0c6354f518c3618e27a7c4e90f8d337622287c0986702c404f8f51081921ae1bb80b1013e10322a6c0150ece119e2d6864a87f7119c1fd805f19ba15342798141186515361fd846719ba15341bb805f10d60de40a084751e9e30b2435ccdd00be3d5c1fd482d905a210c199886a8a9b33742a683fa9dff129477f4cdd88ce0fec7af837d070e0cbc0328f5509e633727aac0651ea93d7e23383fb06ee01947af84f3028211d47a7888119ad3d7e032838319bb050466e4f5986f630b27aac1411ea931c631982b88a9b019402f8141185d119e2a687c687f7019402f846717f20fec1c58c6e91371bec21d43fb8a9a119c0328c71016202b427986251152156c2b0889f11360fec27044678706119a5fec023002a2fce23a834a88cf2ff45f984670c492fce5fe805f00c62fcc2a68469115214dc2b0889f07f6226a5fec05f17fa3d642798f4517f53d6602f8f4717f915361bb80b1013e017c27280eb0a9a3d642058bfa9eb313947ac4c3f86f630fa7aec50f0a513d662a68c851eb13d6e3d181b510553d6602f80eb1eaf05046184c5384b2000a2a6c54d0282314a2a6c38301d60ddc058809f00ca3d5a2a4c54d0c0e15227abc40b18dd1a9601986a49eab336c79dc37d19ad314e07583770706314a642c3770c4d314e032862719b503ae032805f06fe03ac61bc38b185d30266048c8502ce3162604c16902ca314a1fdc62f1e750fb630b864c81d70e2c1bf805f00ca31247aa83ed07f602c4056814102862fe460880eb08861382075c05f00ca0184602818b01ce018c60c80b1015a364c1298259184a30dc26f8485059603ac6044f5580be019405880ad00f601dc6228c091ea7124c26f4f51804600542d5834c9e9f008c00a834a8eff364c231877e9e9b22046174f4580ca017c1bf8bf89c7b1bec38c8d61895613b2341cd610875001600880050d052196032806100be0dfc602482580ca017c1bf8c108c4b18944128865016202b423784e0904b209405880af015a0b247a282ef09023d3c40982dd08de13846684caf8356051a412c2c70cb6189431e8629104a21947a68caf1c793d3e2408800995f018c29b8cae9e9b120441d4f4b8b56149a7a4c28506253d1e05880ad09c137f62518d9a91030e041c38cd290cb019402f837f0716312241ac62d057e200a412c0b1015a18ac270480f8a9637f42a646278162027c2054625859211bc23c84811e8a22043138625101d189e4408f45015a02c423784e108f212040578e3d106a0bbc66888251e8e189c1ab88649e8f0b74409482585ba2092440c0b1015e019403186290c7a152c2a686571bf920d605680b108de138471e847909023c5c31488350cb60c3c09e8d6490cb21ec4408863095613ac38b8d070a66193241ac0ad0162138416d88351e8e0d5c432887a9e8f219444f483590ca20d271ec06519b9219630a86090ca21dec38e84eb094212ac25184af10ca38f43c84f4580c6018431682b69e870bd47a0c6db0ef9))) (q (ReplayFast.packedGroup 6 0x1262219c433086933861ea83aa9877165461d4cc9899638f435a4cc78c5e1512661c4cb1e19330619483aa997b0c8c1ee83aa997705841694cb585da0b32653c55b1391121e2688486994b1c9435c4ca18c4213446cd4c939d3a13aa647c0b505dd32262658b88990b15742af8b229907185c707484180062102409c003102532060da8bfd85ba2ff241ec003107931fe30d8f02975b16e45d64c77885200c2637c5931c1931ae31182dd0c9d06f60de80b898cf1c0439446958d2a17e42fd85771e62123234ac74d1cca1c2434a4c6586560c7429341e183c2076c2944c538c2e384c6154c4f856a06860d080f302c13136070841098930f842e94c4198822eea623c149059d30ce2878c32988334646154c3b8a1a3992619c6290a892f0e2da85b9178530ae20c8f1e985300c4613c42b0c19307620c8e091aae10d25c9c4d11725305e32385f498271c2438b4c118cba140a607ce4908751dc63b886388af314342dc85789817076c2964c099b3e3a746b04c079e661ad2601c7330ef2193a5fecdb31a012fee6848d0097f316dc76c4bf78b32190a5f9c59117a92fbe72d85911c5d2fb637d8d83086a18042bb4b1b84d60642417c003105d2296308886a82d706d40b5489f84d617ba1c8c3910a9121ae2c9886a90f71cc472d486b8a123992432c6171e0520e65ee859917a520b613585d2904b12d479242138326084a13dc3e104f51fde3108ea28f03168c75846718b2619c2044c5a901111cd62da87348eff1644754476f84c63b5a247c41b091d1b3e2518e4c8d87166c70d46c18cba1dba061c0c31b75003e065800e89df128c277467f897219fa113c1a5044d1af632f8f488d73164c76646b785ba35aa35ac4ab1d411ace25d8ece8d4316ac711469d8b4e3962068c10f1b6d010602080d08d2f15fc6a8468f8d1e1a5c04a4699875a0eac210831d08811a5e00d801d044202dc1d540058a72001234ac60109191a3e05180a5044200bc1d5468d87ea13aa345c68b0fe6169c3fb468b8b5e16a4455467f82ae0df233ec1d9040d11ee23d847310720cdc418422d9a2208b2105c1d9041519d628885a70a5107f606b8096800b00140fe4671866e3b32313c6270ce2166c2cc8b4e8ce3189c5e8859f16b1189e2c885950b262d421f7c55f07dd1746319863106e1173e2db85b516351536318850f0a8913f64c0855712f510f616982331a850fee4bc83ef8ac6273a1e7c337066a25ba1dac1db03f10df621084988613183469a83078a3600c2149c31b1a5509ee2c083aa849b077c6a7422787be3d4a100c65703ab0b2431e41a7851616b41484165897e053632e84668247069c17740eb8b9e02dc2e840898436090200fc5391e6d000e001838300be007c0308089190a2194603408980060e0c044801f00062fd41bb8c3317f502261bb8003003e2ff40308c0306fa0e0463f403b894a106421a40378c9a342431c401f80060a4c0448165006e007c1bf803a81233b04278403b86ee02441bb814301ce018c02f8c4d183a304c1e48319031600ec091869f0dd214dc100403b80be110c2228c4f17fa3d1a00fc03702ca02240a1829301ce000c07c83770162027c031805f00460054048834b07520eac218843d08ea118c0758c1d1826062c00f8c2b007609340658bef012605fc2498c4f079e11143bf401f802a0ddc01b8023069a02c41d5834b08ea118c07585110b4e10f40488165011202bc02f8309003e2fbc6da852881d7000c0a6884f108e1114075414d80ca018c0a6401f802a0ddc01b802301620eac1a5846308ea10c41d4809102ca02240a1800305260194031805f0076007c0a6c3f107e621ec4528357113e03f62e08548807700ec24280e71826062c0b480fd0d1a1a543508055029a313c2498c0a803f0a4c01d81650112050c06188250316007c27e403782ca0224149800306ee02c404f81d5044e102c0a1803704f6039c2798475060e31ac5fa43078316018c02f8c17184e310412680cb088a0f3c6c9427b80be0dec607403784f60ddc058809f006d09ee03a805f06f62faa12cc2cb0621089e0b28f54842308443618ee283ab05947aa83770162027c0ea85eb10d50246058809f0046005404841d589f2102a0cac6fb086902260b2805f000602241bf8c3082cb0e0c001409197e6102a045c3070c9502261f783770162027c345406799c633842b78cbc80ab065c222812280070154032806700060ddc058809f07161a2c66d40678286000a01ac389071633ba001c055052601940018c9700ce324c01a806506ee02c404f838b194a00de1da840a806b019401a8c59017a022c048867f0112088c057809f006d02460328c59017a00d433a408b80ca316405e806118ee018c64680351812022c650819518a5022e057809f00ca0bfc1658c8f1b8a018c0328c8d03ae094c05e82110cea1b02033c29300ca01840018c7701ce018c64680551ba2093433886bd0d2a37ec65080670116316460482cb044e323a045c29300aa000c045806780ca018463b80e700c61a3c646400387f6000a00fc4e504f5000e001801f00aa0a4c03080651902039c062803506ee008c00a838919de019c1a58673086234e201bc2c50515000e00f80550526031404f806500c6018400a816302d205941fd8cb51902319c644818b0122088c0018d7d046a) (q (ReplayFast.packedGroup 6 0x28ec5c78ffb1b5e10a475c8a848e8f2cec7c48ae30e8e29342b18559176d293652682d515952b8e5718a03153a2c2c7cf82d51ffd2a6620c8f890c261324778870d0e221c2c37e87650e322a64801c435070a13aa54cd003073e2a6416a89fea0071cd46298b2496273e245888a9f15ca28145898f7d85aa2fba4fdc9fb1ef9400615f82989fff16d413b866c9ffb1c242444d1b85aa346a7fdc34b1a3a14aa7f7c1171f8707dc14e4e4f9c9e35226b1c33107e2358c01d4f8f8e1a1bf401d4dfb8c42132c6fd4a4d94760e7c5264f7d9f6e2dba5dac04d03052db67e18f731a86006c017834b0a552cf62da8c6a8e8f3e2459d874d0e621c7c3a38b6d167a3fbc7cf8f7d176a28dc2da8f8e9efb3abc51d855914052db67c487650e221c7c3ba8f9309923bc41cf8ecd165d0a9e12682a7059929ce5b68ab71efa29ca743c2d31d0e0b3a7fcc3450a551d163a387451b06341c72d8ead0bf919362da86230c99362e38f8d8a9fef0f7c1d54c0b85a60b3c1348c0a9feb0cc46a44ff3898a1aca7f8c5ab1f9d3f566c982e11faa3a9a752c26f040d310676087650e3a2f245ad8c4109923a927f7c9f31d5e2b1a59eca111d5e2cf27f6c1db1f513fae287852a998f0d946634fe98b563d72757cee70b7214347574fd18b5614ba59dcb3b1fa13f9e20c839f06620fc421a83b90de61bfa7f2c61d1fc13f8e1988ec09fc3392401d4d4b9a9618e27efcfdf0b4616545134fdf9662165c5074fdd883234323b4c17f0ed2060a638c12f18e13f6e1cf8c1c9fb310646874c0b981608847ebc01b005e0d2a7eac1e102ee3ea41884fd19fa23f4e25684a316513f4659584a716d13f3e7e18d430a513f362878eb69e873d0c2ca859714213bc620c8ef09f973f2c2ca859714253f2e5a485a314813f264ce855b12e13eb628a85131f593f1e59f833116113f1616a8ec094e3187430c8a709f8714547b940418082051a7e0c3df09c13efe20b8e1a9f7b12ac21d4c1d894a30727dacfb51f593eee1b685489f6301fc0138f729f573ec41a3833f0982046c14c829d03de050c7d54fb98c1e3c0a609c4a309d6304c2454fb18982046c14c84411bea0a74211842503ee3ec267ac39f19e93ede1cf8f929f6b02bc1104fb3833a05fa7d8cd1d0286027c04a81849f5f01fc04082d09f5b00c40a98f729f5737d40c2817f1dd6054c04f80309beb01fc6fa4fa984be088234bc2cd0d2e18327d3c74d0e12343a7d2c31d07553e8e2da83ec9f430e7c39a4f899f1216542cb859114313e7e1fa83f116153e761fa83f116413e6e28685b91d5e3b627c6cf8d0b2e16445294f999f3216542cb8a1a9f3329442d18b5a9927132c64983ec99eb0fc467a4f439472168c59f4d159e86193a300c5b5073e34542fe8571041e0b6c30082d10292343a5f7c39f094e2fbc333874d041e1ccc68382cd05b617f27cbc54b0a8e3e561f2836c9e6706a41674a4d89921cd450c8f3314993e4e251874d0e12199c39984c90d9e3c7c0a486010bfe15dc6cd8f69841e3da2243c41b090d3e46310864e8bfb16d42b885fd0c9d3e3e13b85de86570cac2934f8d97ba16745284f8b8956128c5b64f899f122d642d18a4e9f13166c2ce8a1697a32f442ae8563162d2f465e885611641291e7c4859d0b32291a7c4cbd10b42293a7c3c4c91b353e162d985ee82d712bc0b548d99246168446c4c89899232227c1c2dd1b3d098613085ee9f033e0425384a316993e065d584ad16853dfe54382dd15993df626486b69ef718c428d860c9ef32ecc2518bc09eef13442648b949ed7182c3048f6a9d473a8c07782d29eeb0b746cd4f7385a60b3c13482209ee32a242518a7e9edf0fc42754f6d8ac2256a7b5c2030a9d3da616d82d09ecf36ac31c4f65865e11027b1c5ab1e4d3d86317860c9ebf164c2cb88d69cf3164c73c4f5985d60b327abcf57121212b44904f57896a12bc5a644e785ba34045fe875309ce341c6b54f539ea612b425789029eab12d44614f53968a12d448e4f4f89921c343bb86cf1e9335d47a3c1491c853d1616e8d1e9e6f0b747734dd18b7237446c28ed89bcb16ac6f24c0b98160882799c5951e49069e2f681a703213c966e88d851d993b8e16a8bfc981714546054dfb8c9a37ec2754ed78b3e3b3e19b8e1a9d9b16e430f864c9d83106470d4ebd8c2e3ac616a8f029d530b543b24b3b894a12c42558b3a8be718cc2f9416782ce0ef2751c2d3196a058273cc59713ed3996201819099cb083c637472999ca1ca272cc4cb0c99393625886669b8337042fa4dc39b8617d271ec4cb1b3538be31882b69813132c6044e23892a183270dc6131cf1385e756864e9c1b0b6c1664dfb87d216cc2f64229866e165430987650c0a21ac37a8725077a08a433845f1865217c26f2c6570bd9374e7ae8549032215346bc4d618b2635826e8c50d0b7215c26e2c0e3051536ee3fc85ec9b6b100c2f64db3835630426cec7250ce1364e17082ce969f2d3c2d0859f142d2d3e52385a3169d35862cb85951429355e688822e9217021c3b286f5077923fe4808d5711fe12b44854d57895e12d45954901896212ac25989009aa3012c0494d4f922212d459a4d3d836a1d8a69cc2dd05ed346635786db036a0b5c16982cd02920b6c70b82f9010a09cc1214cef8b2a164c5a94ce58e0210ea671c42f02be) (ReplayFast.packedGroup 6 0x106c2688ec70ca12a764c484a713652a6e74f8650953329746c2865284530e7c1144a858cae1d26316874894ef03e46d84a47948e16442cb8593149129ce0a9807f02360c242204a6d98062976284857294b73b947b94a4d8976055c71f849d1e663f02520cb610c4238f2519c4ab09462daa516c6670a123be2510cdb90e22210a50fcac505aa28d24fdc2d51a3d22867048f310ae122667c78fdc87730e7c1dc48939b3a1812447c39f066e00ec60e86ff02921ccc67282d2910f0cdc7df487b866e3b02437cd61169d21a6384872090c30cbc7a5484f9d3628c2421c5971d51207674d8ac082f705ec404c1570fdb350c3e1c10f05391d1e68586388e8b186c70a4735816a102a112c4291a3905ee0bd8747044a3eac39a85ab0e8a3f3c434884f110e22840a486171c263f6239ac17b136605ec4e187fd02f63f2c7d587470e6a24ec30789651efa262239ac6171f962cec3078a431d622b4a0bdc747044a3eac59d817b0e6a1d144378a05111d1cd67c4873514721f0c3fe8ac88f87183c6d78a208e6b3e243078a05144e1ff455b82d50e3e1dd4519417b9f562cec3a38fef1f62089439a85ab0e8a3f3c010802302923ed416682db0f863d0c30b87ed0cbe38ec753817b10120a6468082ff0ea617bc68387f88fdb1fb43078ebd10391f0e2648a051aea210c3ba839f0e161b3a39acfab16761d1c7c4873510f6183c2da87c3143e2ca41fa866d0ffa2ac23e1c7c307ea261a3e1c6170aae324c7f78fb10f8626944db8fad1c92218243dca3b14061ff456547359f123eac59d8747140a1ff4264860f10f61cd47d1839f0eea283c55282d50e3d21ee4fd8b328e8f1d1c43d8d69179121ee3a38d691f562e147c5887b0ffa2b7243dc613177629447cc82d518811d1e3a3887b1ad22eaa43dc747044a3eac59d8f431ad22d0c51e8b71113221ec3a28bbc90f7184c2da83f50cda1ff456648618c5e183420a842b085210dc68e80f9053919b613b82d50cd920f638c87751bf520be13b89628e8f1d1c1128fcb1ad22d3445487451f562de43098a4517962fbc16a882b8ffa2b523a3c7470ffb0b146d04747844a3eac6b48747166a21dc1cf87350e8a2e1a3a3cd69099208943098419105e1d1c3a288611056346c3fe482f8c2635a47cc84c909461cd41cf883c8e8f10643098adf14a6346c5ae47459f623fbc7d685ab1fe23d2c29481531b79089611289b90e8a08947d589c3140a267a3a2c2251ad23eac5c28b2317762f2425584c9145908963a38225105e3eac4ba87450ac626ea417c2250e1b35a44de460188521832112c747044a3eac59d882f13323f2c30b8fef1f623eac20c8e0f0e1a1cdc3bb8f9b0c0216ac605814902a63f642448b4709a2293459b4601931218044e2482f8c2e3fbc7d88fab099228147ef887b0ac626842d58c0b029220bc31c8fad0eaa1d4c3ab870b1b06341c7a784891b723e6c1cf8415164e3d84597487b9f562814570839f0e6a3d3c57a87570cbe16ac3258fd51a0229721fcc0f91b5908963a38d691f562cec7cc83f9169a291458a8b790662184c1128bcb0e8b197c2d5864b1482302a112c39f07e616d45f787451e5e177c377822510f50fe67d583f9166a2bdc5b6814911250fe67cc8b6d02923bc4385871907f2197c2d5864b148305ec6d643f9899229047f384eb07f22d72520caef1f422c92519c0d114e528860688a8294273d1c7784a05899212ac30b8e0f0e1a1ddc7a48ef08e8f35a47f78fb11f562cec3a38fcb140a2de45108b7516d22acc595860f05aa0e7c5f7874d16ee1c2439885ab1d5e302c5b9814902a629342478b5e940b1d1c7e58fab167635a45098a0515a22d245888a4106623f12509c61314662b0c75e8baa940b3eac6b48b3b0e8e28143098fcb16da052452d8b4d15523af45094a5b873e0cc460e4a058c263f2c54f8ae5140a2c4c16a85ab0e9a302c38481491fb128b66b18b5a907b286c55782d50e9a341c35b80d114d51d1e7d58b3b1ad22db40a487471fbe28b441e84c91662289c5798ab7170a0fc416a860f0ea128b65b88ab1143e183c6d780d114d920f641e8893154a2cd45078a038c1e3af2449c4c9073e0fc4609483d95362b845008af7073e0b543078f928e8f3eac6b48b6d02a6052459d8fef1f62184c3a385ab1cc6224c41e8bbb1e862cfc5648b091f8e28e444783f11c9e36bc7d68b8d1e562a0a41ec419107a1be43848ef0907b3fbc7d88435065e149c41e8fac9127224c7a18fab1ad2184c59d8a03154e2d0c75e8a10940735a47d58b3b11263d0c5018fef16da054c3a385ab1cc6184c7d8833107e2393c52d8a4d1f9a2e4455e8a2d1b5e29da52dca5b159a156c5634a5b94b61d3468387311f3628dc5db8daf01a22a0252dc2d5146e156c51e4a038c262c345018ebd1539224e7d58d691fde2db40a9874702923ec420c85ab16761324778870d0e221c2c3ab86fd0ef61c6476690031cc6224c5778ae91a023f3452d4893873e224c52684829127314c58f474796da052459d874711262eec58485631771224e2648ef10e161c642758f9d16b62bac2b18b588e8f2cec5b6814915323e243098ae30e8e2d0c2b18b408e8f2cec3098f8916da052454c8ae31f620cc41f88e4f0e8e224c526856317212936287862f18da18342148ffa9127143c5de88931596)))) (q (q (ReplayFast.packedGroup 6 0x1a6438684a5096215745a0470d8e1a15744218b59149e21ec5dc48438c22210c4478ebd1431210e3088b411476210c16a8ad88e1b1c342ae8adb111e2ab234cc6990aba2dbc2538b328fdb0b7417a470d8aba2b2a34cc6990aba28a234cc6111d7a157455c424b866e1fb20bdc17b08d200f2114c6050dfa092a0bdc86f1ad21ff40bd880911521a64114861114b2223c3868a5094b3286c59c8aaf05aa29ba34cca590d3105ee3088b6714562aec16a8809115205ec5b8487b85aa21ea56cc70104952afe7fe874c956b1bec7894a6f894a05ea520c03d145f19745174a338c42188c53e4a2f897e192a511c2dd1a2e2fe2454c8a9094a129c59a48a996e212c45a14887898a36ca3f6c33515dd1c365c28add16b60b5476746999722221c5a142298832106c5b3417b89a21c3201ec22902f600f44df435d9e62343a01ec22902f600f41ae84a309562ebc34c8b7a86bb08a40bd803d06ba1a645d78d6917a6046c14e8d4302921d142318b968d33130421081570cfe12741ef811b0d310d760bd8d69045200f45e98b7b06ba05ec6b48229007a2f4c44b8b7a86bb28145d7403d8ffa0d7401e8463045205ec4548a32807b00f4231835c807b0d7401e822902f622a4511859701a21fb450f8ae89447288c5028a34943f18747dc48a982ae109c454435d81a20d723f6cae3143e0b545028a2286bb00f4114817b14820d743f686411ee2128c2738ac48fdb29041ae803d045205ec08d829d1a8605243f68a6f1cf2165c4f28a2f146a0b7454f4a6f95262e2455f8ad914f1290601e822902f6290432084ab156a139c5374a4182f608a401e8a410b2e288c5028897146929060bd8229007a183c5208ae315d2187431c8f031b5e1d4c50f86cb14452ba65378a0514fd2b8e55a8a051589290601e822902f6055c6a182cf053a0b6c07c8a4115c6225c5114a418c1e38dc5204ae3845205ec16a889715692a4e3078c7e8fdb287c3a28abf05aa28ba01ec2291ad205ec01e811b053a350c0ab8f791766052452585970fda0b5456c80d115252b6626486230d6e0b743ba8d9b0e1617ec6864ad18cbe354c189469989821a62563c4a71f4d270e317860d060f1464183470d88361d94650871105b6311c24442298e1a08a44e14ac19ef600c21aec42102ae22a4435422986ba185c11487550c7108a6114811b053a07946a181570292130438687230e161ae41978441082a26cc687898884531c344e187fd158212143868965133224ec16a84a504512b06386810f053a350c0ab89b294e709342a44a278c2e055c25d82cf05a60b6c1078a269153350c1678a5b14260aa414b482b80a60d3401781f886bb1c346b48bc9099a00f408d829d1a860d740ab8bab029207947c0882a8e43368c224435d82360a740f284c10a1222a420f8441065e014c1ae87211a0e1cc47cd8bc50c5e29ca415c03d0982046c6b48bc9148a13347bb8ac110550c263178308958710643aa87530e16341c7a484888ee3185c3b84a839b3e320c3bb4a278c721d543a98d831a0e31bc6ba839d098a126a509c1570d661374743486b88422932386c70d007a21ac3fe8a268e1b046c14c82c50e1a046c14e8d430292284c3a284c909460794260811b08c624dc4d685a115822582509c70d02360a746a181570c2203445098a3915922a0c2d082d509ce36ba509c593130e12b450989388e1b046c14c82c50e19288635c839f0e421c24245470d8e1a35a408d829d13b235a46a18149094618442318a2112892b0630882d510861814388872509121ae420a8f648e1b046c14e8d4302ae1c3252ccacd05aa28f2510c96d144226c2513c4ab112e281452c8a390b42289a52cc5930956225c5028939144f12ac44b8a050c1e3af44b14a138c1e258c6d7894e912f185c0ab82cf1a860b6c14e80f90c721d543a986fb1a0e10dc5618d7490d71ff44048a27007a03444af894b05ba24d416a8fd30c2e183c7c38996903b2fec35b472985de09c41368548807b00f46b4817b17821ca43f6c7fd15b11ca65bf861317a6292c2cb84ab05aa1c7c3a687750e623e6c5e7872917663edc5a9472982ae0b3c16d8d9f1736109c3178a5a807b35a44e387fd00791b2e26484ab1a0e1c245098d6a8cd710a428c8f60899f0cdc3948670807b35a426680d1007913362d0859314a100f65608d69103a00f451e89fd13d60b74266884e807b35a4560881d0956184401e8a59152a2a1c42187111de213360a487ec807b276440e84ab0c22058c56382cf059a052410786230cd60b5416e871f0c86199c4358d9b0f86213c3ba86cb0e4e01ec26784cd03ca225c635822f04561ae433885bd007919ae2558acd1de21c3c3998c6f073e2aba01ec0c1007a19aa563c81d0956184416d87c303ca350c0a4815105de09c41368623109e2b3416a86671dce366c3938bb709961ae42a48b91066a0d94586484f895613247788da71ad52076255815709760b3c1698d431d0e0b6c107829d1e6603e4359849b073a207442789d905aa2292560c7fd1ad22b045bc4ac3898a105471f4ac194562aec16a8a270c2220245b884a309921c7c3ba86b701a229d2114c9b304522622125c337112629dc21d421183ae092c1084abd8aa62702449c6111125289e2d08593144d21a643486b8956f0cdc19a8aec9567319c3384a9f8c42) (q (ReplayFast.packedGroup 6 0xe61c3803900d12dce2758e9d0ca12dc62588ff496df01441a54b6d81c2363a5b4c1b5095e13b25b0cdc30bd92d7e5af8bdd0b362d6a5afc5910b2a2d725acc4c91ad52d3e05980b50ba52d2609882b6967f12ac7274b3b8c1203da095c0310202054c215812a9657144c19f8526965314bc294851306952c8e2528ec0961b07347004b09883210e256dc6310a9502ee51e80ba952712b45494a298a2a07b429448998062054c167412b825603da300c6330c011d46265875090830b3c0ce8e868fc707645434309883e0c2205dc0bb0b5628ba05dca290ffa02ec44c811b030a1f8c05d811b1bea204c44c81851c5a050c5854813867e108c22047e38356204c3f1884100060b545fe80d1100129be2e0858694b318bc6134a29807a28a43fe80bb1fde16ac2888a590a4d299603f808105a52966532834b063a0c7c44b8a59161a26044c989bd099229ba532ca6516f212b459a4a65895612c45a640918b460fc42568090945328a401e4a6381062ca2514c0bb113216ac28885270a5207dc5148d970d3a020413585b30b861d1c16d834b059e008c0a880b9148f043c6b94a298a2239ea4f0c153020e060a403c3d909c11fd62a48a0f1a6d1cd60aa8a468ddb109c79546cb941e3eea350c0b71655194e12f82650b0d05de73d869c817702ec0bb87fd145113a6050873487973cd456d40bb81a2191c05d84bf007a13a426084bb0ffa0f2a274c5ab0fe90f2e28885ab0bde149c2d9832f079613a453189e10ca513a67208fc90eaa1d4c37d8d07007631ac4a743cb94b22c8c01b43c5816636320cccf351bd102ee3fe80bb04c62c2414540bb8ffa12ec25084bf007a1a8426082cd0102076c12f828b013e029459d80d1059e054c0188d25062a0b3412f828b01c602ec288856d04e616ac59f869d0b66170473185270c1a0cbc18d86150796066452c8a63128a0b5468a419980f63f2431c80370eaa1d4c1e286fb1a0e00ec32783a11646066437682dd100d0f2e16781490d96298c1e58ce919d613a465146cb8c1e3f2431c8037183a1d4c683864f0d962994591480785be201c33b4b3f8a2216ac73d4a6585ba3af42d18a64967714442d58b3780a6149a598c5ab0a512cae052828a87972de45d583cb18392ca618e803091331ff444c43cb96f22d341988b14878b0f2c1e24b278bde10045664b1386520ea2586ca4505aa2c4a514cb0d059d226644c8a28844b08947954a298b5628bc2938a290a2200f2589cb3b169a2c545bc8bab0b463f8a531ca5916763dfc16e8a8f0992298a586c19d01a23a1a112caad04492c26068888e945328e4047808d0b5628bc7b1807d0a4e14bc2898515046e08f41698153145104be0978a871cce2ba61368208959b09c42eb4a3d83e61f0a514cd3b0062102c0578acc9133226419f84c10b5628bc026807d147a00f47758511013e02840528ae90752162c10f811b1c5a347467f8a2895d313040ab842109323a1c79684e0947b22640f98e2c9453054c07b813702fd22662d58a2f1cfa22647ae8a29046e00f42e0869c945316ac7ae8e7d145e01346cb803d011a07b411e834b1cc62c4c75c8a28913339f42d58a2f164e00f4288858b0a522c3432388991b41278e4b88e9b12ed2266026829506963bb473e803d0d3a16cc026832f063e1da444b814905962ba444c8aab13c231ac59149e18eea1ddc37d87571c822c2244cc0371346271c44c89bc8d9728f4720875313c20b744fa89f10d9627ca4f0c9e313be28144f04b27809a0d2c2d585131cd12b6e2fa8adb0bdd2c8e4b284c912c52c3656e8b0c96172c2c68e4b138322102c05b83d70a9215341034b0d8bea37046df4b0b820e0a62584c9bd0076268a576c37f186d2ba6638848295c7041c01848658c1e219256ec04d0ecd28f652284c914792b6e1ed840a95b30f642054acd8bae0642565c0030f652aee13782088e8f185c3a340378c2e00da55cc4ad07e213c20a7c14f02f92ab63198c269557253c264895094b32cec52c8ad48ca7194c76c8bb709922f12543c6331aed116e22d848294b3296453acacd09922b52531ca8714d629d45318d63151d28ce30b8a32954718a42a541c5833e13820dec1c5037929be6b189a289fb13f44bf4a59955e2b3455d8d631545293e0468180948f10bc24c4a39843639cc51c4a3b9b4e122a51cc5110b52086c2c3858b07c20ea418e81f30a5928a616982cd02a21d7a513c2e31bc1285e25f8e0a850702341418242941f18bc2a34a019c3e0b323f1c0030fc5225e0ab849c90d321a4687488f81460284177488786360dc243dc401080e2152404c5090ae11a662538a9e845315842ae897e82f705ec23a803c82f71ff40bd8229133e2d3c34c8a170c2e0cdc25888971fc228e234cc6990c220b5443d861710120b5459f84b110c921ee44b84b1131d1a665558617066e12c444b8fe1159108a60bd82290d31210e30b87751b7508a64218a27045224e444789328453164c30882d504521294432422985aa261c2c98611096208a2421ca2712c6223c4ae46998d3205ec2848593007a12fc4af8a27132e210c5078617073e18e43aa87530eba360c68386db0ac231bc2b88a01041e16cc20182cd03220b6c1398d75110e0bea421c843094e260a421c2d50b2618444324809894a3c0a386c6310a8d1a66523817b1012) (ReplayFast.packedGroup 6 0x1d6c37d87030e3a3a846a48449083a13ac01f818b01f6033434881b6a00b01bc04680e49e8306d47a050039dda0b32035c50f1e721514137806a9fff080c0f14d4d8c26391a2efc64f1a9a177a7fec3db1da93e1e16c86049e831adc7a08ca297b312c45bd46a58cbe3e1a29cc53917b616e45ee45398b6a16dc5ec405780ea015c05e86a488230f6c20841ff87a214e40ff4ffb857a33a408882989a230b6404384b51a2208c27fcc5a31ccd09ae2c5858504d61752245c4a709153fd62878f609fe3055c7b94fe783be0b34169826d03460bba7f1c2bf052d15c6163829686bb0e7c1ae85708a5b169c2964fe183ca36a27eac7e318d93f4e099830a9f9f077c6bd82cc9f971df43284b3399e234ba55bcab715ea0ccc5994f6f895a3dba7e3c65f1d093a6632d8e989f7f0b6416b89f49d03184c7404ee99f7e3ba44c54fc59be20db2774cee91f7e0cc44bc4fc1822e041c1834fbf879e3ba27ddc5b514513ede06d8dad1b213ed61ea83a89d730604024817e98ef013c025818281e303c463b47618ec22b341664ac19d722b02133ce3104cd3ec60778160833703bc0cd81609f5b37c41b84fab885e10b468e4fa78cba3a127d2c3e10d4527264e485510ab225e24e4c97b0abe272276dc1571e7e3b6c0c04fa3805600640fc4baf8b52086c1224a2d8b2628b25d6cbad175d389e32f85ad1c4d375e2e28dd69f3f143c7fc4d1b9a3631b276ec2bd1db93e760f88f99822e0a727c9c2bd052d0da628c83690a893e4615e8a869f1f0d9479c4f8b8a1e08947f44ccd8c8a0c325d4c5db0bba33325c5cb8b09962ea27c3c2850619122e1cf877f09150c862d2869d064216122a1c0630a8534c60718d309f03041c737490b85b2168c4854d5785b2168c04384b51aad3dfe0a982d3046e05f26bfc0cb1afd3df63048a4c9ef70b6c3a34f79843629727b8c417066e12c421a41a5834a3f027b5c019020e1da279ec5a90436162a08ec1f1023a0a7276ac2711da93ace3238184900f03ac2ea83e10b1513ce27988069b23097c79e4add83be35e4122454383b22b7200fcd910dc2007c0088eb28a5b1444296426581c6099229ec53d0a8618326c7cf6b1ef509961328d8e9bb30de46ec44118bce1042005c25b00150dd61f283749ecf145c3064ebb831a093c1794d8980f209543424add9a6a3aea035c3e70ba5002e29a806b0002002c6c4423d847a2b727b2c4ad0b460b54791445188a211343064f49862e3aca7a3c0e7070d3d0e00d809280d7096c0354f33824e03da797c15d059d324e2e08c929e270b4c0d182cc9b9b12ac25788bc89bf137c6e680b89e0b168c1174f038b4a194c2e285ee9e03069427048d185aa0b5c468404781b6011c0384ef99cf60d22775c4b3096a2cba563c595158d3b9620f8f6085370af414d4ed981060204697488b8b56214e32e8e94909b222c42984a31099222e25384ad11153b3e25b864a9d9b341c7c84ec98b3a3b221dfc087077d00d61c180349d8f2fd42fa448988361222760c53718953af605580a9010602047824c15982a15bc6104eb1884e127a6fdc50f1bf53abe2d683529d53165425a871e846b08d413182d3034602e274fc03102be0b3a12cc25904853a76288802d04362dd46cb82d307c2057c1d44e898102020c6cb4e7d8436022412280d5012539e62c88fb89cd30a5c14c804f1c29399e16c84af0e3d049607381249c9f0f542064039819200e271ec4050be938a62e485ee9c47145c2c34e158436087c0fc4e138a321832701cd7b052d37ee0ef854e9beb085c1694de18b5e370e0f98f5c9b7f16bc2944c05955a00c20d2c1a51e652c4e2138b1280b3015c02c805d180936f626483ec8e43188439086509b7712dc25f81608ecf012c3b34db388363c026d7c5b50ae5368e71182d29b3b0f9c5104a5d8a2e2972667c4c1088132ae2e08e028bfb333c29b8caa800b0f4400245f78b2217dc39985710bfa17e468b45f78ef2199c2fb864e9b1b0f5c1b94d7798d63d047684d758c2612cc38f4d739ad6273c4ed855113a935ae6b589cd0aae27226b5c5530aba274a14ac2950625288613885d2871b129c510434d890a0582190c32106990a4e1c682929ac70c641e4835a94bf187430d8a5e9ac30f547d24d39803200b41a642a5995a0a9466742678b5e149a0efc1df04ce081a191c3dd06460dd2692c6bf1a370aec686c04f05310df62d3837c84fb289c166827d0619342e2598fb899d333a40184ceb8a320da42a547e3857a1f8c6204ce982060a62672c4bb06a5328e16b8d389927145c2a34c8383860ba41854c7185760a62636c2bb052d319e0298a6298830af40974a2d8c2228b261bc5ad1c752dee5bd8e40984f166c4c74c1d8b2216544c84c1397a6302e2cf8b5a9807087410a803c86fb14442c340c789720df2034c0c700d12fee28b8b7497df3a242764bcf978a0ae220ec0e7083a11225e4c39d0b092f1616d8770978312ac25787908d1b12b43464bb988ce00f25dbc5b3006d20ce00184cb10652eae1a08f4a972f12ac7b34b9185b638825c7c5ad0cbe0a142f74b7b8eaa1bec6a44b778c620ae2551c50f00ca018c5514b758b5238a2537c5ab06823c9a0b5c2d702d529762d28a6e9013164c40448978976225a514c59314b91b0e25686c28e6b12ec39a46698b5e28a21c3c0590cd1))) (q (ReplayFast.packedGroup 6 0xc79447b3800621523b7c0030edd1ebe0018dc68397000c0e546eb80061baa3d5c0031aa51d2e001874a8f4b000c68e40b9800602e2018c00300611e8e0018cfe8f2b000c6814783815a2dd2263c4c71b551c3630d8e0e8d8f234447282d913d91a362cf859315d5189625984b111e913d670d85ff1f7113ae2d085931411104e2a9897a86a3087c166409981323c6c024844084970124025829c8463046c27a40af95ee092c58c40ad800633c204fc277126101967ce80031ce638fc10b901a807f000c08b8ae2804719746da402184061c32001c00308fe120423780030c4a20cc3e34015882e3532001c7dd0046000c057809f058a00fc565847d08ee11b43e38bc10f761f043c184170c3600540108e5f051d0086001802304e60a143d287b7052e0b642d1808703ca08c470786c6802b000c162803f0f06183c011801500421f342ae87d9050a1e940fc82d90b4239b407c8e4680bf0b143308f0880472b2c00182c500461f7405687c707d200fc23b8dcd08da1f0430d8413099613aa011cacb08fa000c1628acb08da1f04565805f065e1f1c001803f08ee37343dd8d490df61c6401187b700ca1f64265868c80cb197c73f4023804600541a8405f9596019402f839a8f231d5433dc6fb1b4a1ad2339c6610cf519be09e863d82860a622fec4af1a950c06742803c85f70c043254163896e3e9a07dc5b914d902c625c8e7080c312141d440398b52192a001c039057a000c3d9806108ee1eea031c1150539018603087c30161018623e80b1021e00e417d806104e6027c00a802100c607e42d58143012a3acc2fa83931bd600f2031c1630f561ebc032806303e61f342a980fb0fa50bee0b180610fb21ebc13b87a503e615743e6406180c202c43d582fb0fb913c616e8c0885f71ebc30e84f1035618e43ae86db05ba0bea278c61d0f5e043c23e846d0c721d7436d87ed0c3a1ebc31c87550df60b5427887eb1e7e211c43c8e6f00760cdc43f44f18c3a1ebc31c87531a0e3e0c3e3416380c21f7207dc549018716cc68440b18f5600e43d782c908fa1f1c3ee8d010eba1b6c0b4878280c30b2401cc0390f5e02c405687c701f6058c4318f510eb61c7401f8791036a030c5b4403f80c2017c01f8445827a0a620b1c46d159503ee23b8aca816300e456580b108ee21da01ccacb08fa368405887c70f5e00e407d8acb00c2017c3d18d331eb60b5c236814705ee221407c8c0681f7018c03082db05620b74408403980721f1c056c47d159500e63d78acb00c2017c2558039035606d42368147015a03e42fe403980721394565846d01a2200c30a80c3172d00e62728acb007211b431e8da1018701940308d3318ea337464b403980721ebc56581ab036a11b4056c06100be1e5401fc10f028d00e6255806100be3d4420b87550df610dc07c8caf082e12ac7a887550df610dc6a4803f01f21d6c38e844309ca02b404f806100be18f42788445007219cc6c3814703a6058c06180fb01ce03a4628817518e518f64028b96888b0194030805f1802111461744f589ea3cfa2fecf510cde3a82058c835090202bc05682ef0f5e000c058806500c6200441b82dd154617f2058c06500c602c40018801107e0b7432b863d0c5217f62fe883a8163176405880030aa220ea058c0b1015e01940318629101d385670a82cc990b07245274bdd843e0b4a5dac0511769201630d861d10092f4e0e7831297a326044e7855513a901c628a81d90a51010e021807087f72f445e98c8517b90fbe76e807084530fbc11483fb13990fbe4ed83ef13012c4e1ee8b131a6d409e09f8298a04b37ac70a4c5580ea01ec62a502395d20b32161c62d058517de2da85f6a04318443098b7e98b701e403a807b18b5407e2d686c0980b15744b546018c0230120a2c13f028a0a62161c2c305694076306901b885e10b40184ef18c163bc2801cae92005406616e82d70ec5405e4ed894504ee25b27aacf3d07c22dd276ac4ad1ea92e665df84cb1731372e10d8dca923f247c48384af169537266e48313039e3b52684cd011a1231aa7fec8cd0aa6231a47bc4b5096223da6a7cd4f096612c44844c59818a02f462c4e258b5e3ff43348f1c82d705ac2578e24a02b40545a985a3149540562d0859f143513362668a4b0b2e2f4a809c5a10b3e24ca808c59b0e99403e7e2854e81b30364343500d87c20ea27fecffd0a4d04c609880f69edb3db44b34ffd9c6207d42974d3d895e34f2778c0f7060d247e25684b5123d05a60da8ca2822735d438c861306620fc474084f102d23c8a082c105022600c272cc0e11ff937663108e589b5f16446d74db3894e36ca0bdc52102f5104607184109adb0f0c6ec43698c5e0da2675c2371ad9320e3178cea83370b04641417382e6066a6f5c5a71bd532ae2d28caa98ff184c63f4a6d8b2629b254cc5931531224e2cf88928cdb167433644e78c82139a267c4b1099d38d62568e349ba712947784ca78b56374a582c561194d2be657c84cb160935c60278d709d7f068c75f41ff84b607fa7a4c37b1e91402e30482b6a0130ffc2d585c706c6374a7a6cf4d19b521863038fac886b1054305886108692ee625d8bb8a00f132c5b94df38b5a37ca71ec65f051216ac71e4dab9b563d42348c62918663ce47ae826f0cf906de20b861b095618e45cb87550ea6) (q (ReplayFast.packedGroup 6 0x35441214d1d926222e46ab896e825f18dc0708c730b5604bc24142c198da31c408587a4855f156c66a83f1131904ce32f82db05fe3e143a3412d98e603840968d5f025216ac160865f14ca398c68d8c71100a04cc157830e825b0b0463681ef025a0b841584d0394ca14bc2948347100933fe5bd88be99e3181c5b44ce982521e9266ecb3f135532be35286bc90f707bc43b46a594ca2e3c713887b0d492da615b8caf05692ba62658b68825b2ba455d8ee102592a1e28a8104825f04bc0388a8699ab156c4e04caf80e22ba2639c0e10b563d8c7f48caf00a6143c3188a6518e6398c7e64ccd814a02d40e94caf88c62cbc0704c898a1e29941124c739656069e7cb8203034d2cbe7b18fe900a616ac5328e631a8e20da54dc2d505ae235a482c4171dad1e4625889048e430cc42d18e1a8d1b12ac2568b2e8827105c26584ab0e423a6c54d80f9023e32ba070c0e1033611f406880e10d1a26fc20989670336231425781b508da26fc6088dab13511a3606880e10d1a1e44209855312d218dc7fe82d710c9304660889bf099626a2608cabd09960b9a5dbc02f003a07e23c8c5530b3e2632209c79105c2104a5bbc5ed0c92125a596c4b516592c162a98abd18ba26da209c2c10cbe1a94209468d8aa62af4256898c88270aec6368c71061e3494174c13305610b9e2a989aa83372c142098b0512f104b632f8ccd0bdd03863468791025a0b0453280e107b6179c2e4819b10021f02070c12d0f222e3c160868d16ee0b9c17480e10a92349463640e194ca0f5c07080b896ef1e440968b8f0c622dda346c791025a0b045db82e705d22f4c2e38e271a3631b435f868c97a7197c53287ab17a602e25dbc631025a1e447138b77857631b469282b295cf0a242fa4ae38c16125a56dc4a50962261a2a2c4ab096226222a1c5a50b8217b20fdc03d1975069e3d18eb6825b1e440d3812d05b607ec3c881a7025a0b6c5ba868c83f72b8c5ba82030c622b6c2a2412d857a18c453281fb056604b4102870115c605142a14ae384060d845714543825229941cd8543026a0a6a380c3ff080a02e220ec4ab0996183c3a687651b363c3468387030e02063420e8dd88dcb06f405c87af2009107675084171a921074223844902421b947a4442985d60bb405c41a791f210a40d3863709052b8e53288768d1b18c453285490a8e37c428d8876834f18c415e81a70b660a6409a8f7b0569069e21482bd0f22197431881a718c2080c3464adb94ca146443b468d85320a5c2338d588a832b9c3468b168a772b8c2b08c89137d115e05c8dbb080e30420d3c5490a8e14647e28d2b016e02940d3442988c610a42628bb706d210a45328c730c62115c2a4442988d218dc5328cd50a76080c2a0845b085221da29dc5b30c6e1d1c16d8b7715b614ea66ac36914ca3e44639c20310ed319e01f818498c3197432484f90bd92b9e346859515cd317630b84a30992352a5e7c6490c8e17ba22bc4c508ae2f3a56dc60b08a62b6a29dc53b08b5313e442844096a3171c1b185488f231e4431b8c5c8f231e446038b510aba25ac4d782bd189e35744d04c4f882e157406888cb09660b5c76b89908f2331845a8855d138a26bc3c888f9134130161708c4f1b251e465a88c67180a0b043c84c67836a0af46d28cc88f23186c3c8863898c32d442ae80d1119506de26581b698bb11b41144c518b463442614c0f91b6d301e33082c103a23006170830e96a318dc114847d16a12f0625984a5122d2e5e1018ada96fb05240ab874517612d460688b50821304240184b758b661d1a5a8c9bf0c6e29945ba82291ad60af414b829917822b5c07c8925095e35745be8e3916a22da25bac8c5057a35ac532829705322f045ba8b969783013c31882e11b263a9c15a80ef03b606841838002972f259c16b829901f2357471b899a96eb166c4c54b6d91ca20da5a8c46d17312cce26580369633168c5a84b0b9b6e0af4583c74b052d2bf616e8f8316b206d457e8b070d6623ea57dc2d71ae903c60788f60942710a441f48f79d5a3a3a312c62511ed19fe7ce8e5d02a61e0a118c4210cfe08c45098a4c95f3055c72b806503523a1a572c4b71c152b8e57c84c909a22bea570c4c91bf92b460ef87f49597198478548f791ee2b82560c4b115cd2ad655a87748b97172c2e680b881c303843e043019be613041804aa39386350a47cc2bd1ab923d65508b1915fa281c30d82d51f71109621284b5095e2b92212c8f9095a23d21dbc441053a109421181f103d600c21d9c3b707660ec462e43b799aa0edc6304a638482091406a8290944f182c80749ed83463eca4e1c1611f623e8c14e400380064072472c003203523460018ef08c03000c300489980063722442c0031ae10416001810490ff000c712487b8006396243cc0031d7d21de0018ffa90c7000c599485580063e2a423c0031f55099e001826681e3000c078430780060c1a41fc003138520ee0018fc0906f000c56048358006375a419c0031b2920460018c6684cb000c1324235800608d2407c0031d3d20160018e3089bf000c26f4803800630a2400c00316d909f6001827c8fd7000c67447dd80062262095c003025506f600181bc8613000c18447d98006298a3e9c0031615089600182248f9b000c51347c7800621ea3e0c00315a11eee0018f1c8f6f) (ReplayFast.packedGroup 6 0x185c31b818f06d22bc45038b170b2e1a3447d87fd158223d2346c2d91a150da60c780c10c2e266c4d486390eaa1bec5b8898a831f03042b084eb02f6183c498897112e622e4259870d1f0d030606080210c6e2994188818f045229842d681331542390416e8d090ea61d743b885b31a0e1b6c26283690d620b5c34688fa8d6334242d98bfd0fda2bf41398b0f0cba17ba0c7c6370452158c060831104462994099822b0f961f3c4e58f6d05ba34243b885b30b7a0da40c782d7118a1a360878f9d053a07ac095418f9a021d7436d8d0907a62ff43f6818f1afd0c46010863714ca158411481331eda25c44a3897d05ba34042c987710eaa1d4c57d84c51a0e22e4032816512ea2d644bb422b8042254a099c5ad14ca2e3c7138caf050a197c2e481330622070c40041cd839a00f2060c22b018109261838546845718dc1148021049235ec1b58c831f460b6c3178a650d1a18946a18f6d034639043a382ef0eaa16cc1318547179e146c183804b0d8208aa346c2db0c6e08a453285610bfa1f2c4cd89cb0f9e24f42cb86251eda342468082d51dc63b2c3b885bb0b7a1d543ae8d75031e139c35886db04ea1fb2312c2c505ca1f340e787c084930b6c317802114ca0a74081810f02220c1c41f842704922dd42a3424983be0b4c0d18cba818318940f2863704520084532868d1eda0b3410781df19d6387c0ed8c830492172412f8bcf0d823904060822b0ea91b0601e81c718cd08ae4bc8971117213ac57d40c19c821d7436d87531a0e1d5436285610bfa1f2c4cd89cb0f9e24f468486b71da20b542cb8ecb045e08ac2dd818f1aea139c06086b08d1b299432f82c50ba60c346bc836a8c4b189414e436b8b8e0dac2a445d38cbe174c18646258c5e0084532810302220c1c6d48f6d059a077c2a385b31a1217f601089470ac2254a2e9c30f03861eaa295c13d02820c3a0c2c04b009e0612292c50f1e720c6c7cb40e181c2155c60e89d681c303845eb859516ad04b62568d171bb104a6472849681c316442cd8b5480d726bc5ec8990804304a403581fb08fa0082035c0e10c6200840948a65057a3e4c0f781f7025a191432485a71f9a0a643f583250a9a3ce4035826f0ba60c8409e8502883b260c25a88bc882712c445d4021828a008217fc99d1d3626aa010c129004207ec23b82fe881f10744b5440194ca14ac14e8513150d0bfe0708f93025200840fd82ff025200842098f9301c207dc0f781f3080207ec15082bd0fc6034430b829901f2040c678858f0a4a0b6c170840f0e86155c2da89c1133a1fdc4d54525826a0ac220ec55712d1104e29289d6881f0814307871f083a1dd42ab840f1382104c4d5441d938a268420e89ae8a4b155c4e8440f9332367c4ca440180423bb47c981d92045081610285570d1a2702102c9c5095626820fdc1fb0c6e13f20fdc5630ab6274a010c0e103f6008419e8a6510f63e4a010c14501c2143c295802103f629941cd836110f507ee0708de101c2143c318812914ca04b42d38f930802081405b80b51c3e07bc0fb887b000600b40fd42058c623f14102440181c232247c942058a9a3ce410285d2825b0384287863114ca3d742938d3510f5008607083210a1e04a45328409025a169c2078eb50a9a00841b0887686430f5c1ed854c834f3b7c6ad840e825b10242878a651eba149c19e887a82530384532812d025221fc0168b0a825303842d5812d064204a401186c10cba100c6e081a705163cd433a82ff85fe37aa190c0e10b562ae409642ff867a17f20d3c0e10b5604b468d8c7118da07bc0818cf0825b03842d58a65025a2cac0d382c18cd2041473741a78252197407085ab034e17b42d98dc10bea29940968b2b097a0b046aa8503098a00da104c019068e0bfc68141a7825218dc07080bb07d216ac0968b2b097a29940d38209065e149c3058515020a1102104c60f041222e44b7882512610bfe5958a650a4e182c3038c4e834f16ac5958a650c623d8c7f4850f00a611740d342b98c4a156c775429b8e3e3aa42cb8932825b04b407081f3025a03842d5812f8a5e2ca40288e6e825b18dc07080bb025219742d5860f165e0ae4097802d003a144c5948f4b1cf60794197812d0642365c69a820f1f4e301c7e4829b1cfe0fa41048d1c853719742f383c51b760b3c16d82a90532210c07c889a825b03842d581290cba2cbc0968e7f0bde10043b0412d81c204bc00e85ab165204a432e8b2f025a017c3508b61080e364416642098c1e156c49f88c7104a2632096c0e102522cbc2d5865d04c60b84096412f81c204bc1048b6f0a4a0a6a104c0e102522cbc097820914ca33a47e842b98c4a156c77588c6841316ac32e8515041214443038b6905720bfc5938e7e85ff197417f8263025b0a2c350840716c104a657480e1025204b258dc22104be2c6a678ca6519e104a62d58a65057a352c0fb81ef02523d2c19e87ea9a970af42948edd025133c63dd8c73900a149a55dc5c30d4509861ba85ec8413082455d826082532994678812910092ba6070812d0b562ae6793833d1fd217f6532887a832b39044328755032a3f7a157c1b5157104be2d58f4b1baa14a2096cc730c6e038405d812d025e185c2318639055e1d6c4ad871d117225cc5748976855f185c2ad8cd5055e26ac46384cb0bf904be15e812e9a67))))) (q (q (q (ReplayFast.packedGroup 6 0x3e6c4a041138226185c47f823101e321942a080f1131e168c4a0454191761654464453b95460a5a275cabd137d044e089830d88fa01aa14dc03f0539044e01e8112829f07bc3d2803f029d059e0c88d790a91044e0b3806b022611c40ca41138226059a0caced5131212bc45d418f896612c4481416780d60c342d58a6f1ec63fa4197834503de33c414d818f032a350c0af847d004213ac0b38e6089d70b5c16a88cf11aa234c21fc2dd1505059e38586fb0de218fc0358021087e0b647df893313e2059c7de443f91da10fc4734195861a063c0358f63068a16ac7f481ef19e20cbc5378d4302be065214dc30d00d63fa47b18345067a0b1427541958c1e21940ca8e411fbe106420b8755171a0a6c48944eb83de29943f5443f940a23ac21f81b711d110fe3178365084e296c0ae8729059a1a5c539430d861a13ac21f88b710ca149616a88b289d70c34386886f10c910fe7af88d8883b008445a430d80d6008420e82c50619107620e8da8861b197c14b830d1af60b941718b5117a510761408a651af2387c5a887ab08270b9416643ed804225221ebc02115560fb20b3c9f513f227cc1cf81670d9d0c263808190822710742598412818318bc7c7406b80d607ec0358637018201ac08988b9061213ac49882d912de12d44be83d70c1e19cc3ba860f087e1d32275c06b022625ea21fc7311f35044e0358309022618dc060430994ca066c15cc1f30cd236fc7e885131cde014408180308227156c0358113118e12d44c641138226156c03580211abe24fc4c6895512d2168c76541138ab601ac08982b90f22243a089c1130ab601ac3078fc9127e231c4c682310662168c4858b231c360e744db84171bf226aa089c55b00d63f2466a893f118e263411885a3022508c649f820985b2231a078c60f0c720a6c3aa40c18176066a048cd330481022e2558fb880d7008431b8a6500d603046f082290b5a214c08e80910982046c04583b7046234e4184853b0bfa20747b64091818201ac04886371bc208a42d688530bfa357c7b6854109d60b5c45c408b898218dc5328c370452143c2d78669041236fc59585270fba00c4045843f1efd0306035863714ca03c411480c10982046c716881303ee1e940a9876881830244346806b012203c4060802108c614943638a5f1f7110960f787a281e3024403580210c6e03c405d83d701821b1c0c7847514be18dc05d84251f710f5e1eb89ff0b2a28221ebc5970b462baa078c0f107ad1a3645c84b512dd19ce4b788b91d5225f21ebc09107ae00f406086c70bfa13ae3078f6d05ba25dc69e88b887af13ac5038597162d024604880f188ea01aa048c3d71bc203c40608f890ac600840488a43007a2b4c546891f1d95024607880c10ac6008401e891f1f121d0c307871f0eaa34044f48a5714d223840da809087af03c42b18561139903c603580f107ae139e25e814c87af03c46f080f10ac201ac53280c107ae07c40f587a304563db44df82dd15061dc44d484c5099220fc4da84b919c50f5e031806a806b00d461f431f95da30c41c18cda852703bc74340f180d60a4c44580f085270304078806b0b562cac2878fe900423b940f7829306da0c7c3e085c91c3d0d2e0ac8f32863f0db428786cb194e0934274872905990a4e05b85c70d42081c0c883d70a9103c60358475007a01ac23a80c10042158414980f111ae248c477891d1ebe139c76540f18ac203c454d831185b227da149c60f13ca295446f8a89153606d40488a6681e3158449e822b139623144df85970c3a3c52060cd5f00d703046f0806b12e201ac1498563134101ae149806b01e2256c29280211262251c4b784b11d9503c614980f1007a0b1425f8e550ce6098c14780d5148d03c6149806b0a4a183c1628da903ca24c445c80f112de34441398aca81e303046d481f703de0b14287863714ca0a64078848280d70a4c06080210ac6210c035831103de25ac4a189571d9612cc2528f731196055c4dd431180d60304149856310863fac1978fd706220c7c25884a51fe22d0218fc29d01f2392c21d43118e860c4427a406b8d1a158c14980c110f601ac0f789d71ee626440a4815706623f6c4dd406b8ac629947f5832f1a8e0d2c00e831f107e01aa43dc03d0d1b0a4c2b1831101820a4c2b1868d1087163c67e8f5c8d1b158c149868d1003232c16c89428d1b158c1498021143e255a1a5c34b16de013458645258a4a2c842cb8a0a8a4b16442ce8a08862312cc2588906852703046f080c106220a4c31b80bb117a185c31c87550e1a183c4cf8ea913050a4e0608311031e3d8c197863701760a4c320870d19fd0a4e01080c10622063c7f481ef1ec616ac400865d0d1a0a4c29285c90a7e387c3e0418f9fd207bc532818e9003299406086371fd207bc7b1832f01762404400818f9fd23d8c029850f0c5e063a400c6171c9213d46a489370b2e26b23e0c2cd1a86068c394470d85b20b5c49742938bde35e4149431181823fa47b18a650b56008432f81ef0d1a0c4414985c70d830b1431285d2852717b414985488d6302cc1728a008d1b35e47148206862318bc029850f14ca07bc0c7cd351005030631b80c1045104ce2d68241048605946a840c18182063c18881330b5a08ac7b689a905ba1dc454184d1137e26d41b4c65d1d9d0c46188818f8182) (q (ReplayFast.packedGroup 6 0xc4c11f87c100cd08fe5808e9b15e9019e32d831301d6019c2488e97047e16c2033c44f00ce2e642aa8ab706922e045cf8b5707662cfa227c44f1a620c7a1bcc88106f230b229dc299052e3ec433f853a901f03e46af8b85096635323e9c3f3066220923c8cd5f08de196c1628f1908fe0a6407c813d027e14ac18982db04c61b943d787910f83397c14780a501c60dcc18f47af95fe2bcc74d8b108f2b157c2ac8bcc8f230b1478c89c88e53105c7088d4c8dcb2f1c5d08e9b170519fe11c82d28ce730c41c48cd68c8b072c75c46419182129445e462797822dac254890c8c3b18bc7b18fe90a1e34d402981ef100517267c18a1c884b1f7421280308a8b3bec4264525873e0ef2275c2d31e263ec2267c4b70299131e2878ee4884b054c4f68e86883b165c73342c19dee16bc59582c0881f18dc11443d794ca19fa032cf1100c9066e0cd8bd086c71c542124361897639aa1aec07718a90c36307902085cf12bc68c427d89763b6a133c4b5121508d603e8234834f16541ae40cb81963aea0b3cfaf101d04ae2d48e7c800b096c00240f58962224a070c7d3052d022e3048a2680df16d453640378256038401b806b858a397a01bc0e1011600dc035826705b21ff41b1406b804201ac09584eb0a1e038401b8a6508fa1ff41628da9053207bc6a186b1020633c43dd803101ea3ec43228361065a0e8c0d3827d00de0e6a070c12b011600dc03581670b5e29946f081f3081e14bc16b834501c20d8a0b3c06b08fa059a133c9430aae24fa0b3c08b007a08c20a5c641181d04ae1868037025605040b3812b806e18dc6b9814b0256099c30e803700d610743e181e508ee268431c87550e4619c44c84267811600dc0d58d5f058a10744d082970532079407c84cf132106ae4b582d7119504ae0a58037177e022c320806b004229941338925021e00f47ce829d03d604ac4d78b7d05a633ac0c1817d097606ac2638bb084cf19040108a6505b20b5c5248ad70d1a357c16289a10532186468080f902061b943aa883f0df63a844d7414b8aba022c4df89cb02961ff4133896682570d94317812b0f2a384a0a5c55d0042299446282d905ae24f44b3868d1abe0b1414c899b0c3203e408186e50b6a20fc3fb89a881cb3bfc73b814b1ba5022e18685250116155c17380e5004225546f0803d0ce50b9e072808b02cf157411540e582ce039430e808b0aba00dc3138fb9137e12b44c540e588ea0392133c5b51a11059e072806b08be0d040458167061a299421281950b91039618680e5040b15144cc84ad130503960458167143d03863348f810f76099a045c0370282038418680370c4e271430e808b08c626bc54989908117271404589a081c3039430e830d00d6038423b8729061a00dc1028fb881cb0c3403580e508ee0f5a072c30d01ca0b9c30780e1006e0d8c18689c5095e1c7c3aa8d00884b046c7168ccf03ee10923a5c8af1c3a22b2394cde1007903d607a87a50dcb00bc192879481cb00dc0358471123e008422f80e51f72038601b80e11bc23e22339c30d05cd19be0f5829c85cf01ac236803705ce37847c488ff0b93183c30280210eae3d44680894c89d707dc7cf42e791fe00841eb855d13960b9c4a943d791fe00dc0a0861d07ae3ee220ec03713ad0f5e01b862686c7232c2ab88c685cf187473c41678b22309a0a0c02112ad039630d861d14f500de0358477006e03c403581670282049c0108e270f8616b451785fd14ca185c57c86390ea6341c07285b3032209fc1198207859a3c4c17740e59a1203920a0c0f1102601ac078812707fe101420183e902ce00dc532814105b613ac0108a6515f22c143a38c5d1759059e01b806b0042081c1ff85c706c6059c3e1420781e20b9c71380370b5a01ac5328a2f040e028c05086e485cf00dc3fe806b080a100c0788037040f00845328f9d0f8607ac0a082070e523a1c1b081530061081e0a88f13033a08dc7774141859e0b340a88c030171039601086731b7a2a042a98a7e806f01ac01b840501e20a1c05080a31c4e008417782cd028208dc037866f01c900de078806b006e049e53287c0806f03c403580370042049c1ff8e27016a02dc1778207103a0b32103c3ff1c4e16b430b86390ea6341c2fe901f0bea064427586470b660f845998d0905ce37fc1eb412787fe02dc2d685c716a206441038f4315b900de078806b14ca1f04078806b006e1ebc80f403781e2204c3c880370bfa0b9c2758c11150637346d582dd036a107201bc79101e201ac0108a65024e16cc2e480b90e96269c3a3803705b6134479789b28e971d1c01b8b3305b6132479789a4824f1ebc34685ad14ca024c121824703be085c10a854901720d84018874b024e05644688b3b0a8d1ebe4098a650f5e3c4c40ecd9102830a5c0a0829c90270b1465747c190fe07cc081829c8f2311b4035468d83e2044414e4619960e0a62173c2e7135117fe2028ae6831f063c34643ed80423ee42ff861d0c3229c41f68ed715211d0e5c584c917251b1e3dd8f4a8ce7008433940f181e201ac34bc47d007903c618680f08d1b2cb448646739516154c544431195360c4447745fd92ce15062a9896881e303c4292c47700d508c63868525116d044e0af8f7281e3185c31c87531a0e1d546c188ff01e218fc08982311f362322118c63f05b2) (ReplayFast.packedGroup 6 0x114418f4057858a00cc0818111052e29943178307107e073c0ec844d0a95009e019846f0cbe00cc14a82850512015c6368c711a3618cc0628def004e18cc6368fd510aa10f2013c02703f23d8c62040c58c66107c796810b03ba03140fc80ab0b56131c288840b16c1015e07880b5052a00cc1428a65058a0a5c14c804f00ae0f741f2836702061fac3d28d451386038c6ff4057858a0a541428d5f052e079402b8273063e075a078c2950512299416287cd0ba5015e14a865f058a015c181852b0531015e14a828908160f542088ad90bd209ac1f48033050a299432f82c5061e380c14b829906d6013c07c8d5f0206130c02b84271d6203140a48607053e0cbc17f828f01e225143c0899285ff22e44b7878112610a7e7a5819a852b0b1432f844506250a3e463855b11990a065b7829c84d717ac2044265817e2762033c06713b5095e28b81ce847f16942fa41cf94b2284c01840338ffa00ca0e1c4cb12ed062e5928aef07ea2c520bbc0bb069100ce6af803281c7192432f8bcf0bda0a04274852281b717046558ad114b9036621181050539017e02f85350a6e337a02fccad0a6632c201ac65f058a036a019c033058a0a5c02f82c501b2198424140339b5200d46d6810302220b1401985a501c6073c0e186a500ae20d40138e8903f1038e01a8dad02060444162865f0066169435e830f00ae170c0bb80e3010618920bbc0810c49038e6978d970a3e07e202bc05901020ed40568176806b36a401a82c5088900d65328033058a0a640278103015a00d402b8deb06361e9202bcd371cd216340718ed2806b015c1c4827303ca00d40f9818b03af22e44b8893112de184c628418b806a0b140f981d7063d00d602b8033058a0a640f2830d1cd20b3420982d31f620e242418273060a12dc1a4864b0b520bfc01a840f11fa2bbc6288a0c80af299401982c50532013c08180ad1e323a6402b82e3047e39a412985a903f200bc1b882c51e323a6417180570066299414c804f020602b411f847f05b603e40c5826484a7201c2c3423f83e6169c6f5828f06f60294135418b8692102401a413d80b234a4403851d1a7501662c38589010602b202bc2c70cb60c4a021c23705a500ce01982c500860a5c162865f01b1010e16282971b5a04f4019865f052a0b1435e810300ae11fc02180330cbe0a5402b82c50d7a0c3c02c804f18c217b428185ab035207e401387ab09b214ea021c5e30086350a071cf950a7e37c202cc5e917e9015e09a80330cbe0b1418782db01f2120c13280330cbe0a541628f191dc23c5c3038609050235f4144830f0d7a350407181a31f62015c18f8d371da60f8c5bb40579f62121403f80b907820fa42f386eb1b1a20cc02c823f065e2dbc18a8057031606e429a8ec08373270466e899c8317307c60c8c2117fe094c2998b9c80af095c1c181b9192e317c63d818b00ad095e62d838318f2323465b8cb3195231640c5856f0742095c340423f9e960a7c11f8ee9131e23244a0808717d50a7e774838319a5038e01982c50d7a350a06dc0d9052d031602781dd0c1a221428981f8817b02f40628c5680870b1432f830f0906068c6dd8e3a806700cc16280e3159634b406d8043053d038e019848300bf0b141bc40339b5200cc4be83fb058a13fc22784831596017c131828f014a038c702831e89ff0fec0f98348889f00cc3c843fb806e0b1401983fb089e24a45d18b851f1a294420b82d9101e0a62227c2c50066196c23f8f191aca03e409e852b06260b6c131828f08121ebc052837300690fee01981f307f607cc16280330cb611fc78c8d6501f214ac16d87af0f2a1b9221ec2c518e234941d9c135056d0e261628acb090500ce01b82f100650e161198fec86f7204418e81ef069d0de632d857101b3036477942ff83ae13fc189426593c625ca129cc15183508fe129837b047d094e6118c430ade30f211fcc45189615bc61241d781c637da0e8c67307160e1461641bb9e9a0de479d8c30817f264c1cf89bc80cf15644ea4033806611fc02f82db058a019c05f8b0311fa2bdc2da8621082e0a642598ab50c9d02fe019806708fe017c16280bf119a11fc02f82db058a2b2c139866103a20a6407c8d4f0376184c03581d716721f4c51841d7882e10dc37c8d07180228cc74741bb8b222d9c59a85b50c420fcc2ef40bf817e06ec2af892683770b6c14c84b301f206ec2af843717361be42da8ecc8377105c2af8b9a817f157c5bf406788fe017c16d82c5159619840e88b25125622c45d28b870532105c25980f9020604fc21b86ff0df21c9c68387030c42019c05f8bd5037616cc5a782651b3a195428184d1096e2ef20ddc8b10cc20b14565805f0c422e1c20b826303a201ac60081bb06aa111c14b8d430d6213146dd85230a0506ee16282971f9e152205fc3351fc21ae2033cba5164a14e40758bdb186a0d5c1c48066806700cc241406d87e22d72033ccd9110e337a019c65b058a00cc638813d180100ce1628f1901d6019c5e1865b058a36a414c813d027e04d41898c9f186a31f46be80c50316318c0dd8033017d019e075865b058a359414b80f9020604f409f81350a560c4c16d82e505c610f46be8d7905960584033823f0b9e31f46588cbf193e30d4631818b03ae094c02b803300da0f041b98cde847f156417f40678cb6))) (q (ReplayFast.packedGroup 6 0x169c50b46738a1a3bd2101c20311c9190643088870a4d0a3e30885210a0602bc14743358c7e27644d189810b26142419a83a081eb25b44ec89a313260b5407a413d8ca604f231fc96d05ae23322fec46d004d17362d288350bd913ae32086311809062e24080268233130408c8bb5199d01b60c58bcb00da2c92098c42b026110e605980b50bad10ce0cd82838a2e036a11fc33708663ef2104c7fd032906c60a9810102fd06b614187cc8357086c10341958a42063c0d581b1032a15742b08553006e26244b7898d13220cb411f8a831309065629081b1035615742a99013006e24cc4a488bb032a26344c8856d05b208240d6895c841329942bd8cab074a1b020d8c59f0aba154c2b0820909d600dc0d8843904362fec2e6820689d708c40d84209831e08240f581f11abe18dc01b855d14ca39043aa86fb102635cc4d085171ee2073c4d742098aa6157401b85fd100213ac10486728bfb06ac0ca859f10c913ae52e82c51cd106ae0d580370aba154c2b0899112de16344c6423f83e20b6c37f41ab8b3e08fc2ae85530ac206c401b86370872145c2cc858d035510e62fe82d7118d08fe31b818f03ca00dc2a9823f1ae6145c21c85a915ca0f4a21cc55d0aa608fc465860f0cfe314413986a4847f00dc01386610c1e100c3408543047e19cc463827318a10f4e10d8e5d0d623c4c016816086230a6473484ea83473de4207418f8b360f4c4c5805787a6166c0d1818f1ea6015c43241a39b52166c1e984390621063e01083d30b36068c23a818e8347166c1e981a300ae18fc63f8063133518fe50f8a7880af3e4c02b4305873a083c2c540578b4600dc31f8305006e166c1b7805702c61a2231fcda90b46166c1e989f708730dbc01b41a3806e068c0318da90b360f4c0c7836f062221920d1cf930872168c0d1830586de18fc1e9859b060a1c5464089e488733e4c31b859b08711a2631b859b00ae15ec23e819a887310e428b84650b3110e6232819a834736a42cd83d312cd04ae19b843881ab2ebc0958e5d1c42022406a8019034605846dd8f5509b20e9457143d39f260f4a312c5171d6d0f4e1e980370c4a0b5416b836f116518966d4803707a622dc1b7870c87a736a401b83d312ba25242ae85530ac226444c6896f065a16344c2843f13110f4e2cf855d0aa615840d8c037036212d41e941b1943e06c20d6c60f203206d43e287c903590f4e46588c71172163419688c3152622fa0d8c141128e25542c6832d12a22a4c4a641ad8c1e406416e8d1f035a06c43128d9904a20f4c3444715968a168c51f4305860a235a37fc1f31c290ba629082e88dd7146c7ff46e5894a2b0a22bc07f08ad05ae16b816a82670284099414f814e053a363ca6515f108d6310900681ab035411a46bd9eaa02b40a98e5c8d633cf47aa83a8820f041c14e46a5858a2b2a340c285203d19fe49e855d128519ce49e8553127d15fe809857e8cdf01fc041849a82531f64094465b8b662f2232ac5110b4e162c55d837c8c833a9c6c98eed03420ac2312c60f0c2e21722f5c345067a1f72026c12b009a2eba2f4c4b50779178e49a85a31305174e088829c8b83144c28a829a8b633c84402459b8cea00da2ccc0db045116362d285c1004515fe49e85a3131515ee2e08a5d1956077c69385488ae316a4033456f9d121e94296455b81ea264a29fc8cd1326021c4a2453b85ae34f21b7c36f053904460818111006114ae7b983151a090ede1698f1313850d0e63b876882ab12ec0aa8f6a86771c5408d83b706860cec33780308a4702540258e2c887b10f454e451d932a267c4c18db3132d140e6778c1289ff16b4051827f04d20242263c4c71236129c48444c7896a12a45a14451858a2262227c60b0b09113651880871671107e0f7841e87f70fec4a185a3132110f625184ad130d108e32084a90966265a20fc8050d8d104e6f5803688230dc450d859b14a50fee2ce859b12650f8e5bc833716990f0610d84ea84af20e42c98bf2815f095c05743a18c221daa062c0c516b90e261cf869487033ed42f6437b866e21a21bcc5870b1214741d443718b4616745ae436f825601245d7429f91ca0a7a1b5c0ad0c010d9e01883a710c50d262cf8642865b170428b8cc685d333bc60541fb83f627f40fd82e8862b02cc1108f1282f305e46f143139c3e081a116c4b5010e08b2185c36f0ee61612019c03314a6166452543058b46240a071c51f01c50c0e6668c4c81c702b4071808100b10bfe0ab84bb085a0e9c24e426b816e323a0eec8f104e2323a075c1dd04d62f52071c0eb015a15fc2bd80a901c50ba616b88dc853f0e9c19642959872339c1c08cec84d716642cf8b5c84af095c1358b7e851f18146528b8516b624145d1428990b21f9a135c331066a2d4a12bc333066a2cd20c5ccf7031507ee16c82d511e507762cd859916a5075e3058ebd0f45042e38085ec81e30ba418540e38a3a016469d85d4818b0cdc5c3405780ae16742cd85991429015e02b8b191491015e2cf85a1143100d617282ce806716742d08bd4804f0b140198035004d00ce0138033018a0de414b80450d0e07bc04e87eb005a284c02b84fc818b009c1bc8228804f1ff401384690065019e6ed8256804f00cc23782c5004e0a6202bc1fb00cd009e532802700ae0b14088822902061024019880509fa) (q (ReplayFast.packedGroup 6 0x381434842818ab6268a137cd9104c50986047824284b73c9c7ae869100a633e2128c38f0d2108f616e8d14844f271c01e8d3d1199083605480ab1d12175a012c2c5005a009401587ea81ff044414c40cb8dbe1a4c07f400f801e032c366420b8f4a0a5a0ffc021032901c60388ea483c3170459841c98cae3c3a0dec5470a960f9441641ab83e636fa0cbc59d1d923ab468941078caa37aa021c15313c2010c0834187873e17da097c1f3025d035e1428e27171e0f6c3e68acd01ae372a0bec215048505de0af836682b71c04713414f83ca10020a3c465004d04e62648c2b0cb6362a078c0f305c23a9c63882bb18da3bb41c280f0824b06ac710827107ad04860088a5c823f072405c410180222cc2079cea714ca0aec0798e6881fb0b8415d84ea81e73a9c10f85a71b26009c6388c6d01de1eec35840e786fa1a746938dfa81bb106c268872c81b70b246ae404d9472013429640b78a1e18a47cb867d016e09bc1b68c3281b307cc2cd40c98c520802063c1e51f2501a6360896680ab020c2d5805518ca01a41d783a91bd619d405b80a5016a0f8432a85cd032208cc32f828a80d3031c167849100d2089c2d58c650106338c3d240c78b56020c598852f018e0d1c2d840c78b562cc463285150a5e0a04297834502cd02f6354883c80d301542d5865d0bda0f842be8f4b06d21a8a02dc5ab06d1015604185ab07aa01a42888deb0cea016c351831d00aa100c32e84071df23c0c063883302b61e9202ac0550b5601a41c98dea80ab16ac0348deb0cea0f54351805b0a223be437f874f0816108406380dd0c1a01540ec881101de03cc33e82ab028d01562d5806907aa37ac35185111df212e405e805506f902f605e85ab00d237ac041831d03c221da05ec5ab00d237ac18e83d50a221a8c77c84210c1a34fc07e80bd08f218d205ec5ab00d214446f584631df101a66708d610655016e1ea8deb0d46124c16740558bca3c1a022c05d00f60f24342401f803e00da01fca65106d007e52e821f0a2e3b6400f86310c1a086c00880d8803f145c52e80db03be16341968c931efa15ea008c01f076a0114029801d0022076c01f865d08062c6c2a185a508ca09841cd404187fe173201fc0d1007a1694601801f076a013c0258361008a014c00e8011010200fc0a18eb302fa05442bd8701073617b42368374807f007c68683b4803f16ac517801103b6020401e8deb067a007c3b3840507fe300c2f587010f6e053a00fc011007a37ac0ed80810bd600f400885ab0102076c6f587bb067a0b2c00f85c30082191c2fa8ddf0ede00fc0be40419bd63dac3dd401f8bda191c08083428023004425f865d1e0e0ed40e381848023076c00f8b1b0022171412f81908023076c00f8b1b0022191c6b480bb076a061432f80811aaa06442e181bc803f00443238d6901760ed40c2874f016e0f5400f8e1e802335a401e830102ee37ac8128bb719d6013c1b08011003f32ac0cd40118b4a16041c0400b8c263932002c01f1302008401b89470022145c2cc80050b6634243a3800b12b60b6c4bb8661061d002e00f8981006e0044010851701b6139400540118022007e23f8977003e22e4257847908de25c44b984cb09da19ec38c401f803e11e44b8401f88fe25dc255846f12e6132c310841709da1c6438d87170df61c1468384370892111c6ec80f9023e14cc020897b1d663c3a005c977001625fa008c97b1302008401b819b0b36082c0028deb19161dcc29b8c96801725bc20483f51935001e696833d000d001633a8deb0ada148464f801f192e0f44299800500420154606800b0706324412885dd0b7e00442b2401f9bd61a7433a837d03b6014c2888a65003e1a741ee8deb063a0df464f85a70a22148402d806903be1b2a034c38f1bd5016e2b6820d0616348c64583771936096c29a85db078e16fc2b380118dba1cfa005cdeb0d3a0c7433a837d03b6327c02985a70a2229940088c9707ba007c6bc8c8b00b6236c1858d2310060ddc64d845508b203241e38c9d18ea065c005405b8d3a37ac288838f0fe9007e1ee831d00622ab4191863100061a8a008c69d193e19d46f5852106aa0e0c00282a10a9a3b84645801103fd001600281451819001e0ed81111f6d00162998383000e159c2ee85db1922326c6bc823d191602f400240078a660f4439586d10dc219e41ad8007003e322c0a28d79181a01a464840558b660d542a685330a42008402d869f00aa039c64d85db0aca1cac3708f49192a0e5c58f8de51639039e290805b0d3e01542d983550a9a14cc01080e7192a37ac7a486e70e5e15941cc85ce81cf0374290805b0d3e015429980210f220e543958b1f0dc23a446b18e4f19310156150837f193604fc09c8c6918ea039c09280550242110c64e818709e5016e29980210dd21b447a48c950f220dfc3c040118a42096c01082a10a66004418b805b192a1aec3688569181a1e441bb837f19360f546b080dd0a22169c5f88e7a8f2315942ed87819a42326a2b4c3830ad1010624080408ed702dc6c047218be20ea2131c2cd04c6081a148c0df05211c5618a81611ee51bfe0518de68dd737940cc8e7e8bab0f6c2ea46c1927a09dc4e646b183ee040c63946a59302264c4d189b1128a105c39046a1842e1baa344c633169103de16580f68d030f1435084e28cff) (ReplayFast.packedGroup 6 0x154c090832d071d04861cc845f029604840ca801f144a279c19b82dd1fca1dc47f98a368297118c104895f0c2e0814090859f041200dc19b85530aba0db472088650eaa052c39186fb01f236c411f436d959e0cb45694121841200dc0ca801f02422aa44f78477154a390473a8aa709921b92090c121003e06541b68399832a0e4e01b820902490db64ee82dd0ee2131426486b31421048601b8121065a15745a541218aa62d1a00fc121003e23e40ca401f8242118c090886b071e048408d829d0aa6088c00f80110e862f14166412180420e3c01b8195044604841b6438f8aba03821b6c20906da08142d0852107d90db616a8540868f169c2d7852a8153020404180a90156377210cc02f0b52147c10c834686ab37d401843478b0e40342c5433183a2001217dc96d119a06d44e342af92da233429d89c6852b10ac29e8688850b1f3416742518a2e2c4c2c0854e846b39a41c240e78c52039a0f0c65f0b560d5452041c58c221db20e1c1f31fc502de314863b0c820c7a029c5ab1ec6094405b400381c211e40e18f63065e132c2d584430cae081441e86fb0e1635240018a85016d000e3df8f631fd2014c32b850f0c5216ac804838f07260a141ca8543000614720e1ca8508f21884265818b0b56110c32b8205107a1bec0e186b51a9203e41978e6f053a37ac375822107d2383411a41c38b56195c4a587bf12be0b747a08b73117a0fa46728a3d03c217b42fa86810592120476983c51d8634b414a836c81c3070c4e2834711960bec4bf81c512d6038407c81151342264425782af06621a0a070c0e11aca276a1a3c0e11ad2276a17dc0e10902276a0e2c0e10316276a0a0c2cd059e0a6414b81db1dda057c0278b6c81c300840a089af12ae0714070802704120c744e641c58386271421f896a81c303840a089af0386255c4e284cb0fb6232c0ca8f41139a25ac162859b03de07140134141828217f44b541c583ee1fac19e841281c326840108209139a071407089ba838b070c50289c481c3166c0f981c3097600f472b85a705f603820a0c14105ba070c4e28e410ee21d7426284c90db626ec0b486b31195070e09b81c3038a25ac465847f13b6183c0ca89cd0b3603640f2894308ea26841a38c51132107b674481ec872f15b401b412b896204aa19dc4c10675025e2918096860712d418142c3894e0b0a11ec2d504790e5628d8b968703129458443798a8a081214fc02f053d0dd63238450825319bc09443038b460efa161c595077108f62ce8e2a83ab07dc20f40e38a2e038a0e2c47f0042276a0e1cda101a212fc09b81c703860b244ed860f1cc2043c0bf896b024a055c4a189bb05aa26441fd8758838700dc16489da826f11f4013409f8a1e16bc3348233039d00160028da10592027a002c09f059207144b888b906ea070c2c7809f000a11bc09b400591720dd42808004826f25cc002802712b6027c4bb84f11812251c16d81370585071606d809e8387009c45c809f03aa0dd411e89710592256c4bf88b905ae027c2308473000a25cc4bb8741060633340e28621038612bc5d48be91b150dd6013895b013e06d423f8976847b009c4ad88b915f61b4c259861305ae027c6518763128e0b6c31682bf056a04dc00241d5813e11fc45c8977004e256c04f81d512e6070c7a08a85128d0756237809e83470df41078738813f07544c0809f03ca1f0c0c7409f9302027c4bc855312f6068c4c0809f12f2154c4bd802112f2103c0ca812182421f0a04fc9810c2e009c4ad896f0c1e03642cd85110b4e24c416a80210826251c197827f117202ec27e809f1f9e08f42d987f50d39096e2198228816f16ac7b180b7067e096a1b6c973000e009c6f4888f038633421b3c64706c30f2c5e7435b8efe36ca182c5951df909fe6ab830504cd05f613f817c86ab16942888101101a041a0f6c1ed00990d1e11183fb04ee088c80b89910962280a070ca6505fe038204fc97f013e256a028c2d900a10d163098f44816f02dc7ae42038406402a1a1c44d12290d06003840c865714241d043238a222eaa18ec34108250c5e1a08dea851703cc10440078b560da4003412f9d5a3bd2003c47d000e16ac23a828b0c0e149c7eb8d47025e28bc38a428b8b560a2c23a847d1cc61832145c47d004e11d42d5850f000e19740978ec70c9606646304233966e14a20eac037130105666e285ec80b7181c0ea4051896a168c3024007800e16ac7d3865d09f217d2011c019003a15bc0288fc2800f001c28885ab0a4e0564011805b1f49056600385ab0a22149c32e8e951df1001e28885ab0ca60c5c744865d1956162c34e85c30bce19d4293800700a6236c0ac80b90f56037c74284b7097a11f42718d471bde115c1678e87150a0aa418f80211301056633a85ab0a22149c029858b0466194c74480a1051600d40138159083d0c5e2d58511028e14a47448511044a16ac517865d0c9612dc1e9847d062e0b3c4478ec51d8d0c5e01385ab0cba192c25b8a2f0a220f4c25e85271a8e05841e28ec6822700ac0894227844e25b2110c1db04423ea444f430f8b962fea185c6210996105c3098cc3002a1d443b28d8b1b3606340668707078e09747a3844883eb125468241ed8a223cf40f681f51d3a0e9c0184301865e104a168c21505c60b42155c37904d63882142c50f0a4e)))) (q (q (ReplayFast.packedGroup 6 0x212c0058866801b00043ef8659038601dc03d8075095200340a5809f05ae086401c84bd10da3a34704421985ae12a403d80750c22167c00587650dea0ef401c8333097a11f4418409f872601dc03d8075104608fc2cf8e09066e027c387414b80ee12a45c88a9e801b0034254807700ea0b5c0a581ed8e261abc0b780f91aca1f7a0a5c07700f638243ef8659007212f442240018386002403b807b00f2052c39d8711043200040f684a91c12123c11f82d70d2a22942ca8856847f1f7c1c9881908c2206a0f6c009072601ec03c881f111a0b5c45284b51095000600481c302961cec38882190dea1cf435787330726001c0f6881f112a000442541ed800e16bc00481c30fbe19640a5873b0e220864398839300ee01ec2548e09091a17ec74a881910e60b5c2c8874c82971f7c004807700f601e40a582191cb607b4003889508e63824439421980ee01ec4488e09091e21c422e888283db01dc03d8e1d111a3824239886c82971f7c03d80790e22052c0f68e5b0af21d2c06487d483db00241c98827112222ac16b84a90c221d942cf885a82971c243ef865900120e4c2d780070296209c44888af05ae12a432584bd10b621c43099010829701ec03c85790295070e06583af00f601e43cd82190e1e1ccc0e1879f1cb638743d080070f39070e10c870f0e661c440e181ec84331f7c00483af0f3201dc03d8e09091e1e4c230879683db0ebc3c485a907261e2c004877b18d6086c2d982aa819700241d7839300ee01ec065878b0f321b3c1d4870f0f121ccc0e1c0090fbe0ebc0e182bf0f3a0c4470e879e819700243ef83af072601dc03d80cb05ae207c367870f0e6607b44138e2107820b6c800839b0ffd07b61c9807b00f238742bc8823029737843ea40cb895e00243ef839300ee01ec03a80cb103e3a3436740cb895e00243ef83af00ee01ec03c8e19036a1a9c35687090db21b3c06581c3057e223418888a51121032e1cc82f68013002405ec3930f61002e03d80750b3e0cdc005809f8de617a2004c09f00121f7c05e82d7095e386435386af1a0e032c0a5823f043207b4456423f8c220d2210cc65708ce3de43ea861f027b086c2d4813c829716a442f821b0cae119c7bc87d50c3e04f672e8e2109220b6c3fc85888197027c05e8e190d561bcc35784af05ae002403d80751c6a032c0f68856819718445fb40bd813e00241d7807b00ea1e3c05e87a11c6a1bbc6838e2105b61f7c1d78d9f17f21e5c3ea862b084e3d9a05ec3af00121e3c0f6879d0b3e027c11f85a90fbe01ec03a865708ce3de41b687d5066e15541de878d0de211ac41e8796813f00242d487df072602f404f8820817b00242d487df075e07b404f8851113a167c3cd82d7096a184403b807b00ea199c32186f30d5e0ef40b7832f066e03e40588998813f1964767400d8726205a004c3af0772027c05e87d7075e01ec03c8e5b0e7a1cec39986af0dea04f43c280018b220034004800100ee01ec03a807905ae12d42f4800b1c6622940b783f301960ce209ec7df08fe214205ec23f017a16440a582190f1d02f63cf885b1c32381c361409f87721f7c1d7809f0f3e22bc42d84b50cae3abc2d684b711463864354883d0279027e04f80bd10a2133c42f40bd8fbe02f41d7807b00f20efc75785ad094212dc25c879b13320b5c30988a5187622746e187d4877f01ec03c87a1114e0b5c25a84b7114a3a0c45640bd8cae1964453409f8fbe0ebc11f809f0cae217c3d085950431027e1d7823f0fbe01ec03c809f017a08643cb87a10f1e132c75785ad1e4a0db43ea883d0df62fb47b8832f1ec61e7210cc07b00f20b5c70c86ab0d5e1ccc10c40bd875e08fc2c785950f1e212442f80bd1c31027e1d7807300f601e41df85950b261e3c42b8e190d56027c39985790fa90efe21387df0c5601ec03c83bf0aee141430643bf875e08fc3ef807b00ea1cf439d86af0dea3864235878f0f1a0fc41dd43b98fbe0ebc1c9807b00ea01e43c58827102e165425a83b910523abc25b8821077e206c315842708d6183440a850507e2394a1dfc393075e1e2c2ca85ad0fbe195c25a807b09963c943ea8de1107a208c6c18e1c87730e4c1d7878b096a16543ef807b00ea01e472d814b0e76208437a8659096e38cc1de8e8307e611ea1d9c4bb02ae39cc7ce8043042e23941aa88970be629321d7cd690fbd0ea616e839b80ee01ec3678da716b10e6616e880a861f1b0c3f242198aee17e4321413d88de220a071c0e31e790226046808f1cea05440a9821b01120c3c10c80e3027906b67aa85a9043606b21c9c18b0fbd0db625d84b90f2508fe25784ad0f1d052e03d807500f238d47288e5a824300844ea814b0c5a3f8c0f59001057e04820a5c14b004227547f19001009e18b415f86bf0765052e01089d51fc6400431682bf03de048680183b2803f007c2b08004803f082411f84770242007c1b6814b13de0e6c4f8414b806e065410483931cea052c5534393806e0654104839b1cea052c558436d88ee048411f820915520e6c4cc414b82961d12090c2090242258411fc477024208fc0ca801f072624ca11fc55d0aa608fc19b839906d90e6e30d8e491ee10db6102801f16f624da11fc037003e26641b68f510ea6341c1cc823e86db2d8c5b28f79143908fe2e489de8297052472e4121806e) (q (ReplayFast.packedGroup 6 0x1f842d589d500aa251402382d508ee08144d186131dce276428886751bd607940ea832f132609fc466815500b7040408340478b561f8402380558cd207cc73785290a260442023c2f10176275402389450c8e0bc400382fb119a271c4ac85ab1e8235dc26284c90b7226f44ec85110cea37ac11981ef0241014e0298009006e37ac197859b03ee07bc0f285110b56299402d85b306fa161463288111df2015410e810503ae048c07b4053806e37ac197859b03ca14442d5860f0165011e03880530c1e16ac02385111bd60cbc33a81e50167000c05d88b7125e09fc4ae407180a616ac02385111e06040c2d98deb065e19d40f2800900b7183c2888003017616ac684892d116a09fc4a440538b56011c2888f03020616cc6f5832f00a6000c05d81fb000e00242d58959119a0bec4a282dd18d61dd43be86f10db60be413985f507d20c0c4c94053800625b2023c003006e25b400380470862081430980030176002401b81fb13aa27644ac8f371289011e2d58047006e000c4d180090b56192c0038115053a0d9c1108070808f02cc21c81028007062c542865708de000c2d5805b00a6011c0cc810304be0f14038cec30599011e23c865708de12042d58003008e016c2888f031b8a398c30680b70009000e2d586570bea0fa42f783db0b66001c3a4846f00e2014c1068d650402036c32582c901f2181c30a820506ea1d8424085271e063634274832f05de06e4001800501fe10ec37c8d070e0604a41ab8417054a112a094cc6b12c1016e32b805b0355029e05380ab09c1048667181288007001c2ec894d00062542081c1590bdd03fe00389990bb2000c4ca40479a5a011c297400f84363d5479e8da30e410006000800e81430004185409d80020e1a04dc0010ced017e000809a8053000417940138002004a004c005057a017c0148009204e06ec14b8db7009e0454532809d09062a14204409d9f221f8c0ec80ff039d017e6db80290012409c0dd847f052e013c5fa805f000e16b42f086bf0a92066a02fc0d108fe0a5c0278103005200248138135013a06ec02f82290642048204ed027005200240dd8bf5052e0274050805f106e38bc10181d902c20b4c1a38072805300a415e8135053104861a0840a80bf00840a289d48053050431882bd0052017c80182b080bf05043168631057a048414c86330c120024156805f027e0bb417582bd1aba002418f85d507b61f1c679845a805300bc0144141857a0adc53282971a6a076443b40098012299418d8877063600a6015801b14ca0af46ae820b069d00260a08327064a00740168029005e0af4300883706e63634052800903a1050615e8140828b15640cd800701c105062e881411a5637b414a8a65052e0a64442804f0c16114c40181d9056d05060a281d0827b12b41fa859d05aa19b433386750b661b240f281a281ff146407f41319c462752065c88f04dd02f614b82350599027e00c802480f707540fb802480f315544db407795663dc203ac82f127101ce11c83b480af054c09840518a06001c5af4039843605dc72e4035800e055c01e851102020b4a006ce2104360b6c1738fca80173cc418240098d0e0fba000c00100421eb400487551a020002004c03500120034178800b024a000401a80d9032a1f3a01ac001006a07943dc87c300ad00d636287a70f72003403a807905aa3c12006c001001a18e430b8000801b1ec43aa87530eae360c6838039006a01cc00680510002008410440518002185c42b865f1b06183c02888ab0b4a3f1c0b1880d027a22743ce8ff90fe501460008857004e197c307807b00f215b42ca85750b662e3c3f980510f3a39cc0e68bb904fa3992006c7550e1636a432f800d1d4e364c68d82bb18e20ed411a8ceb047205cc12c400d800201dc03d8209111a382400640738e96000414588ac806b1d5438587570002183c0398079004e03642cd81e503de00d43fd809f112a02f4065885f1aae1e840aa811385fe1e92065c8a70ff6000430788af007a10743d040bd8ff60004307807915ca217c2d38d571fe21e8204fc00100ee01ec7048f4f10e611c445340358002166c0fb81ef01b2009c03985ab1c76078471e81d5012a00d401b80070646130a01ac02d0cbe01cc0af811302ce00d41ae82e31066173201cc7b10016000410487cf000203643aa8d8300f601e472d87d70002082404f868b00721fbc3f2807b00ee1d543858e090fd21bc43618e930fe100e63aa86f10071027e00082090eaa1bc4362807b00ea01e42ce8da903ca08bc3e782d90f0a19fc3e48e350f7100e6572830f0fe100366af886c801700840004009806e000605e80010f4e002c00481b50f9211fc3ef400980160b5c3ef807700ea002470c816d0f9212cc23987bc80131ab436c80090f5a328c005400980160b5c00087df075e0e4c039807700ea01e431680090bb209dc11e828d0d921b5c17a82db057e321c15a82b302820682004c00901c1002e1d7878480132a143ef4001819600243ef807700f6070c00088890016266400686a70e12123c230887c801b1f7c065800103860e4c410807700ea0b5c004888909523a2a005c88909520e4c01c882080030004006800a80730b5c03b807b00ea07b4704400d875e07cc1b7400b8002070c004800d111a0e4c004881f05ae1f7c32c8039097a) (ReplayFast.packedGroup 6 0x4a600f88f28247007c4c94121803e28c2089c01f1361042e00f8944820f007c4b64105803e2562072c01f1229036600f88e281af007c4d140c3803e244204fc01f170d01a600f887480bf007c4ec40538e6a013201dc421009900e605681ac806f0a6415e8840804b395c02640218c62003a00fc01f01b2027c0128e410eaa1d4c3ad86fb0e16341c38e8021009a132401d80e51ba6314c62e8dbd1cee1dc434d8193079a0ec412e80cd0f6a017a010c09f004a39043a98d070eaa360c255801f0b36008427280370f0e22cc45d85a3020a08c416a8053020e211c0db88bf1fea231c7cd88c90b4e144401c8069067a0d7c14f40399c821d4c683861705b60b94171864f0aae16cc070865f021500de01e81551d12044a012c0530042007c012831d1179009600f809f09ca183c061803d130624d401a80e1027a1ff44af402180a600dc01283fb0512007c2cd809f095e0084209831d065e0cf42f18e410eaa1bec7de843501f21e946d6815f06963a1a01bc09f009a009423b8a050bc5009600f859b006e0b6438687a900a6041c0f78025025100de04f84af10c9007e04f801f131612b409088c5006e24f42bf82d910c900de01b8039003e04840c787d1013e07ac0f88e2105b62a0c4d4857101ae35aa01cc01f024200e41154121813e007c090804d1c8a131426586b313510486720875b0e3a1d4c68387550e161bec00f898b0f96027c2648c5d1b7a39dc7b7877107d60fdc002818d04ba017c34d80e508ee266a082c30109e9027e00f80530242027c23e8052813f166c0f28021013e00dc28885a701b2014c3078965127604144a882dd1d9203847a58989006a0cbc13f88c2813f014c04f81230b3607bc53281298f76104a091c053003e048623e89be820f07dc2cd410588ee0812058c0b10099040e350866b0535016e24b804c803f07fc068801f097e00dc7d3838e806b00d402d4101952e2a547d08a6a81ff0b6c623848880cb12ec0ab8e731cae1b1c0328215076613640e58a4f085103f62c78a2f01d5039e7ac8a62818711dc029c009006e030c002856300a5030e01b863704b501a61a88166809b01346b48068818315640024069809a01a44de80370182088c02d80e71369030607e89bd0186030401b8125009903f607389bd006e01a4026805b1469039e03489bd018200dc2d2804d145e007a034c9bd0182253c061896301c2039c30780d912720b74764806915b6265a073c0e1137a15744da40db866611c400240c38ffa013202bc3071076015a02dc51100b50306068804c80f316cc2db813080eb0fcc00240698ac60c74002404d809a1204034404d809a26f2034c04d137a036c4cb82c9000a01a42af80e1039201e2034c0db004e01a448b8ac50c4e01d40da847f174d01d60138ac5001229fc65186d30df6359c750846f171101a603480559dee16bc02a4069809a26f42408069009a03844de802712c6009c03a8069001200141fd8987129e0fcc31182dd0bbe16cc2da85b71372039c4db4069809a000c4de404d83fe00dc06180ff020201a407e859b1f9e036449c859d009a155c4db404d809a0c5c0608997084631fc4d24101818603fc307804d020200e42cd80d903ca01d44b18939032e0c7421141018042253a07fc5630009014e02980e0818701a4070859b03ca14442d380d90c1e3d2c19788c1127209fc4c340698622040401c82bd14fd013602680c305ae03fc562806902030b14188406981fe01340348037176503fe03481ff1379030e034891b009a07fc48b40698316258c16b88c0809b230403480c301b207cc72f804d12322eec16b82c71591030e061839711820b5c4de8e5f058e258a061c8c100d30b6449c4039854206544b382a1006e06540808273007203fc0b480c300d216942f7865d137d01a606182a1006e065408086371ae62fec0344101854200e416b87ed01ff1b543ab8d0080730654462400d9e2629940068027059a0b8c0ad400d807200344ac85ad05a6052416682db04c6081c447824304e2354451783d71ce6271c4de8265087a2d642648a3a801b0b3416d8ea7001900e62d682d3053a0904122828702f100360f2803903e600344e7403992da0024081894505aa00e44ec8597044e001c4e7847101e900e64a282d30206169452e89d5007203fc4de81571326168c15740ff938e187c4b682d515c2128c2d080ff139d00e60038369145e0eda006c2d312da00243f081f103d616b408289d900723de44de89d50c3e141c00689c708e204044c989a31152167c19b83a0801b05243f084c90946003454f88cd1362054c1b5410585a605244b680090206164c08289c7055e39cc0a989bd13260cec26489a3066e0e32082c47102020a02081c61311f2268a080c2f10c7e0b540b2894481ff088c298896d05aa03fc023895901c21044146901705ba16dc5118be703ba2f8a07fc96d05aa271c30f82a1001211dc4d1861301fe27642d3851102021d343848139137a1bb405089b08203168c4c940ff9346184c4b682d50b2e14342dc812f1dcd03de0138009008e25b206fc1a910f23a1a020c0b5014a010204dc6e9013502ee06f81d28017002c6e940b78b662f3a059c2731e89023e046808f1c421af421440718b6a01c2029c0d90012009c141805280e31cdc3bb8e171f75011e4ac82dd000e))) (q (q (ReplayFast.packedGroup 6 0x1340ff81a90396293c3d9400b8016055c130800b02ea055c01c82d1190a073400f823d0472029c132401f804a0b6c005815702ea00e41688c851b2628f4118801f03e6017c1ce8083197a31246e887cd044207fc1ef81a500a6182430583550cca153a012c00b004900e6005817502ae198c32582cf147a08c400f81f3001605d40ab82db0072085c11d8181030621040ce807f047a08e46e7818702fa015a03fc05f073a374411086310be23fdc1d5805300af043469d403982ae0b4a00fc00b02ae3972005c00b1cba002c1308a3d0462017c0f980df0072002c0db813902e613241cf8f250442007c09782d3041e085c637873b0e223e740ea8057039d007e0b9839f099228f411885090c22188c00f86031e3e0b3c38882db0ef62d6201cc00b147a08c401c805f0b6a01fc0b4839f01f620240d0873708c61c9437e8201133219c453b838080ff017c2da8a3d04621324169820f1c862a6201cce5d0017002c0aa401f82e60e7c39680ab083206ac231809e801703440c58153029201fc7ce800b024a00e4710400b8946132402f801f00161dd43858fdd1b7209bc12f400b947a08c428484c90d6e19345ac819502e60b6c1668027041e0cec005809e8317052440980df04e205a40bb827301a2062a139c2dd109e2a7c12f427184e202dc02f4271947a08c406f800d0a1209bc38787331d560c12137c39f0d9e121c7ec81a108c62662132c18702fa3e741aa41a582ea0b4464281cd0472069402641cd81ba07340264261801a0b3a0e9c2610f0507360e681d309bd097e0bc8463031d09762c781d1147a290211ec15702ea08f212cc5b502e508d609180fb0225075609c8cfb0355016e0b1805a836b3dd44b0419b904a0502099c107102635ca07bc1b517bd0306110819b01ee030407040df8946129c0b440418a2203747958e890b562cc42938259067a07540af82cf05a60104447826b0196037c11a804d04f62f3a020c65f026601041424259800603da12bc37706b105661bb8158800b0dfc002424587160012121c3830009090624284c2847f12141d6404d8932013211ec49b009908e624e804c846b127c026420d874a01320aec15d0099080e1d3804c83ff0e8c02641dd89b201320e9c4db0099073626e804c8377135c026415f82be01320abc1570099061e216804c82fb10bc0264175897601320b1c4b9009904ee25b804c81bb109c02640ab8c420372047c4a7030d0106055804080fb01f404741338cbe17fa093c0bf041904062558728814312ac05040fb873e13441ad407980f2193a06ac4a70711034e47b8dae817f077423a81ba816f0034710408d8996118c4b04081804e08ba032c15b036a04f2023c047020d01461f88004806f10641bd400d801a020401b82b9046100de10d805f0b26204c16d861100a208ac10d8037070a1f0a01bc05110260194002821b059609a401b85ad00120bbc13581a909d202dc026808d0f8608dc07d408d811a055205bc5f50c8e126c6608498811b017c24284c9075a33d40bb818b1e82058a032c21b01a628f410188130102019402f82db011a088405f8dd0811b00dc16580d3011a09a404080d5016d02362d6808d080a03ee60b818081ab02d42e38308816f0b6c10d805f01a628f411882cb0102083c01b84290f8611b411b8a33030202dc53640d380a2204c10d805f0596020410782db0b5a049c11880d3080a0ffc2148fe701aa08841c8846d0b6628cc53640d58c3e03ea069c1910376083c2d98a2d153213142fa864701a6126c24c832904f5034e02684c9039a0b5c0b0405180a2034c2d68a2f0cba13fc3e385f481a701442d68369009a001c11884e7029a197440982ed0266083c10d805f0bea0fa420180af179e16cc514873b0e661bd43bc82c3017705dc635818a80a302ec176828704e616b41b4800709ce0c3451781ff05b6204c13780d500a2082468f8106817716b41b48a2f09fe001c40980d305dd00de409819d006e3b0c01b85ad0176001c517836901a73e4c15e8db7046a3a8a05dc19d006e204c06880ba806f11144098037033a16b415e82ef108205d40be4037820211140ce88130b5a074c069813b04860b2c01b42338b660c22080c65d09f6119a07fc4d101fe328200fc01f020108c600f89ce81fb007c07e400d803e003203cc01f00f103de00f80f6808f007c0234051803e0142117c01f05f508ae00f82ae844f007c1a14221803e275210ec01f0a7d086600f86a4841b007c19a420b803e0a3a104c01f0c7d03d600f80f48407007c2814201803e0f8a0ffc01f098d07ee00f81fa83ef007c1b8406d803e01b2062c01f018902be00f80ae83e7007c17441ed803e1042075c01f01d500ce00f803283d7007c26640bf803e02fa0f0c01f202d077600f8d4e83b3007c80a41d7803e14e20e8c01f16bd073600f8a748393007c7c641c3803e3dda0ddc01f1ead06e600f8256836f007c45841ad803e2d9a0d5c01f1749068e00f8a7c8343007c5ca4199803e2b520cac01f15bd063e00f8b348317007c5354179803e2ce20bbc01f155d05ce00f8b5c82d3007c5a64167803e23320b1c01f1211058600f892082b7007c46e4159803e15aa0aac01f138d052e00f87e0828b007c5154141803e291209ec01f13f904e600f8bca826b007c5474131803e27aa097c01f152d) (ReplayFast.packedGroup 6 0x154118805f0a1206e4308800b017e1dd401180250cce1ccc069862108d22582012c00b0411008e005802305ae059a011c055046218440dc800b017e199c399877501c2017c28480d30c4211a4089401d803a00dc01e8147003a00dc01e80250c9200ac011803900a6004401285ab094a184c01b805f04ba1c7c3a687750e62011c0198041008500ce20c8613158e05240194047802200942d580e0808300bc0044033873e023c7b48e5a805703740dd8157009900762318041003a00cc08580bf01ae0164309802a8067042c2318041003a035c0b386131ae637ac33a85110b4e0cbc0f2827f024500ae110805f0392075c7738ead0ce5008e23180d6803b00ac2878ff514b2037402b801d0b4e008c10f8066803b0104015850f14b23fd406e80570c5e0072015c66b0082299405f8463061a00cc023805f005607ec38f80e10eea041c1148b3d06ca04141ca88768057011c335862f14ca00ac306851b022236b2015c42b01ba00ac6d44047808200cc231830d0cd618bc28b8a590c1a037402b820f1cd2087c1628a65017e07ec0f08047027a3d1403e4047817e07ec68981e50ba5010603480410c5e32ac196851714ba183400481df04a10106034806f008e01047e3404780d201bc2888a650cea0894023407b804e01ec6d4406f88c601ba03ec877026101be0ec82210462141c05f80d700b2048c19b83a103ca0a7407c8e8080d3017c53280bf08c617f40fd80690cd61874118830d03d61424037829d052e01f4088851b03c6083c77a85b3141d01f61538fe680df2994034861d0462118c2fe81e508da049a015cd4300560c541a6406988da0302020c4630082001c12040618656017a015c02b1a8a076c789834c80b3042c16c816680af3c4c1a682d2806f00442d38024806b066c0b4402f8022002c01285a70d2d00963fe803900a6041c00d803903ee006c0688035025e002c0f08025002e035c2528613005e00e201ac01b00160784012801701ae12941a2402f8f8607940cb401d849a06f200dc00b006a004200bc4c114ca00447f783631c5a23e423b811b067e07bc013842480230164012802f00ae00dc3fe803904621684308800b1f32079400b80d7083200440f080531a26083c16682d305b6052468f8abf09920662008c059004a005c06b8419005e3e6402b80370ffa002c01c82310b42184400882d30292041c16a8abf0992055200bc02f022e0a64125801d002e006c260814318cd0166017801d002e006c3248117049618f46334031836a068a017c00b00ae00f45328031004a00bc02c40318f86002c02b803d0ffa16940f08037007208c42d08611076a0b3416d89fb020d00be015802f0a3e00c202cc1f90f8500de102800b007a037c1bc803680af015c068847d04b500c6018821f00b2162c1f0806080af08c4005817a80a70b54083403f80c2377201bc157007604642608157006e2f7408487688073002c0854035806a2902012c15714ca05d4325803900a600945ee8037007e05f416782d3006209a4322403f82ea00dc5ee804d09ee00fa012c00b004a182c3038a5a804b00e40298a2f02ea002c02b823d04720b3c1698d431b3a002c126820f05b606ec5178529004a11f40454057807205d4325800b00ae013427b81810d1e0b4a02bc03900a6061c1d54053942e28bc00580b503ba08f41ce820d07ba0f841678e8700be07447b982db1b1e3744110403982ea002c01e80530072083411e823907ce113a029cc0305a500e60ba800b007a00dc5ee8039007f3ae40d88030807305d401c823d033e373a01cc00b007a00e40ba803717ba00fc02b87dd0062223c169805302fa160c7958f0080af31dc7cc403f817206741674039837e047a01bc187040608e200fc19919f62582005c00b02ca1ff425f8a65003e05440a98057059600dc02f85a9007200fc175807d1b960a440c28021815a0084129403f8b522994761875f03a500de00f800b0ffa015c16582db02ae05440a48165147a08c42b6803704d60bbc7618a2104da08fc01f806908ba28cc091839f0b6a3a3c6c2880880d314242c98223024616d41cf848b1142332c6628cb909aa134c4af806904f2084201fc01f00161ff402b8151006e0bbc136856d02ca09ac5108a3d0462164c16d815302ae0524532817300de0e7c6e882211f3a0c1c5074037947a08c428485930ada007c005815702920594532807f08ba00fc0b9809f073e00dc45081e50206075a01fca3d046214242c9805705b6007c0a98157029216d4091839f034e374420a82211f3a00fa03fc05705b6007c0ab81490016059411a806f83561a640b94057801611d400f81570292002c0b28a3d04623884166805f0372083c284806f00ae1cec3888d0f024501be20c80d68087096405d40398b5229940448bae803f0b3c00584750016071c021800b0ffa12fc0c0817f01f200e47438085001628f407e801f02ca08c403e82d300be083c28480570e6e1cec37e86f50702063c253852480af15cc18282588073002c25f817f01f2060416d801f02ca28f411880af018a015c03e82d300be083c7dd80390e6e119431086fd1dfe06b202bc0430ffa3a1a021c00b0382002c25f818105a608dc3e1403980de0312012c05f046208840eb861f14d9007e0058a65097e0b3c7ce804305a60d5410a81870472)) (q (ReplayFast.packedGroup 6 0x221c6c680a50d0e0cc2003cdf11f5a3f147ca80b505260922002c297004e002406580bc8003002c00082c10216004c005811500020014003800d08ee118c00b84c5038600540b1803b01620e7404c832f0286003c0b08169010e099c0408bde801f003c0858013001604542318001000a001c00b81c3028602c4197800d02c600ec04c8477099605e411380e500a203dc7b2400f802e002c0008005000e003c0084017821600040028007001e00340fd80bf001611dc00b82db059e052400d808102ee0664094808717de05b200dc00b11f20b74082401780020014003800d0016118c47c8a3308ee19443be877b0db61c740408001000a001c006800f03f602fc17b84ed0331004e6ae800a802302340cc40058216048c006821d03da003c14681e1001a07ec05f800b08ee23e40098075000a00440948f4501b1004e0f6800f051a078400681fb017e002c47c8195025e0b747a28be317c2223c04b4005800a003c14681e1001a002c000847700ea00440a78c508023008c5f04005800a002c0f6800d065e003c14681e103f602fc23b806d08122f9400e801a801b005c0054001800211dc0054001801e00340058463000a004c0e180df001e0004118861103b200240088a3303f6181401887050836111a009c00b001e00b4031882b022a02c2002c47500150006008800f001a00840008005001e07640fd823103c2059c16d86110056048a002c00f004204f416e813111f2002a000c021001e002c000813d05ba23e4098400182ce048c01081d9001e07ec05f805d046218440058463010e000419780db0cce190c3a686f30db61abc384801307760f0c002816d02e2064c07c80b1090e007c6b682df05fa09d404d40138462184400781fb017e0764005800101b61c7c38c874d0e12190c357832f010e118c1d8800502e203e405884ef01fe0682002c00f045d00062ec802103b2003c0fd805d04621844009818d104a099c1e180cd0632000411682551b1200a437186dd0dee0f0c002825702b20ff4299812c802700840ec800f03f602fc118808700ba18440078643104a099c36d86af07860c640b68171032603a401281e903ce004c01782fd020d00be12780cf0089009630886670e4e20946ab8c5107421ae4067850b042500860ec82310c22003c00584750455007600e80bf0016118c3a882271e45007601a81608037002c23181790ea205a200ac03b00b5003e6af800b8016009c01780d7002a0074089800b1b5a03e4007801b082e353400a8058801f003c05f4015801600540358230802b00842a88221002a052c00582c50cd6186200ac00b0226009411883f901ae105c00a81050c46048c010812b0df21bf46838032802b0054005403380e2017c710821b0b520b6c03c402580d6002a010c0e100420094019800b0cbe006c06b81550226369408040338016204c00e4025826e002a010c2c50015003e005802f004d002e01280e101ae002c0b38107001602fc012800f0042184c764810a8043009400781e105ae184c00580bf00360b6c166820f02160b7468980c70209002e068800b006e008400887c31fde0c4c08781c7014602547004025801a0092015ceab045900962ec804701ae184c00d810702160b5409184b10eca1c4400e8113043203fc01280a1020a05547c980070056079407a8230804b059c083901908fa08ba00dc58f004a07b40ec82890246168c0a280070282006c00e815b0242132c03d813d00ca3d046648c29026100960128813001900ae09d8fa6804b003403580ea804707f45f24021806e002c01e401984860014618401581e60b847538c6d01e20aec63883850c623f4c15a400d801602fc02a82310c22003c2d6800d1f5e006402f85930046009401682cd059e08540a4815d002a05840cc899905ae190c3578021053a0a5c07c816f010a0af412380b302690086107805f145a16cc2c981e5070a018418483ce802b0034167815d02920b3410a820f004a08c402f8faf001602fc0198021002a03e414e81e5070a00ac16b8a2d0466082a015c95f12c201dc0bb4015846214242c98611017e00ac0b589610c42132c20b86b5002a3a6c37c8d6f0fee1c0c0c481af036616ec2de8449054603b404e402180660034167815f02920b34107823100be164c7d786110016037401080f902d61a3441f8132804302fc14e81f1107e08842dc80208067002c0b3402d822a003c00682cd042e008c167815f023a058c01d8463004a0064220829d0fb20e1402d8f0107b20f9c0c8402582760532011c0230292006402f800f00aa009400682cd041e08c42c980d5024500ae061895f02d62662011c261001d00861048a2c803302dc007c00b004600ac72e800f175e0064077804f00410066011800f1b96086c0158f591c4216a4054829905521dac6ee85f11615003e011802b001e006414c40219cba086c7ac8cb50b5202a405680e304a607d431240199cba086c7ac85a9015203bc0248020801f008c0158e5d04363d642d480a90016003c00c802d02be024c052803e801f086c71082a90b52003c056804b01cd00ae015888f0016008c10d85a90122008c10d826280573884011c0e100aa06e402f8023004a01541188611001602fc33387330a1236bc10782cd05b608aa011c02301c20154118800b017e08240e2402381c2) (ReplayFast.packedGroup 2 0x84810002000c1648299027e00041648005003200041648007185d001600082c9000e090c1228cda8007000423f800105920a5c14c804f004e002420486ff0cae000c0648207000a39a4039836106a5001e00082c9000211bc00082970532013c01380091fce2994003862906e6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24392 : (runProg 6 (evenMask 217) (s24392,get4 s24392 0) p24392).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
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
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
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
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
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
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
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
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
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
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4337 := (m.poolC true [26, 44] [2] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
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
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6557 := (m.poolC false [27, 46] [57] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  intro h20 h28 h52 h63 h64 h76 h84 h90 h93 h94 h102 h108 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u26 := (R u90 Z1288 90)
  have u29 := (R u93 Z1447 93)
  have u44 := (R u108 Z2242 108)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u89 := (R u121 (R u93 (R u90 Z1268 90) 93) 121)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s24392 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4322,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z943,Z5248,Z943,Z943⟩,⟨Z2064,(R Z6754 u28 28),Z2064,Z2064⟩,(R u57 Z2945 57)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4602,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1217,Z5483,Z1217,Z1217⟩,⟨(R u108 (R u76 Z2288 76) 108),Z7273,(R u108 (R u76 Z2288 76) 108),(R u108 (R u76 Z2288 76) 108)⟩,Z3382⟩,⟨⟨(R u76 Z467 76),(R Z5005 u102 102),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1639,Z5677,Z1639,Z1639⟩,(R u108 Z2499 108),Z3713⟩,⟨⟨(R Z702 u94 94),(R (R Z5136 u20 20) u84 84),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1825,Z5780,Z1825,Z1825⟩,Z2761,Z3947⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4443,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1072,Z5270,Z1072,Z1072⟩,⟨(R u121 Z2115 121),Z6817,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u63 (R u57 Z3030 57) 63)⟩,⟨⟨(R u71 Z320 71),Z4658,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1341,Z5592,Z1341,Z1341⟩,⟨Z2348,Z7454,Z2348,Z2348⟩,Z3441⟩,⟨⟨(R Z514 u12 12),Z5040,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u65 Z1695 65),Z5702,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2560,Z3775⟩,⟨⟨(R u71 Z742 71),(R (R Z5154 u20 20) u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1897,Z5811,Z1897,Z1897⟩,(R u62 Z2790 62),Z4111⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4506,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1124 u94 94),Z5294,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z2187 u122 122),Z6860,(R Z2187 u122 122),(R Z2187 u122 122)⟩,(R u62 Z3193 62)⟩,⟨⟨(R u7 Z337 7),(R (R Z4913 u20 20) u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u76 Z1426 76),Z5623,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u126 Z2393 126),Z7668,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3521⟩,⟨⟨(R u108 (R u76 Z588 76) 108),(R (R Z5069 u20 20) u84 84),(R u108 (R u76 Z588 76) 108),(R u108 (R u76 Z588 76) 108)⟩,⟨Z1752,(R Z5729 u102 102),Z1752,Z1752⟩,Z2658,Z3823⟩,⟨⟨Z788,(R (R Z5173 u20 20) u84 84),Z788,Z788⟩,⟨Z1977,Z5841,Z1977,Z1977⟩,Z2852,(R (R Z4154 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4546 u102 102),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1161 71),Z5448,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u108 Z2271 108),(R Z6995 u28 28),(R u108 Z2271 108),(R u108 Z2271 108)⟩,(R u126 Z3306 126)⟩,⟨⟨(R u71 Z369 71),Z4963,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u93 Z1580 93),(R Z5653 u102 102),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R Z2452 u127 127),(R Z7756 u28 28),(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3642⟩,⟨⟨Z647,(R (R Z5118 u20 20) u84 84),Z647,Z647⟩,⟨Z1794,Z5755,Z1794,Z1794⟩,(R u52 Z2680 52),Z3868⟩,⟨⟨(R u65 Z856 65),Z5214,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u71 Z2019 71),Z6057,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z2907,(R (R Z4184 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4338,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z966 u84 84),Z5254,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z2077 u102 102),Z6772,(R Z2077 u102 102),(R Z2077 u102 102)⟩,(R u121 Z2956 121)⟩,⟨⟨Z268,Z4623,Z268,Z268⟩,⟨Z1228,Z5488,Z1228,Z1228⟩,⟨(R Z2318 u61 61),Z7378,(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3388⟩,⟨⟨Z473,(R Z5010 u102 102),Z473,Z473⟩,⟨Z1650,Z5683,Z1650,Z1650⟩,(R u57 Z2512 57),Z3733⟩,⟨⟨(R u7 Z707 7),(R (R (R Z5141 u20 20) u84 84) u102 102),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u52 Z1834 52),Z5790,(R u52 Z1834 52),(R u52 Z1834 52)⟩,(R Z2769 u125 125),Z4063⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4459,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1082,Z5274,Z1082,Z1082⟩,⟨(R u121 Z2123 121),Z6832,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 Z3046 121)⟩,⟨⟨(R u71 Z325 71),Z4666,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1374,(R Z5601 u102 102),Z1374,Z1374⟩,⟨(R u62 Z2358 62),Z7571,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3452⟩,⟨⟨(R u76 Z522 76),Z5052,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u65 Z1703 65),(R Z5709 u102 102),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R (R Z2608 u116 116) u122 122),Z3782⟩,⟨⟨(R u71 Z751 71),(R (R Z5159 u20 20) u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1919 u102 102),Z5818,(R Z1919 u102 102),(R Z1919 u102 102)⟩,(R u126 Z2807 126),(R (R Z4124 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4519 u102 102),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1129,Z5300,Z1129,Z1129⟩,⟨(R Z2212 u44 44),Z6866,(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R u126 Z3207 126)⟩,⟨⟨(R u7 Z341 7),(R (R Z4917 u20 20) u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u90 (R u76 Z1436 76) 90),Z5628,(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨(R u63 Z2404 63),Z7713,(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3531⟩,⟨⟨Z599,(R (R (R Z5091 u20 20) u84 84) u102 102),Z599,Z599⟩,⟨(R Z1759 u102 102),(R Z5734 u102 102),(R Z1759 u102 102),(R Z1759 u102 102)⟩,(R Z2662 u116 116),Z3829⟩,⟨⟨Z798,(R (R Z5178 u20 20) u84 84),Z798,Z798⟩,⟨(R u7 Z1990 7),Z5848,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z2858,(R (R Z4163 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4562,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u71 Z1169 71),(R Z5461 u102 102),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u108 (R u76 Z2275 76) 108),(R Z7072 u28 28),(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,Z3324⟩,⟨⟨(R u1 Z392 1),Z4982,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1585,(R Z5658 u102 102),Z1585,Z1585⟩,⟨Z2463,Z7782,Z2463,Z2463⟩,Z3651⟩,⟨⟨Z663,(R (R Z5122 u20 20) u84 84),Z663,Z663⟩,⟨Z1805,Z5761,Z1805,Z1805⟩,(R u52 (R Z2690 u20 20) 52),Z3876⟩,⟨⟨Z883,Z5219,Z883,Z883⟩,⟨Z2030,(R Z6557 u28 28),Z2030,Z2030⟩,Z2920,Z4215⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4362,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1044 u29 29),(R Z5260 u102 102),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z2081,Z6786,Z2081,Z2081⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨Z294,Z4635,Z294,Z294⟩,⟨(R Z1233 u84 84),Z5494,(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2330,(R Z7434 u28 28),Z2330,Z2330⟩,Z3415⟩,⟨⟨(R u90 (R u76 Z480 76) 90),Z5019,(R u90 (R u76 Z480 76) 90),(R u90 (R u76 Z480 76) 90)⟩,⟨(R Z1656 u94 94),Z5689,(R Z1656 u94 94),(R Z1656 u94 94)⟩,(R u121 Z2538 121),Z3739⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5145 u20 20) u84 84) u102 102),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u108 Z1849 108),Z5794,(R u108 Z1849 108),(R u108 Z1849 108)⟩,(R u62 Z2774 62),Z4082⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4475,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1102,Z5283,Z1102,Z1102⟩,⟨Z2136,(R Z6843 u28 28),Z2136,Z2136⟩,(R u121 Z3059 121)⟩,⟨⟨(R u71 Z329 71),Z4724,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1388 u89 89),Z5609,(R Z1388 u89 89),(R Z1388 u89 89)⟩,⟨(R u62 Z2365 62),(R Z7596 u28 28),(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3469⟩,⟨⟨Z535,(R (R Z5061 u20 20) u84 84),Z535,Z535⟩,⟨Z1723,(R Z5713 u102 102),Z1723,Z1723⟩,Z2613,Z3800⟩,⟨⟨Z772,(R (R Z5163 u20 20) u84 84),Z772,Z772⟩,⟨Z1925,Z5825,Z1925,Z1925⟩,(R Z2821 u102 102),(R (R Z4139 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4527 u102 102),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1139 7),Z5308,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u108 Z2223 108),(R Z6907 u28 28),(R u108 Z2223 108),(R u108 Z2223 108)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨(R u71 Z361 71),Z4925,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),Z5634,(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨(R u63 Z2413 63),(R Z7738 u28 28),(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3613⟩,⟨⟨(R u93 Z628 93),(R (R Z5095 u20 20) u84 84),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R Z1763 u102 102),(R Z5740 u102 102),(R Z1763 u102 102),(R Z1763 u102 102)⟩,(R u52 Z2667 52),Z3854⟩,⟨⟨(R u76 Z803 76),(R (R Z5183 u20 20) u84 84),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u7 Z1996 7),Z5857,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R Z2873 u127 127),(R (R Z4168 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4575,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u71 Z1175 71),Z5468,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u108 Z2279 108),Z7155,(R u108 Z2279 108),(R u108 Z2279 108)⟩,Z3351⟩,⟨⟨(R u65 Z422 65),Z4988,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1606,Z5666,Z1606,Z1606⟩,⟨(R (R Z2480 u44 44) u64 64),Z7818,(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,Z3672⟩,⟨⟨Z678,(R (R Z5128 u20 20) u84 84),Z678,Z678⟩,⟨Z1815,Z5766,Z1815,Z1815⟩,(R Z2740 u61 61),Z3880⟩,⟨⟨(R u90 Z907 90),Z5237,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z2041,Z6731,Z2041,Z2041⟩,(R Z2927 u116 116),Z4227⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4431,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1056,(R Z5265 u102 102),Z1056,Z1056⟩,⟨(R u57 Z2089 57),Z6811,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u57 Z3020 57)⟩,⟨⟨(R Z298 u102 102),Z4642,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),(R Z5587 u102 102),(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122)⟩,⟨(R Z2344 u125 125),(R Z7447 u28 28),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3425⟩,⟨⟨Z484,Z5032,Z484,Z484⟩,⟨(R u1 Z1672 1),Z5696,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u121 Z2547 121),Z3759⟩,⟨⟨(R u7 Z725 7),(R (R Z5150 u20 20) u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u108 Z1862 108),Z5804,(R u108 Z1862 108),(R u108 Z1862 108)⟩,(R u62 Z2783 62),Z4091⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4491,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1109,Z5288,Z1109,Z1109⟩,⟨Z2161,Z6853,Z2161,Z2161⟩,(R (R (R Z3094 u28 28) u44 44) u64 64)⟩,⟨⟨(R u71 Z333 71),(R (R Z4909 u20 20) u84 84),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1393 u89 89),Z5614,(R Z1393 u89 89),(R Z1393 u89 89)⟩,⟨(R u126 Z2380 126),Z7622,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3505⟩,⟨⟨(R u108 (R u76 Z581 76) 108),(R (R Z5065 u20 20) u84 84),(R u108 (R u76 Z581 76) 108),(R u108 (R u76 Z581 76) 108)⟩,⟨Z1736,(R Z5723 u102 102),Z1736,Z1736⟩,Z2632,Z3806⟩,⟨⟨(R Z780 u12 12),(R (R Z5168 u20 20) u84 84),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1945,Z5832,Z1945,Z1945⟩,(R u63 Z2836 63),(R (R (R Z4147 u20 20) u84 84) u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4532 u102 102),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1146 7),Z5441,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2235,Z6939,Z2235,Z2235⟩,(R u126 Z3302 126)⟩,⟨⟨(R u71 Z365 71),Z4933,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u62 Z1520 62),Z5641,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2429,(R Z7747 u28 28),Z2429,Z2429⟩,Z3618⟩,⟨⟨(R u93 Z637 93),(R (R Z5100 u20 20) u84 84),(R u93 Z637 93),(R u93 Z637 93)⟩,⟨Z1787,(R Z5747 u102 102),Z1787,Z1787⟩,(R u52 Z2672 52),Z3861⟩,⟨⟨(R u65 Z840 65),(R (R Z5188 u20 20) u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u71 Z2012 71),Z5864,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z2878,(R (R Z4178 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4590,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1202,Z5475,Z1202,Z1202⟩,⟨(R u108 (R u76 Z2284 76) 108),Z7220,(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,Z3359⟩,⟨⟨Z440,Z4995,Z440,Z440⟩,⟨(R Z1630 u64 64),Z5672,(R Z1630 u64 64),(R Z1630 u64 64)⟩,(R u108 Z2491 108),Z3707⟩,⟨⟨Z683,(R (R Z5132 u20 20) u84 84),Z683,Z683⟩,⟨Z1819,Z5772,Z1819,Z1819⟩,(R Z2745 u61 61),Z3884⟩,⟨⟨(R Z913 u84 84),Z5243,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z2047,Z6741,Z2047,Z2047⟩,(R u57 Z2935 57),Z4240⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4330,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z958,Z5250,Z958,Z958⟩,⟨Z2073,Z6756,Z2073,Z2073⟩,(R u57 Z2947 57)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4607,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1222,Z5484,Z1222,Z1222⟩,⟨(R u108 Z2289 108),Z7275,(R u108 Z2289 108),(R u108 Z2289 108)⟩,Z3384⟩,⟨⟨(R u90 (R u76 Z469 76) 90),(R Z5006 u102 102),(R u90 (R u76 Z469 76) 90),(R u90 (R u76 Z469 76) 90)⟩,⟨Z1640,Z5678,Z1640,Z1640⟩,Z2504,Z3716⟩,⟨⟨(R Z703 u94 94),(R (R (R Z5138 u20 20) u84 84) u102 102),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u52 Z1828 52),Z5783,(R u52 Z1828 52),(R u52 Z1828 52)⟩,Z2764,(R (R Z4050 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4447,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1076,Z5271,Z1076,Z1076⟩,⟨(R u121 Z2117 121),Z6821,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u63 (R u57 Z3031 57) 63)⟩,⟨⟨(R u71 Z321 71),Z4659,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1353,Z5596,Z1353,Z1353⟩,⟨(R u62 Z2351 62),Z7455,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3445⟩,⟨⟨(R Z515 u12 12),Z5043,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u65 Z1698 65),Z5703,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2585,Z3776⟩,⟨⟨(R u71 Z745 71),(R (R Z5155 u20 20) u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1908,Z5812,Z1908,Z1908⟩,(R u62 Z2792 62),Z4114⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4514 u102 102),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1126 u94 94),Z5295,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2189,Z6862,Z2189,Z2189⟩,(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩,⟨⟨(R u7 Z338 7),(R (R Z4914 u20 20) u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u76 Z1430 76),Z5625,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R Z2396 u102 102),Z7672,(R Z2396 u102 102),(R Z2396 u102 102)⟩,Z3524⟩,⟨⟨(R u108 (R u76 Z591 76) 108),(R (R Z5070 u20 20) u84 84),(R u108 (R u76 Z591 76) 108),(R u108 (R u76 Z591 76) 108)⟩,⟨Z1753,(R Z5730 u102 102),Z1753,Z1753⟩,Z2659,Z3824⟩,⟨⟨(R u76 Z790 76),(R (R Z5174 u20 20) u84 84),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u7 Z1984 7),Z5844,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z2854,(R (R Z4158 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4554,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1163 71),Z5452,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u108 (R u76 Z2272 76) 108),(R Z7000 u28 28),(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,(R Z3315 u127 127)⟩,⟨⟨(R u71 Z370 71),Z4964,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u93 Z1581 93),(R Z5655 u102 102),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R Z2453 u127 127),(R Z7767 u28 28),(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3645⟩,⟨⟨Z652,(R (R Z5119 u20 20) u84 84),Z652,Z652⟩,⟨Z1797,Z5756,Z1797,Z1797⟩,(R u52 Z2683 52),Z3873⟩,⟨⟨(R Z859 u89 89),Z5215,(R Z859 u89 89),(R Z859 u89 89)⟩,⟨(R u71 Z2021 71),Z6497,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z2908,Z4206⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4339,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z967 u84 84),Z5255,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z2078 u102 102),Z6774,(R Z2078 u102 102),(R Z2078 u102 102)⟩,(R u121 Z2961 121)⟩,⟨⟨Z269,Z4624,Z269,Z269⟩,⟨(R Z1229 u84 84),Z5489,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2319 u61 61),(R Z7413 u28 28),(R Z2319 u61 61),(R Z2319 u61 61)⟩,Z3390⟩,⟨⟨(R u90 Z476 90),Z5014,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R Z1653 u94 94),Z5684,(R Z1653 u94 94),(R Z1653 u94 94)⟩,(R u57 Z2516 57),Z3735⟩,⟨⟨(R u7 Z710 7),(R (R (R Z5142 u20 20) u84 84) u102 102),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u52 Z1837 52),Z5791,(R u52 Z1837 52),(R u52 Z1837 52)⟩,(R Z2770 u125 125),Z4071⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4462,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1098,Z5275,Z1098,Z1098⟩,⟨(R u121 Z2125 121),Z6834,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 Z3047 121)⟩,⟨⟨(R u71 Z326 71),Z4679,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1376,(R Z5604 u102 102),Z1376,Z1376⟩,⟨(R u62 Z2360 62),(R Z7588 u28 28),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3455⟩,⟨⟨(R u76 Z523 76),Z5054,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R u65 Z1704 65),(R Z5710 u102 102),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R (R Z2610 u116 116) u122 122),Z3793⟩,⟨⟨Z758,(R (R Z5160 u20 20) u84 84),Z758,Z758⟩,⟨(R Z1920 u102 102),Z5821,(R Z1920 u102 102),(R Z1920 u102 102)⟩,(R u126 Z2809 126),(R (R Z4130 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4523 u102 102),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1132 7),Z5301,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2213 u44 44),Z6868,(R Z2213 u44 44),(R Z2213 u44 44)⟩,(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩,⟨⟨(R u7 Z342 7),(R (R Z4918 u20 20) u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u93 Z1487 93),Z5629,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u63 Z2407 63),Z7722,(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3534⟩,⟨⟨(R Z620 u29 29),(R (R Z5092 u20 20) u84 84),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R Z1760 u102 102),(R Z5735 u102 102),(R Z1760 u102 102),(R Z1760 u102 102)⟩,(R Z2663 u116 116),Z3830⟩,⟨⟨Z799,(R (R Z5179 u20 20) u84 84),Z799,Z799⟩,⟨(R u7 Z1992 7),Z5850,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z2863,(R (R Z4165 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4566,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u71 Z1171 71),(R Z5462 u102 102),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u108 Z2276 108),(R Z7130 u28 28),(R u108 Z2276 108),(R u108 Z2276 108)⟩,Z3326⟩,⟨⟨(R u1 Z398 1),Z4983,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u93 Z1590 93),(R Z5659 u102 102),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R Z2475 u44 44) u64 64),Z7784,(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,Z3663⟩,⟨⟨Z675,(R (R Z5124 u20 20) u84 84),Z675,Z675⟩,⟨Z1808,Z5762,Z1808,Z1808⟩,(R u52 (R Z2691 u20 20) 52),Z3877⟩,⟨⟨(R u90 Z895 90),Z5220,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z2032,Z6723,Z2032,Z2032⟩,Z2924,Z4218⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4422,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1049 u29 29),(R Z5261 u102 102),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R Z2082 u102 102),Z6788,(R Z2082 u102 102),(R Z2082 u102 102)⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R Z295 u102 102),Z4638,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R Z1234 u84 84),Z5497,(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2336,Z7437,Z2336,Z2336⟩,Z3417⟩,⟨⟨(R u76 Z481 76),Z5021,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R Z1658 u94 94),Z5690,(R Z1658 u94 94),(R Z1658 u94 94)⟩,(R u121 Z2541 121),Z3741⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5146 u20 20) u84 84) u102 102),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u108 Z1855 108),Z5797,(R u108 Z1855 108),(R u108 Z1855 108)⟩,(R u62 Z2777 62),Z4083⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4478,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1103,Z5285,Z1103,Z1103⟩,⟨Z2145,(R Z6845 u28 28),Z2145,Z2145⟩,(R u121 Z3060 121)⟩,⟨⟨(R u71 Z330 71),(R (R Z4904 u20 20) u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1389 u89 89),Z5610,(R Z1389 u89 89),(R Z1389 u89 89)⟩,⟨(R u62 Z2367 62),Z7612,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3470⟩,⟨⟨(R u76 Z573 76),(R (R (R Z5062 u20 20) u84 84) u102 102),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1724,(R Z5714 u102 102),Z1724,Z1724⟩,(R u52 Z2619 52),Z3801⟩,⟨⟨Z773,(R (R Z5165 u20 20) u84 84),Z773,Z773⟩,⟨Z1928,Z5826,Z1928,Z1928⟩,Z2825,(R (R Z4142 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4528 u102 102),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1141 7),Z5310,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2230,Z6925,Z2230,Z2230⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨(R u71 Z362 71),Z4928,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),Z5635,(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125)⟩,⟨(R u63 Z2415 63),(R Z7741 u28 28),(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3615⟩,⟨⟨(R u93 Z631 93),(R (R Z5096 u20 20) u84 84),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R Z1764 u102 102),(R Z5741 u102 102),(R Z1764 u102 102),(R Z1764 u102 102)⟩,(R u52 Z2668 52),Z3858⟩,⟨⟨Z808,(R (R Z5184 u20 20) u84 84),Z808,Z808⟩,⟨(R u7 Z1997 7),Z5858,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R Z2875 u127 127),(R (R Z4170 u20 20) u84 84)⟩⟩,⟨⟨⟨Z194,Z4579,Z194,Z194⟩,⟨Z1182,Z5469,Z1182,Z1182⟩,⟨(R u108 Z2280 108),(R Z7178 u28 28),(R u108 Z2280 108),(R u108 Z2280 108)⟩,Z3352⟩,⟨⟨(R u65 Z424 65),Z4989,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1614,Z5668,Z1614,Z1614⟩,⟨(R u108 Z2485 108),Z7820,(R u108 Z2485 108),(R u108 Z2485 108)⟩,Z3675⟩,⟨⟨Z679,(R (R Z5129 u20 20) u84 84),Z679,Z679⟩,⟨Z1816,Z5769,Z1816,Z1816⟩,(R Z2741 u61 61),Z3881⟩,⟨⟨(R u90 Z908 90),Z5239,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z2042,Z6735,Z2042,Z2042⟩,(R Z2929 u116 116),Z4231⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4435,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u93 Z1058 93),(R Z5266 u102 102),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u57 Z2095 57),Z6812,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u57 Z3021 57)⟩,⟨⟨(R u7 Z317 7),Z4650,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R u90 (R Z1338 u89 89) 90) u122 122),Z5588,(R (R u90 (R Z1338 u89 89) 90) u122 122),(R (R u90 (R Z1338 u89 89) 90) u122 122)⟩,⟨(R Z2345 u125 125),(R Z7448 u28 28),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3427⟩,⟨⟨(R u90 Z485 90),Z5034,(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R u65 Z1689 65),Z5698,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u121 Z2548 121),Z3760⟩,⟨⟨(R u71 Z733 71),(R (R Z5151 u20 20) u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1867 u116 116),Z5805,(R Z1867 u116 116),(R Z1867 u116 116)⟩,(R u62 Z2786 62),Z4095⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4494,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1112,Z5289,Z1112,Z1112⟩,⟨(R Z2162 u44 44),Z6856,(R Z2162 u44 44),(R Z2162 u44 44)⟩,(R u108 Z3107 108)⟩,⟨⟨Z334,(R (R (R Z4910 u20 20) u84 84) u102 102),Z334,Z334⟩,⟨(R u90 Z1421 90),Z5615,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u126 Z2384 126),Z7636,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3506⟩,⟨⟨(R u76 Z584 76),(R (R Z5066 u20 20) u84 84),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1740,(R Z5725 u102 102),Z1740,Z1740⟩,Z2651,Z3808⟩,⟨⟨(R Z783 u12 12),(R (R Z5169 u20 20) u84 84),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1948,Z5833,Z1948,Z1948⟩,(R u63 Z2839 63),(R (R Z4150 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4539 u102 102),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1148 7),(R Z5443 u102 102),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2241,Z6976,Z2241,Z2241⟩,(R u126 Z3303 126)⟩,⟨⟨(R u71 Z366 71),Z4934,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1553,Z5647,Z1553,Z1553⟩,⟨Z2438,(R Z7749 u28 28),Z2438,Z2438⟩,Z3619⟩,⟨⟨Z638,(R (R Z5115 u20 20) u84 84),Z638,Z638⟩,⟨Z1788,(R Z5748 u102 102),Z1788,Z1788⟩,(R u52 Z2674 52),Z3863⟩,⟨⟨(R u65 Z843 65),(R (R Z5190 u20 20) u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u71 Z2013 71),Z5866,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u52 Z2884 52),(R (R Z4180 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4594,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1205 u20 20),Z5478,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u108 Z2285 108),(R Z7250 u28 28),(R u108 Z2285 108),(R u108 Z2285 108)⟩,Z3372⟩,⟨⟨(R (R Z461 u12 12) u26 26),Z4996,(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨(R (R Z1631 u28 28) u64 64),Z5673,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,(R u108 Z2493 108),Z3708⟩,⟨⟨Z685,(R (R Z5133 u20 20) u84 84),Z685,Z685⟩,⟨(R u52 Z1821 52),Z5775,(R u52 Z1821 52),(R u52 Z1821 52)⟩,Z2746,Z3885⟩,⟨⟨(R Z938 u20 20),Z5244,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2048,Z6743,Z2048,Z2048⟩,(R u57 Z2936 57),Z4243⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4334,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z961,Z5251,Z961,Z961⟩,⟨Z2075,Z6757,Z2075,Z2075⟩,(R (R u57 Z2948 57) u61 61)⟩,⟨⟨Z247,Z4614,Z247,Z247⟩,⟨Z1223,Z5485,Z1223,Z1223⟩,⟨Z2295,Z7300,Z2295,Z2295⟩,Z3385⟩,⟨⟨(R u76 Z470 76),(R Z5007 u102 102),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1641,Z5680,Z1641,Z1641⟩,Z2507,Z3719⟩,⟨⟨(R Z704 u94 94),(R (R (R Z5139 u20 20) u84 84) u102 102),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u52 Z1830 52),Z5784,(R u52 Z1830 52),(R u52 Z1830 52)⟩,(R Z2766 u125 125),(R (R Z4051 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4450,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1078,Z5272,Z1078,Z1078⟩,⟨(R u121 Z2119 121),Z6822,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u57 Z3032 57)⟩,⟨⟨(R u71 Z322 71),Z4662,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1358,(R Z5598 u102 102),Z1358,Z1358⟩,⟨(R u62 Z2354 62),Z7469,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3446⟩,⟨⟨(R Z517 u12 12),Z5044,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u65 Z1700 65),Z5705,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2596,Z3778⟩,⟨⟨(R u71 Z746 71),(R (R Z5157 u20 20) u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1911,Z5814,Z1911,Z1911⟩,(R u126 Z2800 126),(R (R Z4122 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4515 u102 102),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1127 u94 94),Z5296,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2207,Z6863,Z2207,Z2207⟩,(R u126 Z3201 126)⟩,⟨⟨(R u7 Z339 7),(R (R Z4915 u20 20) u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u90 (R u76 Z1432 76) 90),Z5626,(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨Z2401,Z7677,Z2401,Z2401⟩,Z3528⟩,⟨⟨(R u108 (R u76 Z592 76) 108),(R (R Z5071 u20 20) u84 84),(R u108 (R u76 Z592 76) 108),(R u108 (R u76 Z592 76) 108)⟩,⟨Z1754,(R Z5732 u102 102),Z1754,Z1754⟩,(R Z2660 u116 116),Z3826⟩,⟨⟨(R u76 Z795 76),(R (R Z5175 u20 20) u84 84),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u7 Z1986 7),Z5845,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z2855,(R (R Z4161 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4558,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1165 71),(R Z5456 u102 102),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u108 Z2273 108),Z7009,(R u108 Z2273 108),(R u108 Z2273 108)⟩,Z3318⟩,⟨⟨Z386,Z4979,Z386,Z386⟩,⟨(R u93 Z1582 93),(R Z5656 u102 102),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2454,Z7777,Z2454,Z2454⟩,Z3647⟩,⟨⟨Z653,(R (R Z5120 u20 20) u84 84),Z653,Z653⟩,⟨Z1799,Z5758,Z1799,Z1799⟩,(R u52 Z2687 52),Z3874⟩,⟨⟨Z864,Z5216,Z864,Z864⟩,⟨(R u71 Z2022 71),Z6513,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z2912,(R Z4211 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4342,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z969,Z5256,Z969,Z969⟩,⟨(R Z2079 u102 102),(R Z6783 u28 28),(R Z2079 u102 102),(R Z2079 u102 102)⟩,(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125)⟩,⟨⟨Z287,Z4627,Z287,Z287⟩,⟨(R Z1230 u84 84),Z5491,(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R Z2320 u61 61),Z7416,(R Z2320 u61 61),(R Z2320 u61 61)⟩,Z3412⟩,⟨⟨(R u76 Z477 76),Z5015,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R Z1654 u94 94),Z5685,(R Z1654 u94 94),(R Z1654 u94 94)⟩,(R u57 Z2518 57),Z3737⟩,⟨⟨(R u7 Z713 7),(R (R (R Z5143 u20 20) u84 84) u102 102),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1845,Z5792,Z1845,Z1845⟩,(R Z2771 u125 125),Z4075⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4470 u102 102),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1100,Z5277,Z1100,Z1100⟩,⟨(R u121 Z2126 121),(R Z6840 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u121 Z3048 121)⟩,⟨⟨(R u71 Z327 71),Z4683,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1385,(R Z5605 u102 102),Z1385,Z1385⟩,⟨(R u62 Z2362 62),(R Z7590 u28 28),(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3456⟩,⟨⟨(R u76 Z525 76),(R (R Z5058 u20 20) u84 84),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1706,(R Z5711 u102 102),Z1706,Z1706⟩,(R Z2611 u122 122),Z3795⟩,⟨⟨Z761,(R (R Z5161 u20 20) u84 84),Z761,Z761⟩,⟨(R Z1921 u102 102),Z5823,(R Z1921 u102 102),(R Z1921 u102 102)⟩,(R u126 Z2813 126),(R (R Z4131 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4524 u102 102),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1135 7),Z5304,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u108 Z2217 108),Z6869,(R u108 Z2217 108),(R u108 Z2217 108)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨(R u7 Z343 7),(R (R Z4919 u20 20) u84 84),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),Z5630,(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125)⟩,⟨(R u63 Z2409 63),Z7724,(R u63 Z2409 63),(R u63 Z2409 63)⟩,Z3545⟩,⟨⟨Z621,(R (R Z5093 u20 20) u84 84),Z621,Z621⟩,⟨(R Z1761 u102 102),(R Z5736 u102 102),(R Z1761 u102 102),(R Z1761 u102 102)⟩,(R Z2664 u116 116),Z3833⟩,⟨⟨Z800,(R (R Z5180 u20 20) u84 84),Z800,Z800⟩,⟨(R u7 Z1993 7),Z5853,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z2864,(R (R Z4166 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z4567,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R u71 Z1172 71),Z5465,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u108 (R u76 Z2277 76) 108),Z7145,(R u108 (R u76 Z2277 76) 108),(R u108 (R u76 Z2277 76) 108)⟩,Z3335⟩,⟨⟨(R u1 Z401 1),Z4984,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u93 Z1591 93),(R Z5660 u102 102),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R (R Z2477 u44 44) u64 64),Z7788,(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,Z3670⟩,⟨⟨Z676,(R (R Z5125 u20 20) u84 84),Z676,Z676⟩,⟨Z1813,Z5764,Z1813,Z1813⟩,Z2719,Z3878⟩,⟨⟨Z897,Z5235,Z897,Z897⟩,⟨Z2035,Z6724,Z2035,Z2035⟩,(R Z2925 u116 116),Z4222⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4423,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u93 Z1051 93),(R Z5262 u102 102),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z2083,Z6806,Z2083,Z2083⟩,Z3018⟩,⟨⟨(R Z296 u102 102),Z4639,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u90 Z1328 90),Z5504,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2339,(R Z7445 u28 28),Z2339,Z2339⟩,Z3422⟩,⟨⟨(R u90 (R u76 Z482 76) 90),Z5027,(R u90 (R u76 Z482 76) 90),(R u90 (R u76 Z482 76) 90)⟩,⟨Z1659,Z5691,Z1659,Z1659⟩,(R u121 Z2542 121),Z3756⟩,⟨⟨(R u7 Z722 7),(R (R Z5148 u20 20) u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1857,Z5800,Z1857,Z1857⟩,(R u62 Z2780 62),Z4086⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4486,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1105,Z5286,Z1105,Z1105⟩,⟨(R Z2157 u44 44),(R Z6847 u28 28),(R Z2157 u44 44),(R Z2157 u44 44)⟩,(R Z3069 u127 127)⟩,⟨⟨(R u71 Z331 71),(R (R Z4906 u20 20) u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1390 u89 89),Z5611,(R Z1390 u89 89),(R Z1390 u89 89)⟩,⟨(R u62 Z2368 62),Z7613,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3471⟩,⟨⟨(R u108 (R u76 Z576 76) 108),(R (R Z5063 u20 20) u84 84),(R u108 (R u76 Z576 76) 108),(R u108 (R u76 Z576 76) 108)⟩,⟨Z1726,(R Z5715 u102 102),Z1726,Z1726⟩,(R u52 Z2620 52),Z3803⟩,⟨⟨Z774,(R (R Z5166 u20 20) u84 84),Z774,Z774⟩,⟨Z1931,Z5829,Z1931,Z1931⟩,(R u63 Z2827 63),(R (R (R Z4145 u20 20) u84 84) u102 102)⟩⟩,⟨⟨⟨Z88,(R Z4530 u102 102),Z88,Z88⟩,⟨(R u7 Z1143 7),Z5437,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2232,Z6926,Z2232,Z2232⟩,(R u63 (R Z3237 u61 61) 63)⟩,⟨⟨(R u71 Z363 71),Z4930,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u62 Z1515 62),Z5636,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u63 Z2417 63),(R Z7742 u28 28),(R u63 Z2417 63),(R u63 Z2417 63)⟩,Z3616⟩,⟨⟨Z632,(R (R Z5097 u20 20) u84 84),Z632,Z632⟩,⟨Z1765,(R Z5743 u102 102),Z1765,Z1765⟩,(R u52 Z2669 52),Z3859⟩,⟨⟨(R u1 Z814 1),(R (R Z5185 u20 20) u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u71 Z2007 71),Z5860,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R Z2876 u127 127),(R (R Z4171 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4581,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1196,Z5471,Z1196,Z1196⟩,⟨(R u108 (R u76 Z2281 76) 108),(R Z7192 u28 28),(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,Z3353⟩,⟨⟨(R u65 Z431 65),(R Z4991 u102 102),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1628 u28 28) u64 64),Z5669,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u108 Z2487 108),Z7834,(R u108 Z2487 108),(R u108 Z2487 108)⟩,Z3677⟩,⟨⟨Z680,(R (R Z5130 u20 20) u84 84),Z680,Z680⟩,⟨Z1817,Z5770,Z1817,Z1817⟩,(R Z2743 u61 61),Z3882⟩,⟨⟨Z909,Z5240,Z909,Z909⟩,⟨Z2044,(R Z6738 u28 28),Z2044,Z2044⟩,(R Z2930 u116 116),Z4232⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4438,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u93 Z1064 93),Z5268,(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R u57 Z2099 57),Z6813,(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u71 Z318 71),Z4651,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122),Z5590,(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122)⟩,⟨(R Z2346 u125 125),(R Z7450 u28 28),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3428⟩,⟨⟨(R u90 Z486 90),Z5036,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R u65 Z1692 65),Z5699,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u121 Z2550 121),Z3762⟩,⟨⟨(R u71 Z739 71),(R (R Z5152 u20 20) u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1871,Z5807,Z1871,Z1871⟩,(R u62 Z2787 62),Z4099⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4498,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1114,Z5290,Z1114,Z1114⟩,⟨(R u108 Z2173 108),Z6857,(R u108 Z2173 108),(R u108 Z2173 108)⟩,(R (R Z3119 u116 116) u122 122)⟩,⟨⟨(R u7 Z335 7),(R (R Z4911 u20 20) u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u90 (R u76 Z1423 76) 90),Z5617,(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨(R u126 Z2386 126),(R Z7649 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3517⟩,⟨⟨(R u108 (R u76 Z585 76) 108),(R (R Z5067 u20 20) u84 84),(R u108 (R u76 Z585 76) 108),(R u108 (R u76 Z585 76) 108)⟩,⟨Z1741,(R Z5727 u102 102),Z1741,Z1741⟩,Z2655,Z3809⟩,⟨⟨(R u76 Z785 76),(R (R Z5170 u20 20) u84 84),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1949,Z5835,Z1949,Z1949⟩,(R u63 Z2840 63),(R (R Z4151 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4540 u102 102),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1149 7),Z5444,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u108 Z2269 108),(R Z6993 u28 28),(R u108 Z2269 108),(R u108 Z2269 108)⟩,(R u126 Z3304 126)⟩,⟨⟨(R u71 Z367 71),Z4935,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u63 Z1560 63),Z5648,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2440,(R Z7751 u28 28),Z2440,Z2440⟩,Z3620⟩,⟨⟨(R u93 Z641 93),(R (R (R Z5116 u20 20) u84 84) u102 102),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1791,(R Z5750 u102 102),Z1791,Z1791⟩,(R u52 Z2677 52),Z3864⟩,⟨⟨(R u65 Z847 65),(R Z5211 u102 102),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u71 Z2016 71),Z5869,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u52 Z2885 52),(R (R Z4182 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4595,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1207 u20 20),Z5479,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u108 (R u76 Z2286 76) 108),(R Z7256 u28 28),(R u108 (R u76 Z2286 76) 108),(R u108 (R u76 Z2286 76) 108)⟩,Z3373⟩,⟨⟨(R Z462 u12 12),Z5000,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R (R Z1632 u28 28) u64 64),Z5674,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,(R u108 Z2497 108),Z3710⟩,⟨⟨(R Z699 u94 94),(R (R Z5134 u20 20) u84 84),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1822,Z5776,Z1822,Z1822⟩,Z2757,Z3886⟩,⟨⟨(R Z940 u20 20),Z5245,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2055,Z6745,Z2055,Z2055⟩,(R u57 Z2939 57),Z4246⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4337,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z964 u84 84),Z5252,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2076,Z6759,Z2076,Z2076⟩,(R u121 Z2955 121)⟩,⟨⟨Z267,Z4622,Z267,Z267⟩,⟨Z1224,Z5486,Z1224,Z1224⟩,⟨(R Z2316 u61 61),(R Z7343 u28 28),(R Z2316 u61 61),(R Z2316 u61 61)⟩,Z3386⟩,⟨⟨(R u90 Z472 90),(R Z5009 u102 102),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨Z1642,Z5681,Z1642,Z1642⟩,(R u57 Z2509 57),Z3722⟩,⟨⟨Z705,(R (R (R Z5140 u20 20) u84 84) u102 102),Z705,Z705⟩,⟨Z1831,Z5786,Z1831,Z1831⟩,(R Z2767 u125 125),(R (R Z4052 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4455,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1079,Z5273,Z1079,Z1079⟩,⟨(R u121 Z2121 121),Z6831,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u57 Z3033 57)⟩,⟨⟨(R u71 Z324 71),Z4663,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1372,(R Z5600 u102 102),Z1372,Z1372⟩,⟨(R u62 Z2356 62),Z7547,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3451⟩,⟨⟨(R u76 Z520 76),Z5045,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R u65 Z1701 65),(R Z5708 u102 102),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R (R Z2607 u116 116) u122 122),Z3780⟩,⟨⟨(R u71 Z748 71),(R (R Z5158 u20 20) u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1914,Z5817,Z1914,Z1914⟩,(R u126 Z2803 126),(R (R Z4123 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4518 u102 102),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1128 u94 94),Z5299,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z2210 u44 44),Z6864,(R Z2210 u44 44),(R Z2210 u44 44)⟩,(R u126 Z3202 126)⟩,⟨⟨(R u7 Z340 7),(R (R Z4916 u20 20) u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u90 Z1433 90),Z5627,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2402,Z7698,Z2402,Z2402⟩,Z3530⟩,⟨⟨(R u76 Z593 76),(R (R Z5090 u20 20) u84 84),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1758,(R Z5733 u102 102),Z1758,Z1758⟩,(R Z2661 u116 116),Z3827⟩,⟨⟨(R u76 Z797 76),(R (R Z5176 u20 20) u84 84),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u7 Z1987 7),Z5847,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z2857,(R (R Z4162 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z4559,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u71 Z1167 71),(R Z5458 u102 102),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u108 Z2274 108),Z7017,(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3321⟩,⟨⟨(R u1 Z389 1),Z4981,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1584,(R Z5657 u102 102),Z1584,Z1584⟩,⟨Z2458,Z7779,Z2458,Z2458⟩,Z3649⟩,⟨⟨Z657,(R (R Z5121 u20 20) u84 84),Z657,Z657⟩,⟨Z1802,Z5759,Z1802,Z1802⟩,(R u52 (R Z2689 u20 20) 52),Z3875⟩,⟨⟨Z871,Z5217,Z871,Z871⟩,⟨(R u71 Z2023 71),Z6529,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z2914,(R Z4212 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4350,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1023,(R Z5258 u102 102),Z1023,Z1023⟩,⟨(R Z2080 u102 102),Z6785,(R Z2080 u102 102),(R Z2080 u102 102)⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨Z290,Z4634,Z290,Z290⟩,⟨(R Z1231 u84 84),Z5492,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R Z2321 u61 61),Z7427,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3413⟩,⟨⟨(R u90 (R u76 Z478 76) 90),Z5016,(R u90 (R u76 Z478 76) 90),(R u90 (R u76 Z478 76) 90)⟩,⟨(R Z1655 u94 94),Z5687,(R Z1655 u94 94),(R Z1655 u94 94)⟩,(R u121 Z2535 121),Z3738⟩,⟨⟨(R u7 Z714 7),(R (R (R Z5144 u20 20) u84 84) u102 102),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u108 Z1846 108),Z5793,(R u108 Z1846 108),(R u108 Z1846 108)⟩,Z2772,(R Z4079 u102 102)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4474,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1101,Z5279,Z1101,Z1101⟩,⟨(R u121 Z2128 121),(R Z6841 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u121 Z3058 121)⟩,⟨⟨(R u71 Z328 71),Z4711,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1386,(R Z5606 u102 102),Z1386,Z1386⟩,⟨(R u62 Z2364 62),(R Z7594 u28 28),(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3458⟩,⟨⟨(R u76 Z529 76),(R (R Z5060 u20 20) u84 84),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1712,(R Z5712 u102 102),Z1712,Z1712⟩,(R (R Z2612 u116 116) u122 122),Z3799⟩,⟨⟨Z762,(R (R Z5162 u20 20) u84 84),Z762,Z762⟩,⟨(R Z1922 u102 102),Z5824,(R Z1922 u102 102),(R Z1922 u102 102)⟩,(R u126 Z2816 126),(R (R Z4138 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4526 u102 102),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1137 7),Z5307,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u108 Z2220 108),Z6875,(R u108 Z2220 108),(R u108 Z2220 108)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨(R u7 Z344 7),Z4922,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),Z5633,(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125)⟩,⟨(R u63 Z2411 63),(R Z7734 u28 28),(R u63 Z2411 63),(R u63 Z2411 63)⟩,Z3550⟩,⟨⟨Z626,(R (R Z5094 u20 20) u84 84),Z626,Z626⟩,⟨Z1762,(R Z5739 u102 102),Z1762,Z1762⟩,Z2665,Z3837⟩,⟨⟨(R u76 Z801 76),(R (R Z5181 u20 20) u84 84),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u7 Z1995 7),Z5855,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R Z2872 u127 127),(R (R Z4167 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4574,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u71 Z1174 71),Z5467,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u108 (R u76 Z2278 76) 108),Z7153,(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,Z3337⟩,⟨⟨(R u65 Z418 65),Z4985,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1604 u127 127),(R Z5661 u102 102),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R Z2478 u64 64),Z7798,(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3671⟩,⟨⟨Z677,(R (R (R Z5127 u20 20) u84 84) u102 102),Z677,Z677⟩,⟨Z1814,Z5765,Z1814,Z1814⟩,Z2735,Z3879⟩,⟨⟨(R u90 Z899 90),(R Z5236 u102 102),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z2036,Z6726,Z2036,Z2036⟩,(R Z2926 u116 116),Z4223⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4427 u102 102),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u93 Z1054 93),(R Z5264 u102 102),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u57 Z2086 57),Z6810,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u63 (R u57 Z3019 57) 63)⟩,⟨⟨(R Z297 u102 102),Z4641,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),Z5506,(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122)⟩,⟨(R Z2342 u125 125),(R Z7446 u28 28),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3424⟩,⟨⟨(R u90 Z483 90),Z5030,(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R u1 Z1663 1),Z5694,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u121 Z2544 121),Z3758⟩,⟨⟨(R u7 Z723 7),(R (R Z5149 u20 20) u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u108 Z1859 108),Z5803,(R u108 Z1859 108),(R u108 Z1859 108)⟩,(R u62 Z2781 62),Z4087⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4490,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1108,Z5287,Z1108,Z1108⟩,⟨(R Z2159 u44 44),Z6849,(R Z2159 u44 44),(R Z2159 u44 44)⟩,Z3071⟩,⟨⟨(R u71 Z332 71),(R (R Z4908 u20 20) u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1391 u89 89),Z5613,(R Z1391 u89 89),(R Z1391 u89 89)⟩,⟨(R u126 Z2377 126),Z7617,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3498⟩,⟨⟨(R u108 (R u76 Z579 76) 108),(R (R Z5064 u20 20) u84 84),(R u108 (R u76 Z579 76) 108),(R u108 (R u76 Z579 76) 108)⟩,⟨Z1729,(R Z5718 u102 102),Z1729,Z1729⟩,(R u52 Z2623 52),Z3805⟩,⟨⟨(R Z779 u12 12),(R (R Z5167 u20 20) u84 84),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1937,Z5830,Z1937,Z1937⟩,(R u63 Z2830 63),(R (R (R Z4146 u20 20) u84 84) u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4531 u102 102),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1145 7),Z5440,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2233,(R Z6936 u28 28),Z2233,Z2233⟩,(R u126 Z3301 126)⟩,⟨⟨(R u71 Z364 71),Z4931,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u62 Z1516 62),Z5640,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2428,(R Z7743 u28 28),Z2428,Z2428⟩,Z3617⟩,⟨⟨(R u93 Z635 93),(R (R Z5099 u20 20) u84 84),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨Z1773,(R Z5744 u102 102),Z1773,Z1773⟩,(R u52 Z2671 52),Z3860⟩,⟨⟨(R u1 Z823 1),(R (R Z5187 u20 20) u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u71 Z2010 71),Z5863,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R Z2877 u127 127),(R (R Z4175 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4582,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1197,Z5473,Z1197,Z1197⟩,⟨(R u108 (R u76 Z2283 76) 108),Z7195,(R u108 (R u76 Z2283 76) 108),(R u108 (R u76 Z2283 76) 108)⟩,Z3357⟩,⟨⟨(R Z436 u89 89),Z4992,(R Z436 u89 89),(R Z436 u89 89)⟩,⟨(R (R Z1629 u28 28) u64 64),Z5670,(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,Z2490,Z3689⟩,⟨⟨Z682,(R (R Z5131 u20 20) u84 84),Z682,Z682⟩,⟨Z1818,Z5771,Z1818,Z1818⟩,(R Z2744 u61 61),Z3883⟩,⟨⟨(R u90 Z910 90),Z5241,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z2045,Z6740,Z2045,Z2045⟩,(R u57 Z2933 57),Z4239⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4439,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u93 Z1067 93),Z5269,(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u121 Z2112 121),Z6815,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨(R u71 Z319 71),Z4654,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),Z5591,(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨(R Z2347 u125 125),(R Z7452 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3430⟩,⟨⟨Z493,Z5039,Z493,Z493⟩,⟨(R u65 Z1694 65),Z5700,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u121 Z2551 121),Z3763⟩,⟨⟨(R u71 Z740 71),(R (R Z5153 u20 20) u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1879,Z5808,Z1879,Z1879⟩,(R u62 Z2789 62),Z4107⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4502,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1115,Z5292,Z1115,Z1115⟩,⟨(R u108 Z2177 108),Z6858,(R u108 Z2177 108),(R u108 Z2177 108)⟩,(R u62 Z3192 62)⟩,⟨⟨(R u7 Z336 7),(R (R Z4912 u20 20) u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u90 Z1424 90),Z5619,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u126 Z2390 126),(R Z7651 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3519⟩,⟨⟨(R u108 (R u76 Z587 76) 108),(R (R Z5068 u20 20) u84 84),(R u108 (R u76 Z587 76) 108),(R u108 (R u76 Z587 76) 108)⟩,⟨Z1746,(R Z5728 u102 102),Z1746,Z1746⟩,Z2656,Z3821⟩,⟨⟨Z787,(R (R Z5172 u20 20) u84 84),Z787,Z787⟩,⟨Z1950,Z5840,Z1950,Z1950⟩,Z2848,(R (R Z4152 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4543 u102 102),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1158 71),Z5445,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u108 Z2270 108),(R Z6994 u28 28),(R u108 Z2270 108),(R u108 Z2270 108)⟩,(R u126 Z3305 126)⟩,⟨⟨(R u71 Z368 71),Z4960,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u63 Z1562 63),Z5650,(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R Z2451 u127 127),(R Z7753 u28 28),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3637⟩,⟨⟨(R u93 Z644 93),(R (R Z5117 u20 20) u84 84),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1793,Z5754,Z1793,Z1793⟩,(R u52 Z2678 52),Z3866⟩,⟨⟨(R u65 Z849 65),Z5212,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u71 Z2018 71),Z6041,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R Z2902 u64 64),(R (R Z4183 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4598,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1212,Z5482,Z1212,Z1212⟩,⟨(R u108 (R u76 Z2287 76) 108),Z7267,(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,Z3375⟩,⟨⟨(R (R Z464 u12 12) u26 26),(R Z5002 u102 102),(R (R Z464 u12 12) u26 26),(R (R Z464 u12 12) u26 26)⟩,⟨Z1637,Z5676,Z1637,Z1637⟩,(R u108 Z2498 108),Z3712⟩,⟨⟨(R Z701 u94 94),(R (R Z5135 u20 20) u84 84),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u52 Z1824 52),Z5777,(R u52 Z1824 52),(R u52 Z1824 52)⟩,Z2758,Z3939⟩,⟨⟨(R Z942 u20 20),(R Z5247 u102 102),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z2062,Z6751,Z2062,Z2062⟩,(R u57 Z2940 57),Z4319⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24392 ok24392)
