import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1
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
private def s17163 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 981902372551442496) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 860289795624386718) (lf 16040943847) (lf 963853891194765336)) (node (node (lf 11879456909) (lf 1026938370838528086) (lf 11879456909) (lf 11879456909)) (lf 1044949476249747592) (lf 3375389) (lf 981870488727535644)) (node (node (lf 12819095707) (lf 1044923084815204378) (lf 12819095707) (lf 12819095707)) (lf 14295908548) (lf 3449251) (lf 6863008545114027376684)) (node (lf 97318390292621) (lf 15369789635) (lf 963886877550231636) (lf 8412670160794827784246))) (node (node (node (lf 1155205) (lf 8486457146985404858440) (lf 1155205) (lf 1155205)) (lf 55531042021443) (lf 111830139851395718072385586) (lf 6715389547731715719196)) (node (node (lf 1286297) (lf 126451891175526) (lf 1286297) (lf 1286297)) (lf 112713566560397) (lf 3506491) (lf 918834384642424872)) (node (node (lf 15235080355) (lf 1044931881982099498) (lf 15235080355) (lf 15235080355)) (lf 712729) (lf 900803497686532120) (lf 1035922479140831276)) (node (lf 62125695672361) (lf 15369781444) (lf 128652189565034) (lf 918836583665762362))) (node (node (node (lf 1155085) (lf 8634031101774372962380) (lf 1155085) (lf 1155085)) (lf 125907571875973) (lf 2023607) (lf 819740901605031964)) (node (node (lf 1677910025) (lf 630578717038575624) (lf 1677910025) (lf 1677910025)) (lf 14966972615) (lf 3359067) (lf 109955995140136)) (node (lf 22542605918217) (lf 122060489244874) (lf 109960223064104) (lf 8634031084182186917932)) (node (lf 12819292311) (lf 9076870067985174806694) (lf 774702706307989528) (lf 8634031091878768312378))) (node (node (node (lf 1302673) (lf 8412679184486756958292) (lf 1302673) (lf 1302673)) (lf 8486466157489704943750) (lf 1958079) (lf 85769423683612)) (node (node (lf 120409073868947) (lf 1044949471886704648) (lf 120409073868947) (lf 120409073868947)) (lf 6107603027) (lf 3359083) (lf 981901273039798312)) (node (lf 6862972516324592599178) (lf 6376087639) (lf 1053944576715079738) (lf 8043618185729653817398)) (node (lf 4094124061) (lf 130857656139946) (lf 7896107267041817853976) (lf 1026930672914726976)))) (node (node (node (node (lf 1335431) (lf 1035953265466703936) (lf 1335431) (lf 1335431)) (lf 1441187619047604256) (lf 16040911023) (lf 1035911485232824344)) (node (node (lf 11879587985) (lf 1026940569861783642) (lf 11879587985) (lf 11879587985)) (lf 58829979639883) (lf 3375405) (lf 1053928082765594652)) (node (node (lf 14966841503) (lf 792721498568949792) (lf 14966841503) (lf 14966841503)) (lf 135804653068487) (lf 3219847) (lf 8486322023603420708908)) (node (lf 11812577420) (lf 15504007331) (lf 116556286296075) (lf 954863184614424630))) (node (node (node (lf 1237127) (lf 963880279473832008) (lf 1237127) (lf 1237127)) (lf 55530505150469) (lf 16510632146) (lf 7822194192156302082076)) (node (node (lf 1286277) (lf 720652914447876108) (lf 1286277) (lf 1286277)) (lf 936861435992506508) (lf 3408193) (lf 100063074762792)) (node (lf 55528357404707) (lf 696345) (lf 1026904287253135384) (lf 8043681230626878980140)) (node (lf 97318457409680) (lf 13208400238163494748198) (lf 7895909108658213191704) (lf 1035930175722225722))) (node (node (node (lf 112709673787525) (lf 963882478497087564) (lf 112709673787525) (lf 112709673787525)) (lf 7822338331541218279556) (lf 206716307161204) (lf 7527109337371195686940)) (node (node (lf 1319065) (lf 6493929528659879837704) (lf 1319065) (lf 1319065)) (lf 7583965261) (lf 3490139) (lf 119852807749672)) (node (lf 1400875) (lf 999919527894007962) (lf 126452897726504) (lf 8634058105779951190060)) (node (lf 1499289) (lf 15638249672) (lf 7379535382582227583000) (lf 8486484160886587736122))) (node (node (node (lf 1433739) (lf 8412697198885266473044) (lf 1433739) (lf 1433739)) (lf 5436416069) (lf 135255903944894) (lf 7822338307344378200092)) (node (node (lf 8043618171440365453450) (lf 6272568601973985820684) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 14430150867) (lf 3285391) (lf 116556286296104)) (node (lf 8633913991695749628042) (lf 14967038111) (lf 116553870213131) (lf 1035927976698970166)) (node (lf 1564735) (lf 7315742821) (lf 918817894920978456) (lf 963882476215304256)))) (node (node (node (node (lf 1335443) (lf 126451891093568) (lf 1335443) (lf 1335443)) (lf 15235326147) (lf 13577312605488510795824) (lf 837755296490520604)) (node (node (lf 1269907) (lf 1053962167626055770) (lf 1269907) (lf 1269907)) (lf 129207314768067) (lf 3359031) (lf 94562295316520)) (node (node (lf 4362346525) (lf 1044931881311010848) (lf 4362346525) (lf 4362346525)) (lf 1108007568553951382) (lf 3441021) (lf 7527109346167288709164)) (node (lf 16040468655) (lf 1876069) (lf 1053959969609433174) (lf 981884782378696758))) (node (node (node (lf 900803497552822404) (lf 981894677983346760) (lf 900803497552822404) (lf 900803497552822404)) (lf 125907571876035) (lf 8121147495) (lf 774704905331245084)) (node (node (lf 118208171548823) (lf 792724801734443046) (lf 118208171548823) (lf 118208171548823)) (lf 7449747535) (lf 3522881) (lf 918836583665713192)) (node (lf 56628540153895) (lf 991257) (lf 83571944390680) (lf 8412634126500250615852)) (node (lf 11879678096) (lf 131407277777063) (lf 702645112806801432) (lf 900822188109135930))) (node (node (node (lf 112711552835717) (lf 8634103159368411021388) (lf 112711552835717) (lf 112711552835717)) (lf 1630279) (lf 1007725) (lf 837755300114546716)) (node (node (lf 32437539397651) (lf 765686706262540296) (lf 32437539397651) (lf 32437539397651)) (lf 114912858317001) (lf 3424613) (lf 954873077803057192)) (node (lf 96218878664867) (lf 6241869853) (lf 94567328645164) (lf 1026915280557473836)) (node (lf 94905178115550791936065562) (lf 109412288176133265261609034) (lf 900803493190172696) (lf 1026922977138868282))) (node (node (node (lf 1695879) (lf 8634103163766457532500) (lf 1695879) (lf 1695879)) (lf 128107132035271) (lf 3482023) (lf 8043735265026314502172)) (node (node (lf 85837127663781805736280076) (lf 6494001588452941152268) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 14698602707) (lf 3482023) (lf 119854284357672)) (node (lf 33538124898341) (lf 6376005665) (lf 9329115200) (lf 900819989085880374)) (node (lf 35738356211759) (lf 7584194637) (lf 8486457120597125791768) (lf 112158239719488)))) (node (node (node (node (lf 2483134469) (lf 918844283200045128) (lf 2483134469) (lf 2483134469)) (lf 14161633475) (lf 974947) (lf 981870486713860124)) (node (node (lf 14161240211) (lf 1053967664647323748) (lf 14161240211) (lf 14161240211)) (lf 8634058123378647646346) (lf 3359035) (lf 94565516541992)) (node (node (lf 88521290514576) (lf 127555160375332) (lf 88521290514576) (lf 88521290514576)) (lf 712789) (lf 3383707) (lf 837764096744439852)) (node (lf 12819226791) (lf 13134604257418382180388) (lf 119856096542810) (lf 1035927977370370102))) (node (node (node (lf 1155211) (lf 1035937873511891016) (lf 1155211) (lf 1155211)) (lf 117111747322053) (lf 7986798647) (lf 7527091322972686172188)) (node (node (lf 6715326495144419672198) (lf 909823889604427824) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 16040730831) (lf 3391829) (lf 1035930175722176552)) (node (lf 1035923583015338118) (lf 104576584816600607743361050) (lf 85770967646236) (lf 918828890037256236)) (node (lf 65425170161687) (lf 9076870068535266394278) (lf 7822194189957278826520) (lf 918836586618650682))) (node (node (node (lf 7527046286980775231620) (lf 1035940072535146572) (lf 7527046286980775231620) (lf 7527046286980775231620)) (lf 127008023060679) (lf 14020074998952721350716) (lf 981870486714056732)) (node (node (lf 102815008792731) (lf 6494019600652427411464) (lf 102815008792731) (lf 102815008792731)) (lf 114912791167120) (lf 3408231) (lf 1026932871938015272)) (node (lf 129204227498147) (lf 6241820749) (lf 954863182198259719) (lf 1053936878321745964)) (node (lf 104466155389082) (lf 131407411962027) (lf 1026904284635594776) (lf 1053944575440011322))) (node (node (node (lf 7600842271574581133446) (lf 1053958868554301524) (lf 7600842271574581133446) (lf 7600842271574581133446)) (lf 1044949476249747652) (lf 3195149) (lf 954848890426392604)) (node (node (lf 87971467575436) (lf 720658406167543830) (lf 87971467575436) (lf 87971467575436)) (lf 14698569875) (lf 3424627) (lf 126451354222632)) (node (lf 90673421238059478307651620) (lf 7181475939) (lf 981894675969933319) (lf 918834387058524214)) (node (lf 12819325103) (lf 7315497005) (lf 8043744270026546003992) (lf 1035944469373550656))))) (node (node (node (node (node (lf 1138821) (lf 117655797940288) (lf 1138821) (lf 1138821)) (lf 1441187619047702576) (lf 16040943823) (lf 981868289704280088)) (node (node (lf 14026940557) (lf 1035945570093285462) (lf 14026940557) (lf 14026940557)) (lf 1044949476249731208) (lf 3490077) (lf 1026906485001322524)) (node (node (lf 14966579355) (lf 6494019610548032061466) (lf 14966579355) (lf 14966579355)) (lf 1761367) (lf 3473785) (lf 819749694476828716)) (node (lf 96768634470540) (lf 15369789603) (lf 963886877818667092) (lf 8486457137089800208438))) (node (node (node (lf 13221601413) (lf 8634031099575349706824) (lf 13221601413) (lf 13221601413)) (lf 55530505183301) (lf 2023651) (lf 6862963500321660567580)) (node (node (lf 14295474329) (lf 128650914431082) (lf 14295474329) (lf 14295474329)) (lf 114912724033677) (lf 3522875) (lf 954863182198259752)) (node (node (lf 15235113123) (lf 1044943978355015748) (lf 15235113123) (lf 15235113123)) (lf 8120885273) (lf 954846692946640920) (lf 94565516705836)) (node (lf 62126769446957) (lf 15571132612) (lf 9329115248) (lf 954865381221597242))) (node (node (node (lf 42334217805837) (lf 954875278705459276) (lf 42334217805837) (lf 42334217805837)) (lf 125908377247941) (lf 16577781975) (lf 819740902141902876)) (node (node (lf 2214797321) (lf 6272523563778688778248) (lf 2214797321) (lf 2214797321)) (lf 1712209) (lf 3391835) (lf 112155286831144)) (node (lf 26940786663433) (lf 122060489244826) (lf 116557292929064) (lf 954857686519414828)) (node (lf 12282290327) (lf 128108608659657) (lf 774702706844860440) (lf 954865383100809274))) (node (node (node (lf 1433745) (lf 8486466160781729382484) (lf 1433745) (lf 1433745)) (lf 4899528773) (lf 1827007) (lf 85769960554524)) (node (node (lf 6862900449933387776138) (lf 1071984263790706696) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 6107619411) (lf 3391851) (lf 1026937269984591912)) (node (lf 8633859947400709554314) (lf 122610245099727) (lf 102263910498362) (lf 8486340043499488362550)) (node (lf 4362575917) (lf 130857655943338) (lf 8412616101106624823320) (lf 1035937872303685696)))) (node (node (node (node (lf 1597575) (lf 125351842578496) (lf 1597575) (lf 1597575)) (lf 1441187618913386528) (lf 1076488969238724782) (lf 1053925883742339096)) (node (node (lf 14027202705) (lf 1035947768579670106) (lf 14027202705) (lf 14027202705)) (lf 120410282221763) (lf 3391789) (lf 85769960947740)) (node (node (lf 8191210140627843104918) (lf 6494001599448057430048) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 122609976533143) (lf 3375485) (lf 819749697698054188)) (node (lf 7449600047) (lf 15772442819) (lf 116557561659476) (lf 8486466144289054965814))) (node (node (node (lf 1368199) (lf 8486484168583169130568) (lf 1368199) (lf 1368199)) (lf 55531042021381) (lf 991349) (lf 8043555121041219354652)) (node (node (lf 1745053) (lf 792721503199559712) (lf 1745053) (lf 1745053)) (lf 114362968260748) (lf 3440961) (lf 100063611633704)) (node (lf 55528357437477) (lf 8120868889) (lf 1035911486239457304) (lf 900814491527741484)) (node (lf 11879694508) (lf 131407277777123) (lf 8412417942723020161048) (lf 102262098100282))) (node (node (node (lf 95118293082253) (lf 8486484170782192386124) (lf 95118293082253) (lf 95118293082253)) (lf 8412670170696942895236) (lf 1007723) (lf 7822257242551085383708)) (node (node (lf 1253513) (lf 720650709586149384) (lf 1253513) (lf 1253513)) (lf 62127843418129) (lf 3514795) (lf 125351036977192)) (node (lf 58827831877675) (lf 761947) (lf 128651921014824) (lf 981879284283686956)) (node (lf 1491096) (lf 15638233288) (lf 7896044216647034552344) (lf 8634058113476532584506))) (node (node (node (lf 1695883) (lf 8634058127770183745620) (lf 1695883) (lf 1695883)) (lf 4899512329) (lf 3162371) (lf 918820093407363100)) (node (node (lf 8043618172539877081226) (lf 6493929530858903093260) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 14698586323) (lf 3408241) (lf 117655261069352)) (node (lf 26941055131685) (lf 1004422578034032798) (lf 116557561364544) (lf 100063074844726)) (node (lf 35738356244535) (lf 7315742797) (lf 7896161310237346398232) (lf 981896874993221696)))) (node (node (node (node (lf 1597587) (lf 128650914381888) (lf 1597587) (lf 1597587)) (lf 13624729795) (lf 1657386792527724592) (lf 85766202261532)) (node (node (lf 1728659) (lf 119854821408858) (lf 1728659) (lf 1728659)) (lf 8043708269824413548682) (lf 3408183) (lf 918828887084204072)) (node (node (lf 4362346521) (lf 8781442900588476366880) (lf 4362346521) (lf 4362346521)) (lf 1108003719927611542) (lf 3473789) (lf 7822257251347178405932)) (node (lf 11745452199) (lf 13134604257418382426180) (lf 117656804786262) (lf 8486529194683838267446))) (node (node (node (lf 900803498022609030) (lf 1026930673720262728) (lf 900803498022609030) (lf 900803498022609030)) (lf 117111747289283) (lf 8121147479) (lf 774704905868115996)) (node (node (lf 118209782161559) (lf 127554489901094) (lf 118209782161559) (lf 118209782161559)) (lf 14027448523) (lf 3547567) (lf 954865381221548072)) (node (lf 127005875298467) (lf 104576584825608357357961290) (lf 83572212826136) (lf 8486421102795223040044)) (node (lf 3959873587) (lf 131407143526599) (lf 83567179005976) (lf 7822338323837052616762))) (node (node (node (lf 112711552966797) (lf 1026932872743518284) (lf 112711552966797) (lf 112711552966797)) (lf 127007083520195) (lf 1007677) (lf 837755300651417628)) (node (node (lf 50031738724379) (lf 792708304429416456) (lf 50031738724379) (lf 50031738724379)) (lf 114912724066449) (lf 3457381) (lf 981894675969933352)) (node (lf 102816082665643) (lf 761941) (lf 94567329038380) (lf 1026915281094344748)) (node (lf 105015911211163) (lf 109412288176133265261609002) (lf 918817891968090136) (lf 1026922977675739194))) (node (node (node (lf 1433759) (lf 1026937270790029396) (lf 1433759) (lf 1433759)) (lf 128106595147913) (lf 3547567) (lf 8412670146501176623132)) (node (node (lf 10478164998020239958028) (lf 7453250294686092181516) (lf 10478164998020239958028) (lf 10478164998020239958028)) (lf 14430134467) (lf 3539313) (lf 119854821228584)) (node (lf 24741897609229) (lf 663585) (lf 954873077803057159) (lf 7822338321638029361206)) (node (lf 35738356211743) (lf 7584194605) (lf 8634031073187070640152) (lf 963886874261880896)))) (node (node (node (node (lf 4630618117) (lf 7896161336625625464904) (lf 4630618117) (lf 4630618117)) (lf 15235375299) (lf 974931) (lf 1026906483658653724)) (node (node (lf 1253523) (lf 1053967665184194660) (lf 1253523) (lf 1253523)) (lf 8634058124478159274122) (lf 3391803) (lf 94566053412904)) (node (node (lf 88521290481808) (lf 130857453862948) (lf 88521290481808) (lf 88521290481808)) (lf 8120885333) (lf 83571943735320) (lf 918828887084367916)) (node (lf 16040452263) (lf 127558718603460) (lf 1053967666190827620) (lf 1035927977907241014))) (node (node (node (lf 1269899) (lf 1053952272021405768) (lf 1269899) (lf 1269899)) (lf 125907840344261) (lf 7986667575) (lf 7822239228152575868956)) (node (node (lf 7895918115861830975622) (lf 936845487368699952) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 13893198023) (lf 3424597) (lf 1053944574500093992)) (node (lf 1035927981061849222) (lf 122610245066955) (lf 85771236081692) (lf 7896161321232462676012)) (node (lf 11437512784544503578662) (lf 8781695141208057757862) (lf 7895981166252251250712) (lf 7896161328929044070458))) (node (node (node (lf 81605370723245044590002182) (lf 1053954470507790412) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 127008023109831) (lf 2023647) (lf 1026906483658850332)) (node (node (lf 102814874558611) (lf 1044931879700398088) (lf 102814874558611) (lf 102814874558611)) (lf 114912656949392) (lf 3424615) (lf 112157702848552)) (node (lf 129205167038635) (lf 6241820701) (lf 954863182198259723) (lf 1053936878858616876)) (node (lf 12550750362) (lf 131407411765419) (lf 1053925882802470936) (lf 102262635364410))) (node (node (node (lf 5435957261) (lf 1053958869091172436) (lf 5435957261) (lf 5435957261)) (lf 936859236700815496) (lf 3162383) (lf 954848890963263516)) (node (node (lf 4228128799) (lf 765694402843934742) (lf 4228128799) (lf 4228128799)) (lf 8043744303020015894674) (lf 3375481) (lf 126451891093544)) (node (lf 90673421238059478307651596) (lf 7181492323) (lf 981894675969933323) (lf 918834387595395126)) (node (lf 12819325087) (lf 1957999) (lf 8412679151501408124952) (lf 1053958868151468096))))) (node (node (node (node (node (lf 1335429) (lf 119854284357696) (lf 1335429) (lf 1335429)) (lf 1441187619047702560) (lf 16040943791) (lf 1026904285441196056)) (node (node (lf 11879456905) (lf 1053959968602800214) (lf 11879456905) (lf 11879456905)) (lf 1663051) (lf 3522845) (lf 1035913683719208988)) (node (node (lf 12819095703) (lf 1044931880908357658) (lf 12819095703) (lf 12819095703)) (lf 5839151127) (lf 3539321) (lf 7527091331768779194412)) (node (lf 11812577450) (lf 15772475619) (lf 116556286296071) (lf 8634031089679745056822))) (node (node (node (lf 1613957) (lf 954873079682203720) (lf 1613957) (lf 1613957)) (lf 55531042054213) (lf 2023635) (lf 774704902110019612)) (node (node (lf 1253509) (lf 792708309060026376) (lf 1253509) (lf 1253509)) (lf 114362968260804) (lf 3277119) (lf 1026920777309929512)) (node (node (lf 124256223805603) (lf 1044949475913236548) (lf 124256223805603) (lf 124256223805603)) (lf 696393) (lf 963853892201398296) (lf 94566053576748)) (node (lf 62126769446953) (lf 1892455) (lf 702645107438092312) (lf 981886979388473402))) (node (node (node (lf 81000833945388945089052676) (lf 954875279242330188) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 125907840311429) (lf 16577781943) (lf 837755296893321244)) (node (node (lf 10268893321) (lf 6493884492663606050824) (lf 10268893321) (lf 10268893321)) (lf 7583965263) (lf 3440987) (lf 116553870213160)) (node (lf 26940786647049) (lf 122060489179290) (lf 117656804573224) (lf 954857687056285740)) (node (lf 16577388711) (lf 128108541542600) (lf 8486322012608304431128) (lf 954865383637680186))) (node (node (node (lf 1695889) (lf 963886876006727764) (lf 1695889) (lf 1695889)) (lf 5436416071) (lf 16577847487) (lf 7822320292945868685340)) (node (node (lf 8043492070650799079562) (lf 5903633720499123699724) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 6107586627) (lf 3441003) (lf 1053958868151468072)) (node (lf 8633913991695816810634) (lf 14967070935) (lf 116553870213127) (lf 837769594302578742)) (node (lf 4362575901) (lf 129207784521898) (lf 900803495874592792) (lf 109959216431168)))) (node (node (node (node (lf 1335435) (lf 125352379449408) (lf 1335435) (lf 1335435)) (lf 13624713411) (lf 1657386792662171728) (lf 83570937692184)) (node (node (lf 7674638256168252833928) (lf 1035947769116541018) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 129206375243971) (lf 3457325) (lf 819749693805658152)) (node (node (lf 35736342732825) (lf 6494019613846566944800) (lf 35736342732825) (lf 35736342732825)) (lf 1108007568553951430) (lf 3391869) (lf 819749698234925100)) (node (lf 11879702699) (lf 15772442787) (lf 1026938371845161046) (lf 963870383869182006))) (node (node (node (lf 1630343) (lf 8634058121173113978952) (lf 1630343) (lf 1630343)) (lf 97926090784102505085681668) (lf 958565) (lf 8412490002516081475612)) (node (node (lf 1745029) (lf 127554087198752) (lf 1745029) (lf 1745029)) (lf 112713499443340) (lf 3473729) (lf 102258876825640)) (node (lf 55528357404677) (lf 991305) (lf 1053925884748972056) (lf 7822338316140471222316)) (node (lf 97318457409680) (lf 128108608643239) (lf 8486204919017992585240) (lf 102262634971194))) (node (node (node (lf 112711552868493) (lf 981896877006602316) (lf 112711552868493) (lf 112711552868493)) (lf 8412670172895966150788) (lf 1007707) (lf 8043618171436002656284)) (node (node (lf 1269787) (lf 6125039683181291503624) (lf 1269787) (lf 1269787)) (lf 7583965257) (lf 3375461) (lf 7516717096)) (node (lf 58827831894059) (lf 6241869909) (lf 9060614184) (lf 981879284820557868)) (node (lf 94905178124558541550665770) (lf 61030076801099) (lf 8043618169236979400728) (lf 981886980865081402))) (node (node (node (lf 1302663) (lf 981901274516242516) (lf 1302663) (lf 1302663)) (lf 5436416009) (lf 3195139) (lf 918820093944234012)) (node (node (lf 18143888236557) (lf 6272586616372495335436) (lf 18143888236557) (lf 18143888236557)) (lf 14295916739) (lf 3441009) (lf 117655797940264)) (node (lf 33538393350187) (lf 778321) (lf 117656804573248) (lf 100063611715638)) (node (lf 35738356244527) (lf 7315742765) (lf 8043735262827291246616) (lf 1026932871938015296)))) (node (node (node (node (lf 1597603) (lf 8053981248) (lf 1597603) (lf 1597603)) (lf 14161600707) (lf 958563) (lf 918820090991149084)) (node (node (lf 10403111059) (lf 1035953266137808996) (lf 10403111059) (lf 10403111059)) (lf 8634004080183119200394) (lf 3424567) (lf 954857684640038952)) (node (node (lf 4362346513) (lf 127554489204772) (lf 4362346513) (lf 4362346513)) (lf 1108007568553853078) (lf 3506557) (lf 8043618180232095678508)) (node (lf 12819226795) (lf 13134604257418382426148) (lf 117656804851798) (lf 1026920778115612726))) (node (node (node (lf 106507) (lf 1026930674257133640) (lf 106507) (lf 106507)) (lf 125907840311491) (lf 8121147447) (lf 6863008536317934354460)) (node (node (lf 118209782145171) (lf 855780694075883568) (lf 118209782145171) (lf 118209782145171)) (lf 14027448519) (lf 3178821) (lf 981886979388424232)) (node (lf 127005875364007) (lf 104576584825608357357961242) (lf 774704907143184412) (lf 8633995055385167888428)) (node (lf 1499191) (lf 127008828350631) (lf 963853888912687128) (lf 8412634134196832010298))) (node (node (node (lf 6346382602072256233604) (lf 1026932873280389196) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 118211393167559) (lf 892989) (lf 918820090991345692)) (node (node (lf 50031738740763) (lf 127552475922440) (lf 50031738740763) (lf 50031738740763)) (lf 114912791199944) (lf 3539301) (lf 109959216431144)) (node (lf 129204361732267) (lf 761933) (lf 94567060668460) (lf 1035922479812231212)) (node (lf 12752216234) (lf 109412288167125515646877738) (lf 954846689523925016) (lf 1035930176393625658))) (node (node (node (lf 1695903) (lf 1026937271326900308) (lf 1695903) (lf 1695903)) (lf 128107132035269) (lf 3383707) (lf 8486457122796149047324)) (node (node (lf 10805813403) (lf 1044928581433901068) (lf 10805813403) (lf 10805813403)) (lf 14430134419) (lf 3359091) (lf 125351842578472)) (node (lf 33538393350181) (lf 1859683) (lf 954873077803057163) (lf 8043699250522946633782)) (node (lf 11732412989545260630046) (lf 7315693645) (lf 954846691403137048) (lf 981901273039798336)))) (node (node (node (node (lf 9463472261) (lf 8043735289215570313288) (lf 9463472261) (lf 9463472261)) (lf 1613893) (lf 1007715) (lf 85769423487004)) (node (node (lf 1286291) (lf 125352379547748) (lf 1286291) (lf 1286291)) (lf 1679437) (lf 3440955) (lf 100059853537320)) (node (node (lf 88521156264080) (lf 1044931881713664038) (lf 88521156264080) (lf 88521156264080)) (lf 712777) (lf 837753102634795032) (lf 954857684640202796)) (node (lf 1450033) (lf 15571132642) (lf 125353386180708) (lf 1053942376416755766))) (node (node (node (lf 1400971) (lf 109959216758856) (lf 1400971) (lf 1400971)) (lf 112713432342661) (lf 2023655) (lf 8043600157037493141532)) (node (node (lf 1253401) (lf 127555160940592) (lf 1253401) (lf 1253401)) (lf 14966972619) (lf 3473749) (lf 102262098051112)) (node (lf 1035927981531652230) (lf 122610245066907) (lf 94567060045864) (lf 8043735273822407524396)) (node (lf 11437512780695877238806) (lf 9076843046387410583718) (lf 8412490000317058220056) (lf 8043735281518988918842))) (node (node (node (lf 1187979) (lf 1053954471044661324) (lf 1187979) (lf 1187979)) (lf 7896134315035445444742) (lf 2023615) (lf 1035913683047809052)) (node (node (lf 120409073885339) (lf 1044942874816839688) (lf 120409073885339) (lf 120409073885339)) (lf 1728595) (lf 3457383) (lf 112158239719464)) (node (lf 129204361715875) (lf 6241755165) (lf 100063611633671) (lf 94566053969964)) (node (lf 4362575931) (lf 129207851638955) (lf 83570937298968) (lf 954873077803057216))) (node (node (node (lf 5436088337) (lf 116556286525524) (lf 5436088337) (lf 5436088337)) (lf 8560226109437932765320) (lf 3211535) (lf 8412679153700431380508)) (node (node (lf 12819112095) (lf 792716001010810902) (lf 12819112095) (lf 12819112095)) (lf 12544308438262509879364) (lf 3408249) (lf 128650914381864)) (node (lf 90673421238057828838834188) (lf 15504023779) (lf 981896878281670732) (lf 7896161326730020814902)) (node (lf 12819292335) (lf 62129856929895) (lf 8634040080386325397528) (lf 116555749425216))))) (node (node (node (node (node (lf 1597573) (lf 119854821228608) (lf 1597573) (lf 1597573)) (lf 11806208975238779502624) (lf 16040911055) (lf 1026904285978066968)) (node (node (lf 14026940553) (lf 117655798153302) (lf 14026940553) (lf 14026940553)) (lf 58829979623499) (lf 3522857) (lf 1035913684256079900)) (node (node (lf 14966579351) (lf 747685501624156192) (lf 14966579351) (lf 14966579351)) (lf 122609976631495) (lf 3187075) (lf 7822239236948668891180)) (node (lf 11611226252) (lf 15504007363) (lf 116557293224020) (lf 954863184077553718))) (node (node (node (lf 1122439) (lf 954873080219074632) (lf 1122439) (lf 1122439)) (lf 55531042086981) (lf 1859795) (lf 7527046286976412385308)) (node (node (lf 1745049) (lf 720652914045222924) (lf 1745049) (lf 1745049)) (lf 936861435992506508) (lf 3375425) (lf 1035927976698888232)) (node (node (lf 55528088969251) (lf 1044949476047454278) (lf 55528088969251) (lf 55528088969251)) (lf 991317) (lf 1026904286984699928) (lf 7822320301741961707564)) (node (lf 62126769446929) (lf 13208400242012121219110) (lf 7379400274593406222360) (lf 1026922976333267002))) (node (node (node (lf 81000834017446539126980612) (lf 8412679180088710447180) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 8412670172896167502018) (lf 16577650871) (lf 7379535384781250838556)) (node (node (lf 1253527) (lf 675614713312362504) (lf 1253527) (lf 1253527)) (lf 5436448841) (lf 3473755) (lf 117653516058664)) (node (lf 1333091880732508196) (lf 120410617757850) (lf 125353386082344) (lf 963864886311043116)) (node (lf 1107989974220062870) (lf 15638249700) (lf 819738703118647320) (lf 963872582892437562))) (node (node (node (lf 1302667) (lf 963886876543598676) (lf 1302667) (lf 1302667)) (lf 4899528713) (lf 16040845503) (lf 900805695434719260)) (node (node (lf 8043618172539944263818) (lf 675616912335618060) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 6107586579) (lf 3457387) (lf 116555749425192)) (node (lf 8633913990596238000266) (lf 14967038159) (lf 116557292929088) (lf 954863182198341686)) (node (lf 4094009373) (lf 7584194667) (lf 900803496411463704) (lf 954875276826345536)))) (node (node (node (node (lf 1597579) (lf 126451354222656) (lf 1597579) (lf 1597579)) (lf 14161584323) (lf 1657386792662171696) (lf 774704900767809564)) (node (node (lf 1237139) (lf 1053962167089184858) (lf 1237139) (lf 1237139)) (lf 129207314784459) (lf 3522861) (lf 837764092583575592)) (node (node (lf 2214830105) (lf 7453277327278972731424) (lf 2214830105) (lf 2214830105)) (lf 999917328870719638) (lf 3416479) (lf 837764092986343468)) (node (lf 11879702695) (lf 8634112179769926238370) (lf 1035945571099918422) (lf 981884781841825846))) (node (node (node (lf 684626317392527492) (lf 981894677446475848) (lf 684626317392527492) (lf 684626317392527492)) (lf 112713432342723) (lf 958549) (lf 8486276978811053899804)) (node (node (lf 954848893111255172) (lf 1071944680097038368) (lf 954848893111255172) (lf 954848893111255172)) (lf 114362968211596) (lf 3506497) (lf 900822184887795752)) (node (lf 1368103) (lf 598041) (lf 83571944325144) (lf 8043699245025388494892)) (node (lf 11879694480) (lf 131407277777095) (lf 8633778871607937433624) (lf 7822320309438543102010))) (node (node (node (lf 112710479093893) (lf 8486529206778466173004) (lf 112710479093893) (lf 112710479093893)) (lf 8412670172896167501956) (lf 1007675) (lf 8412553052910864777244)) (node (node (lf 32437673631771) (lf 6493974564656153624584) (lf 32437673631771) (lf 32437673631771)) (lf 7583965201) (lf 3391845) (lf 8053588008)) (node (lf 58827831861283) (lf 6241869901) (lf 9060679720) (lf 8634103141776224976940)) (node (lf 94905178124558541550665754) (lf 61030076604459) (lf 837753101628162072) (lf 981886981401952314))) (node (node (node (lf 1433735) (lf 981901275053113428) (lf 1433735) (lf 1433735)) (lf 128106595147973) (lf 3449251) (lf 7896161312436369653788)) (node (node (lf 10478164998020239958042) (lf 127552744357900) (lf 10478164998020239958042) (lf 10478164998020239958042)) (lf 14295916691) (lf 3457393) (lf 1026940568519524392)) (node (lf 26941055131661) (lf 778273) (lf 9060679744) (lf 7822320307239519846454)) (node (lf 35738356244511) (lf 7584194661) (lf 8412670144302153367576) (lf 112157702848576)))) (node (node (node (node (lf 7158066364012550996100) (lf 7822338331533634011208) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 15235342531) (lf 1007735) (lf 954848888546983964)) (node (node (lf 14161207443) (lf 1035953266674679908) (lf 14161207443) (lf 14161207443)) (lf 8634058124478226456714) (lf 3522871) (lf 963864884028997672)) (node (node (lf 88521290514584) (lf 127554757672996) (lf 88521290514584) (lf 88521290514584)) (lf 9076798001593970114710) (lf 3539325) (lf 837764096207568940)) (node (lf 16040452267) (lf 107598678076771388835266596) (lf 117657073287254) (lf 1026920778652483638))) (node (node (node (lf 221195) (lf 1035937872975020104) (lf 221195) (lf 221195)) (lf 125908377182403) (lf 7986798679) (lf 819740898383806492)) (node (node (lf 118209782210711) (lf 882802292242808880) (lf 118209782210711) (lf 118209782210711)) (lf 14966989007) (lf 3490125) (lf 1026922976333217832)) (node (lf 819750800901554310) (lf 104576584825608357357895706) (lf 954848891969896476) (lf 918828889500385324)) (node (lf 34638307680279) (lf 9076870068535266394310) (lf 83570937102360) (lf 918836586081779770))) (node (node (node (lf 7526974222789667537028) (lf 1035940071998275660) (lf 7526974222789667537028) (lf 7526974222789667537028)) (lf 127007486189767) (lf 761917) (lf 954848888547180572)) (node (node (lf 50031738707987) (lf 1044926382142177288) (lf 50031738707987) (lf 50031738707987)) (lf 114912791199888) (lf 3359079) (lf 954875276826345512)) (node (lf 102815948431523) (lf 761885) (lf 94567329103916) (lf 1035922480349102124)) (node (lf 12752216218) (lf 131407411962059) (lf 981868287690801176) (lf 1035930176930496570))) (node (node (node (lf 1695919) (lf 1035944470581657684) (lf 1695919) (lf 1695919)) (lf 128107132035209) (lf 3178765) (lf 8634031075386093895708)) (node (node (lf 10537361549) (lf 1044931879968833548) (lf 10537361549) (lf 10537361549)) (lf 14698569923) (lf 3391859) (lf 125352379449384)) (node (lf 26941055082509) (lf 6913040483) (lf 963880280480464968) (lf 8412634131997808754742)) (node (lf 12819325111) (lf 7315693613) (lf 954846691940007960) (lf 1026937269984591936)))) (node (node (node (node (lf 1122437) (lf 8412670170690432434248) (lf 1122437) (lf 1122437)) (lf 55530505150531) (lf 679987) (lf 85769960357916)) (node (node (lf 1745043) (lf 1053968764695822438) (lf 1745043) (lf 1745043)) (lf 100344827939109294114947140) (lf 3473723) (lf 900819985864507432)) (node (node (lf 11476983971) (lf 1071984265803972646) (lf 11476983971) (lf 11476983971)) (lf 991319) (lf 900803497418096664) (lf 1026915279751872556)) (node (lf 35737416605737) (lf 127558718603460) (lf 128651921064042) (lf 100063612108854))) (node (node (node (lf 1663115) (lf 8043735291414593568844) (lf 1663115) (lf 1663115)) (lf 125908377215173) (lf 2023639) (lf 8412535038512355262492)) (node (node (lf 2214797335) (lf 127555160989744) (lf 2214797335) (lf 2214797335)) (lf 16040714443) (lf 3490133) (lf 102262634922024)) (node (lf 26940786663461) (lf 120410684874907) (lf 94567328481320) (lf 8412670155297269645356)) (node (lf 12819292327) (lf 9076870068535266164902) (lf 8486276976612030644248) (lf 8412670162993851039802))) (node (node (node (lf 1187975) (lf 112158240014412) (lf 1187975) (lf 1187975)) (lf 8486430125394151096454) (lf 1958111) (lf 1053928081825726492)) (node (node (lf 120409073901723) (lf 1044943974328483848) (lf 120409073901723) (lf 120409073901723)) (lf 5839167571) (lf 3539303) (lf 963886874261880872)) (node (lf 129205167022243) (lf 1826911) (lf 981886982677020730) (lf 837769590544482358)) (node (lf 4094124077) (lf 130857656139978) (lf 7822320290746845429784) (lf 981894675969933376))) (node (node (node (lf 9731940489) (lf 981902374564741206) (lf 9731940489) (lf 9731940489)) (lf 1044945627757707400) (lf 3260687) (lf 963856090218020892)) (node (node (lf 10671579287) (lf 6494019608349008805910) (lf 10671579287) (lf 10671579287)) (lf 14295916741) (lf 3424633) (lf 8053981224)) (node (lf 90673421238059478307602444) (lf 15772459235) (lf 112159515148364) (lf 8043735279319965663286)) (node (lf 12819292319) (lf 62129856929871) (lf 963853890657894424) (lf 116556286296128))))))
set_option maxRecDepth 524288 in
private def p17163 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe401e818693c310d422444a58886129224ec49d039d277e21a89dd8856130a24ec49d13b713fc22449d9807e00ec175834693af144c238840c893f139c24f4497892e144a4eac51309a60e4a4e9c4e707a525f64be83d29387113c0ef89c28823144c238841093a30de41ca49cf889e270a4e6c49b0925272e239850493930b6415549c7807e00ec4e3441d899e12cc20e8394938f0bc41b28348938b064c08f813893870fb40a5850b09ea07324e0c123085126fe214812303b526f610782e9049a0f0c12449bb8026268c17780ae93730fbc4ce49b786f224fa49ec93d089126d60f18204935300a44d4498385e2260a1cbc379072d26ce4d28079136300ec0ed49af83c6068c4a4497392e60f4a4d6c40f135711c428149a9805a0c3a4d3c42f1291269601e819500f1268e1c389a1888a10a24cbc2bb132d06c608081d3032a08020d5c1b100c606aa4cfc64b03ca1e8a4cec3770729266e178834281c70244071499985d60c024cbc21304bd093e26584e4848f091c003824e932b144c2388412932712fc28a4991888e0c5a4c7c51309ce0f524c6c2430741262e1bf83de93130a3c1a04987890614524c2c44701660c424c1c0dd068526061c1801692ff0e0c1c0801692fb1384285497b85d60d0219cc34d067125e6283820492ef056c1f049758a1613d40e8497389fe13924b8c1e501e30444078496f86f20f5219cc2e1067125b621f846892d7008c02b4969870a0f7a00ec01d00ad0d8e1b182f10681259607f809501c5254e19e8934817303fc06380b881cf038c0738099068113a61c684e8842f085c10a8428928f084412442b5856a097a49bc08b035d041e08380b8810b021428cc01f0a3124be1c283e492530ba411c424b8422092a318c37f07c9097615a825c8a33032c4b34517856a0982287c08f017114362588458896f11642588204842308441078428808f12dc28a4035806a011a116c2e504591096044842484cb09b413243d588960f521e9c44b07a50f4622583d0866f113419b4333889a0cca1cbc42d072d011601a8044853f0b2414f42fd885e0bf2224c42b0891073622781cc8673113419c4335889a0cd2280c44d126d074622781d0839f113c0e744f1925e18c226dc1e312510e662168398872710b41c94395885a0e52017c029005d134628084da892b140424a44cb8a021342259c50f0a19122e287848a896312cc25844a38966128a247c4b3091d121e2598486890b12cc24244c98996132225fc4cb097d12de26584b68907132c24144e789e2139a26ec4f109b9134e27884d289c3146427044d78a32135a22cc51708b1145628a84588a1b143422c450b8a161162289c51308b114462888458928b01fc00e8966928711344a244b5807a12d216dc03d05b511ae01e846a852700fc14940598072016209bc02b026d0a5601f8294853300fc14c413b805604ea09cc02b027104f6015813c82d300f40b44161807a05820b1c03d02c5059601e8164928300f44a04167807a059a12fc02d04bd02e601480b88067009c01940578072015a02ac03900a902ee01480ba926b00ec49a40e580760392071c03b01c503a601d80e884bb00b412e4105818e041227bc21312a513a61c58016891b13c424641f58696251a02dc05b03e909860168260805f007c01744a584b20c4a23fc03d128511de16f847a808f11dc023402f818a00ba236c4f3096612c4105429b807a063403c4297807e0a5a0dcc03f053506de0dc81b708f5016e236805a8843143c27b842088db11fc27484a48003000402d896508d90416047810488ef11dc02d447d88fa016a4a2c34b05c60d8419a450983c6067c105449b8a1e126a283c4ff0955130e224845909fa143c28644a78a1e130a24cc4990a32129a27fc50109fd12e628784b889df080c23ac47509310ae615c80788383018403384ee820b00a408281c1017113d628c849888f3142423c447b884211644a284f488ef11ec283847692cf009c01749658a1211f2073c03b01cd258e01e896292a300fc4a844e38a1e138a4b1c19502c913be01080548063009c0184497881e11c623884ee81d700ec075423984720c02239c473092d25860908428894f129c102495f81a603ba237c4ff08de12ac101495d833a080a257c4af040911d623a84a692b7129c248c519092112ee28084ba8943132426584a08983146426044f9866a1084262850109f125660088013071d12d6091819702c511ae0ca816085b7064c0b1422d85c20b9c1168001096a141c23542d585aa019416d431584260c524abc03f0576084c14d426584ca237a038c06b00e2005a4aac45909a214042884953805a0aec12e4951857a0a6a4a7c09305f5253621184270621047602f806d0231045e08e8061022d252e15b82d8884b06bc0398118862b00fc15d8292861f0c54212830e92931164101850d0a1e12a24a3c4590982251628c850a9287065c0b24941823e058249fc42b08920e5449ec4fd099f143c267493b88b212342788512927311341a78287067124de1a58334926b02640724933884e10941de83b7033604da432c31f064e2192498c93103ba079432849318cc207843d5492f83ca079c39146318cc2078c31842ef85da0bbc00b492d87e6068c209492b889e06cc0f581dd03990a7e1f88355053d24a60d183f302f1) (ReplayFast.packedGroup 6 0x2bf61798a7a9173113439a885f0eba205437f819f117126ae19885ec927326ac20944118346078c20848b9885e078c2858949098207a457e8938852f22e414b88ba9533078c0898a9908b12bfe1798428852f0acc14b4afd819a075a57dc1e31329125e0d1849695eb130419a486d8bda2bd443681a30e792be60d1840e95ef0af414a4ab186fa2bda53fca7f033604da059c0b315612bde12c8a7e95eb044c105483f86a620fa579c1a304152bc657883f907d61d02578c84107da1cb2577c2e10a0124e6170893895db001400a8248907f0d541a5883e95d70df44d04ae986aa205a568c38307022b424c1c36513052b761948adc92e725cc224433d867a0f9c1f6874290d71134225886a92af255c1864245800e013c1228a7695cf06844ca4ae5864a1dc2571c19f04052b8619687dc95bb179c19285f69487068c4ca49c9807200fc02e806b1391147e509851e9037290c40d8adc95bf0d2c4374ad995b22b42006c03b001a2aba56ec867063a209a2f5c5eb128617b256dc37b07fa0f4a56cc06f02c52b5e2e183210e8d076601d803d03b12b56301832110fd1786198831f065a1782569c2e914f52b4600b8acf81b62aba566c06506d52b2e1b088869593046c07c4ac7889a112c4484a7794ee0ab2558c1f708822ac40e3488f83aa12d4214474b8a16130449c47358e6a0fac1f683e70e6d0b1e16482c7105d1d263a4888f07da1d2a3a4c3e707e61d2242dc85b07da0f9c3ae4ac585d20c02561c1f703ad2b060fb81d4957f12cc44cc4a90415216e45183f30eb51d661a9834b10d51cd639a885b07f21d6239ac3f107e61cd23a7c89907e60fbc3a7489991320fdc3ac4abd80420152077c35701dd2aee1a5835510992ae62228ab7871210a255ac34b06ae1a02559c4ff15212ac616d81d4955f076c0eb819502c52ab61a586589557087449e4aa986ae198a257c4430851120e24184ae954f0d5c1aa866c954b0d541ab865495470d2c39e467186960d5c338446f88de112249ec3e9127a27b2550c2df10fd24fe095893e953f078c28a4a9d89ae13ea54dc377086224fa4c0c3a3073a09144c0495d83d2257254cc4b10a112a5e19f8428930b0bc44c24a95833a2522549c439085a130a548c431089127ee10c89fa8cd30d4c1ab83550cd12a3e08884b6951b06740c24a8b827e080a544c3eb07d22152543c08300ad007600e8188950b0be4070834293e7089c4f94a83844e0fd44f94a818632220253fc443076d29f6225837907d20e564aa839493f3112c1bc83e913f129ee21f842894d3018c0328a6894f3110c1e04a7783720acc15745d98bb2196a2f1c32d0662178a2d7c1110b5d29d61f789f289cb139426589ec94e701cc03a8a6893b7276c2724a7185a601e2537c2f3002d25be1f4896e94db07dc220846894d710f41e04a6982d200540dc429f84760a7a533c0ff012a0392532c9fd0371298e10e82fc81e7261c0794a61897e0bf252fc37707de27524c9c99305f9297627184eb0819206e18f832d1035296e00b82f585ea10a24c8c2f5016a264252cc00900de05a2286c50d040d295e169823d055d263e225898e94ab093c1ca4a5387ce2272528c325149f0c9c41a4a4d834a2652525c18d035d176608785d8949310b42cf40ef822203ba523c27107820f1a522c1111029290e1928327063220a2520c31f0bd5257e1f383e910e5167e22583e906f2263a2cec8a307de226a2cdc59b07ce0fa42ce459b8b360fbc2cf48df83c2257a133c26711bd0e5e1f4839693d70f9c4f540b9812a02e203fc10300fd254e0818952896b0f6425a49418326250251fc0dd068928f649d817a947704ac1fb899c9473063c09e4a3787de0e4a51ac37f073928ce15f819707b6102a518c43f05e20d94186499f86ca266a493c99f03ba078432b4851924e28c41f883ef10a128c6493889907ea216a493c3e707d60fa4429433d8e820fcc43c4265867a0994470433d84ce249a04cc877044e216203fc0990679007603f801c818b007c04780c5015d28be175834280f7040c071403580f60ac401a495f86a2257a516c389002d0b6e08f82da94570c6418f87fe9453056c0c2402380460152513c3f5072527ce218837713e611222c0c327063e1602512c3270a61288e17d84289443068c0f1820a943f10041e04923829624aa46fc26b1245098e46f826311b92876037805f035d286e06e81d6940f1104503492784da249a50cc37907d20e5250bc37d0739285621384230625236e46d88d6877f0f2c1e4837d07410eee1df84230775284e1968325063a161c506859494230a3c1ef4a0f80a60aba506c43f14110e661fb8398941706941054a09805a00a4174831291b704fc46d4a07805600a40fb81c6940b00b40158a0386fa0ef24adc95b04092806213812493ff075c0b4467d863e19f2106c2a1041a0a4a19ec33d01d527f617989fb843610a21ebc2bf07ae086c14a49f98a26139c1e844c789ce131a4fbc0bb038d27d60158139001a01e24f9c4fd099e0e4a27cc351089a06cc06984f893e30ba44f7c4470851145e13f8517050500c600f803093db0de41c9499785e20d044cb831693cf0a3c156429f86fa279a023c355008e0a7a4f5c3fd06f60f424f4c2310482005a497c03f007a24ba4f3c3c307350e66095839893cb0ddc216847a93c7)) (q (ReplayFast.packedGroup 6 0x3344c18ac7001a228c1fb8353130610b440a81e3048a142c26484e116220fec4b6835f15de224a006c3f703ae03344c18ac706a610fc216800d102622440f182e10966145425484c9066a2bcc1af8371160211a2006c983158e0d4c21f80bd001a201a05ec3f703aa05240eb80cd06a6260c21681e3048a142c26484e116220fec4b6835f01422bbc2fa40b981722c1c0fb80bd039502e61fb81e913062b1c1a9842d01ea02e40f18a7d025626bc37f40b993062b1c1a9843f100e2054006c00d009f0fdc21680b90966142c53e84eb09c2103c0b58b10801b0fdc19287e50ade295400683fb07fa204412c86cf025606844e884cd09aa133c260848709d6051c209812f05860b2453c87f1084e0e241c389bf002e0334027823d08220ce207ac81303c625240cf86fc817305b427584cf09c627440b88b1081671394588401b817203744c1801b08ae0d2c07a877f016626aa07ac7f5086a112428284b1014221b200dc0b901ba260c43585ed0012006c0fb80b315862b040668149097e15540fa8115085a078c12284b315a2132427e83fb12da0d7c280841b0891006e2f680f5161e07540a481d7019a260c435842d025a1d9c3c285590ab61dfc0f182450a16167c26484e1050e2c443b983fb12da1e1c1af81a315f60e5c2808995161a006c09482cd045904b64c1886b085a10d409682890ff504b621a898310d610fc216812d0513078c261412d886a07540a481d7019a15a42b287f513c213f427181f312de0a1c2c3832d025a04a4116893c83e7129c2718335162207c61af81b787f611a207ac0f5161d045619885b881eb07a44c1886b0bda10b407a876703c625240cf86a281eb10b44c185ed10d610d426181e3086a03d40f1812b0d8903d62f68586817303744c1886f06961d1443585ed085a1ffc05c80b30bee2a6437440b98f120d2c43d83790b1216143a285ed085a1ffc0f184b30a2612a424680b905ce0b9407a81e903e207cc0ea8149131e0a2443e84db15e604b40948115000103d63ff81e31292067c37440b9885a17b41a587450ffe078c25984a90f1221ec1bc8603014207a42fb81d7022606dc05c80f701ea082c472817711f1180e05089b5022617da2f6c3f707d21d022f5ca2b100507d619885d481bb02840fa80090e9e037421685ed064e033421685eb158e0d4c2fa83290c16180453885c28beb180c3a688930226078c58945ed80121d3c0eb81e9064e0d4c56385eb065218344d785c28bd70ca42ee41f5814207d22c3c9b70ff507d606e80090bea075c2c3842d0e9e21ac06681f506622b620fac5b90bda17ac0f181f495b3219c19085f68beb037443580090e9e10b40f48b15066217542dc85f515b217b258ac86f0e8a1ffc43e8ad9869626ba567c0a1039529560088ace88230a141534175834610441b8820a82db0de4207816d02ea29545884397850a068c0f1842d08b2123c0bf804109b6144c2698397079e087456c8410962712cc2548af28e9f1d3c1f383ed07d21d42551c35315452c461bc83d2937f26fc5574b0d889625544f64afb83c6068c51e446d88da104a56cc2c3054d2b4637189d38a260de44e944bf8eb221ac25f4a9f86f610e41fe83a782620e9a538c943099209120dcc2bf13f606e2168c2d114e1276e19c84c7898e0f423a4c01505f512f625e82fc8dc70d2c226873f0dc62a642f745f3887611ea2c3c5d506421fca25ec4bd09a627b2130c21704c116062168a7c897f21c43fd87410be612fc372455590d21cf43fa86e10bda12fe2168a988013002406ec0dd01422b0c0e5429786321802122c44b07da2a7a004c0ab00120914435833d0ff61d0443c887b0eb2078c21584590a2612c42388b110dc909160048afb064e1134004875b10b612fc40940098aaa0a5c0068245015600242c38ad10742028411d800b8bee0cbc4134009852e003412280ab06620cb43a48009001600a4016858115b20c3c23181d48e93155414b800d048a02ac56883a1014208ec2ef4555852e15544ed83530e9210bc2258b0d03c612cc27583271126068c496840f059a0ff4418829f11192c361228b0c961308ec1d045558aaa0c9c42d4555852e00341228b13064a0c9c395855516112c4e2258297048a12fc586c00d064a0c9c3f2856f161308ec56883a0897f0d342178297001a09140f18515097e0ca453180a1144a2b42531c34d05c2298c1d04afb864e22424edc3270e991b5e21889db13d50a5e14b842b0e6a02ac41f86d716120c9c435874110822bec3fd4b0981562c0e193887895f7068c1648afa8daf2c34225829708561cd4055883f16062c2439687e703c612cc25484eb0dae2c46284837312592c260558b09161f0cc405085b896132c24587833101421752587c2c9089610ac57d4b0d852e02ac58180a1160b0cc42fa4b03864e0a5e14b889108960a5c39a80ab107e21343a6886f1126201c164842f16050a5e14b8b0496170ca443d4b05815621ec19480a10c1522e642283290bd10a5e0558b050e8a2c140558297014217da14bcb0511721134055883f0ffe21140d1828705921ffc39a86e903560a5c54c4b09834606843624b0586522c14583c0a10b852c1619488b9015620fc58280a10bd12c1658280a10bb92c16164842f089a1cd4581c1a315f52c061fd8410917302ac41f88b910f9) (ReplayFast.packedGroup 6 0x22a407949f985d2090a490c3e715b5244e14783e4921b04340d1890f12260f3c486491786ae2b22244c35315bd015615282ad01060152144c44d085e0a220b9c3f307fa0dec244416f82de24840b9891882df05dc0b78916939f020415349b1863e0c9c3f949af86fe0e8215cc07706d5022e04582b884bb09c412e42b983220ae2277c1dd09dd1f2e4e0816887b70e141ed83b884ef20ec192887a806709dc019441b88961f2a005c00b065a106a4bcc3290f891fde19387f691fb0c9c38348eb95222a741bb83a891cf239c0b9816b11d5239e473816f11f923ce38e83270e4916e62dc89788f97113422787ca8133026444b48ed81be075a2d9c1db020207522d2c5a50226043c30945a58b6604442d2464783ca0774323414787d6051a46cc2e9095d234e0ee81b303d6273a2c1c327063e160a2c3c287149115860a5803f007200f401d804311e623b414380d30ac115f611f8ac48abf1134227855e8a1b0d541a5857c898f07742864333850e0fac2638332898b10b44fc44898b0e052c2628488918b0fcc4d748c389ea24aa068c35703c2113c0888abe819f033c06880009183230c46988c102d62312469c16f02e6234a468c03d1361230e46188d102ee23624e9c43d070a274a55bc44b07d60d742594a59887a2ada14dc1870312296414d464b86ae0d4c3254ad186ae195a564c3530cf52ae61ab83530ce52ab61a583570c992a861ab8aac95332a640ab81d49533005c07081d69453056c5148a97830e020402b4a8d844e1dfa4b5c2c90bd1137e23984de8a0f141c54842a3854625aa4eac37713a92a061f48b0c8c0710d43014a5194a2207a2f8c3310be129f622281c6848b091453c8259079529c61c283e0874f10e41d3497386f60ff44b94a55870a28fe20083e092bb06144ae81d4945b07740f5892b040628ae0a48a8c93db07ac4edc44f03ba2522240c19d090101ee1a3807b0681161e0ef858693a710041db49d18796249248ec02100b1090e12183008823104400b4109851e28fa081c1030211245621e84010771236e1788500837704c40dd48d5922a236c46a4915922a050c0a08918922b24540a2891c93771a540d2874291af04fc46b49b7952e076a4b0c19702d1232621c813110d913be49581eb09dd030e217835b096502fe06180bf1191231e06180bf118d071609e8139038a25824dac9c102c1039e08081d301cd16b64e0846a808b06cc0e740198032011209bc5ad0226197208fc11f032604da2adc18f035d025604a855a93570a3c1a3419b833604f24c7c42706860d1c10d8af68b730cc419385b892f31d1419485c292af0a441a0486b83c212ca240c4e710d503c60d9835703c203c40f5848109ea073a1e8ca5d07a112864a88956866b128419a4955885a274a42ec89b07ea2172184c309060e270249fc961027514fe01e8039030614fa49cc16502c2048c1ef48f986fe0f82472c38512ed011e1f880469123034c4a141bb836606ea438c955144d21b60d981eb037521ae4308149030903be0f280ee90d3014c156422d87d208b2430c3e9162119c61a986708eff0fa44f6474b802a26ea20ec42d08391d061a785108e770694371c9390891182e0d2894884930094124460392f211222fdc1e30346081a2fcc327065a208a2fac5f511460fc442e45f587ce0fac42f45f387c225041e04569807600e42b445ed807200fc15645df816a285211bc381046e0e6a290c32d0662148226ac35315d10f3626a83cc8b3f0e0c1ce4589802e036c0eb4447888e2bfa2c3c14b02f10bd622182f48b0b0d4c1aa88448ad301740338ac8821304240eb41a980ba01a40d4456585e227ba2adc0ff0175156608080ea89870c9c2614555832a05a2280c2190525135619684d489cb078c5714199833204e2160c2c104bd138614582a482e305c4550886e89ab1dbc266c3270ee1131627083d289870cb43d74097812e10a225fc09d002d12363958487864a1d1223bca130a8111be0cd813888370c9c19885de80172b740054411888e0bd21eac05305550f365728788872f0dc41c3c7e5064a1ffa1b8c32715c10b9e012894685cb024c21442a7832206ba144c2e1069a07ca122c4430771041e1898107061908f60a4828507a908b61bc83d0844b0b8416f880083e3089c0f841f586f217ca0f9caf50a1503660fd80d903ad07c6112881882eb10ec23b417185c20b8c433404f87fa013a0b6c31f066217ea0a3c44b069e1d2a097c443085204b61c38a2c82532ae400b4115886a0de41f4893e81eb0c7c193873a801302ac00440dd863e0cc42fc40bd891612a200dc2f3070e12ba006c3f707d21d6a004c01b0012003419387f70e7e21c41f680bd10d210ac05086e2817b260c05cc31f10c1006e006800910ea00243a9889b07da112c1a9842f101a078c12284b3099212a405c888905c20c64440843f017a075c0ea80cd02920ce4577801b079a05d444e40bd83c607a44a4819f0ded02e64c18a808167068c237401b83c6091428584c909c20cd40f883d2801b037400d8327130602e40eb81d5001a1d7421f814906a603343a682e10eb60fa40f984eb016625b41af836715de299426284cb13da0874113873901ee0ab2059c75b06f20fa43a68149019a0fec0dc89db01661034143821d05861ce407b82a6801b02e40ea814903ae))) (q (q (ReplayFast.packedGroup 6 0x1bc2b3806d00be00ac013811b0226287409f40c1918203040bb4029805a01bc0e585310ace00ac0148a07088214740e381dd03d20a042928433089214142588203034a14ba140c06f141a289429140bf87fa235a016ca13017e0a041c8806f005a00ac01485490a9e072c3fa832b088a0e942a289a9142a119c2ed43a58a9e01bc191851a8657284c05f8281072201bc016802b00520cac1d285451352285422183c108ce1fd21d2c58f00de28340b743918a920f0c2a0432b86560e4447b854a872302fc03783230a550cae2198477005a009c13d821d127a151a140c06f142600b40158029004e0cac21e83bd142a0e441d282810a3e0c8c2bb43a5872200b4014802b065610f41de8a1511ee28142cd83bb07f6284c01382c3074a149c2bb85910b1a09fc206821d09d6133c3bf452780de00b401384330646147c2968527155609fa1d2c06f0a5e0c8c2c94391805a00a4015832b087a0ef450a806f0a620c842ca432b8a9202fe2a78a130a8201bc28d8a1d086215342248505096213f427180bf072214f40c281491242152c19589ae87230e442a340bf8ace00a401381a3017e2882195c23f06550e461c8854c86570cac2a143919426150454884fd099e0ddc51b821d07220e940168027078e09fa3a0c3c711a914e61f3847a8a6f10c41f383fd12110476226874080df047405085390ace01bc02f802b004e06bc0538537120a150a08ec0a10239282602981888a73028419385670a7201bc02f802b004e153c0d780c9120b044409f487187ea0ddc438456f83ba29022b6c3f513b9159e2b78567063e15b22b3c56f087e2824193856691ef00b40158385080229aa3fac02b005229f40e5450188c225da127c42d14bd06ee0f581bb13962a42116c77f049e08b2246c32709190cee214833b057a1402076c91111ee03b448245f1833e06943ae4447885a10bc43a4411888e104214bc5f1052d0b8e17187f494df07845374ae388520be617c8ae295cb137c2524ae385ee005a570c79f102a07ac3ed4adf864e18ea4d1c21913452b761b5846895b71bfc34d81a30d9d2b6617f894e86670d3c1bd83fd066525ce2188972930f2194443831910f90e361c6815907c119ae1aa83570cd50cd619a894c84131234193820889c308bc27043038606178419085e6841308243a146a38d560c9c35140ef81de0d5c4c34ad58bc21804197882880470aac01182a4801b00343a983ed11352b461f8850a931b056409242438486109c4c64ac9946a2b1611d83c893cb0fbc4f24abf82222a760698498951f034c5204a87885a0fbc08c495b92b623224e6ca41139a2322540c42d150129be069844f05120dbc465449983d6126452048df885a291a241c48311bd299600b838d13e121e61e18a16908721e41f5884285670abc1598a648c0707ac30147d1844e1f4a3dbc7b707ea1f423dac3ef07e21ed219ac2c1142901161ad80d305c20cd40224033810e00ca52bc3270f45291e1ab8a8e91d710c44754a4586ae194a520c1eb0089289e1a98ad094070c9c3d9484190820f9c42146d98db20fbc36d497185e20d944cf843f12ca0c4248aca450d15235e1f98af8828b051446b474b86ae25c232fc38512290a8e04182a2801f003c3a545db948e0f2a027c44b009d037606e8ad48093012452b45af8b5e043c089865e8b5f16bc2ed49e7885a0342263c44f098d26ee2168994935b10b40d28abe92ab096413d48f587e223d249dc133024907ce1a880d303e524264d6844891f70df44c648f383ca182a474c1e50a21239e14783e507c6109c22f834082ff079c021835d127605fa39ec40112d11c9e216842f103d1c1e1c2838902d112be147807b05f202bc012802113cd05de0bb88e711d10c4e1be84ae811f0c4c0478106890f057c092420991e60c9c38e88f301ea10fc24383270e4e10ac2dc88fb12121c1c21a84490a06141423884b112aa103c209873d07f60dcc1b28209130b07a4234495587e20fbc19e872d0e7e0dfc584473d8e7a1134551890703ca02843144909839216e2479c8fb0e8a0c643a388f31212114c2268451089e112c3a687190eb6260c47f86330bee247e088846c92131d144798353085e12342dc88fb12121d4c1f7891f120d24261a9842f123e2424483491f83ca0284319490b86ca2612484c3f110b626bc11d8738920f26542598373113123ee47d88f28843113c0d9842091f723ec19381a50d3523fe1b282f113110e9e27684d1074d23ee4dd871c890f0cb424346459226109c4d5419b8762066a1d1c23b07451896322862503ba188a322c1e303be19120bbc04111ce23ec0bb88fe800b001400880ae90d702a404e812c8233113c43540fd81fa04640318200919f052c49044bd844e12f226fc09314dd127e0dd84df074d07361e9849f039904a64d18128919b25fc1d048cb83c2261c46f44758122039215fc021150d015e0108056841b0f940c382bf0419050e0f5892b08ea081a09fc143027e233c0a0890a827f051409f88cc828724244658143120d246e0ad818691eb0b24206421b84360a62477c3e912a9238e48f891b0282238a454c227144d229e12c8a028bef1d7416487388be30cc42fb416f864e17c20b5c16f11ee23bc0b588f48bef0c841948866852f229c14b85f6914f0c9c52043c5870a0dfc1e240f3914e) (ReplayFast.packedGroup 6 0x2b044e283ba899f0b9405744cd90820fc442144c58c261ab406986c8897f0fcc1f88732895b1fbc1fc8722893b0c9c582448d8dce0c6c375418f8272063c0c2448b80c601dc16b4411864e1042240c0b5038d11fe18f87ba88fb0c9c5784137822204da0e2c18f038911e64ac82e488ef078c0f2862c88a30c7c1938862888b0c9c2f7440d8c4a10340f081e70e1d0af651782bd03eb0bac03d410b83ea10a205bc0b70215107e1758428882f07d44d04411863e1b7a007c007001d0f7e05683de881b079431243b7884e0c1c1db4317884e0ed418b40e9812203a21ffc331063e17fa0bfc3f902fd0f7e04f801687770eec0eb43c5958607dc1ddc095038d0e460fb8a1a8717112c52340c383ca030a179c2f3025d0a36146805485230a441ef417782ee25a21b3c36109f10cde4e08166829b0444079c04301e500660f289de8003000405383bb0722053419b838b06ae0cdc000836707de0e2c216801911d2025c26582e914f60dd404b82e9146e087418043bb8ba20cc43f243a585d204ba1c8c0a7000105360a6883c8717199c19885a686cf178c41a435f887a04b42144359887a1004234434386ce01e219bc0ab00010cae23f896308d10c0e200847e85f3052c2774027804e2b8a177c02705f10b56013841085a3009c57242cb804e2992163c02711990aee01384de825b009c096412f804e04ba159c02710d504a601381288117009c04542ad804e2a62140c02712fd097e0138a5a8497009c2c44247804e0b42116c027130108a601389e8801f009c007421f804e2692109c027136501e60138078802f009c00b41f5804e0bba0e7c027126506d627184d880030004412881f0fba06d433281e506ae002c00c83ef104e277c0e4876e836b0284005417b8222288206bc38b15f900061cb8a4f00020d4c39383270cce079400c883d07de035a000c353072e293c000817b1392206c3938327107a0fbc0da883d0032035e06b86d4836b260c21f81e3091a02a402981b504960acc156417b848e0b54193817a836b02a40ad809d03aa03ec280417789ee0f02023c0cd133d000610980010e4e294402381cf107a1f940bb83ef104e0d4c0da81dd0032142c27a81b3148224ac0668149133e0d0c322882905ba07d441d41cf8002084c1cb881b036a07744cf81b3086a07ac066849c82f7206441e817b05922742023ca510426000400c8047104a209c3ee83ef03ba073a023ca51072e097c10981dd09aa0004393801907de142c27a821f103205ec0238319050a20a417883650692033452081b4843f00641f781cf89aa277c0dac81b0016242c1e64147870a17ca084c1eb148d0006000881d104a1f741a5881f0e4e1ebc0ee83ef00321b4406bc1a5120d000614087270002035c1098a4f064e20f41f7834d021220ec3f2801908b2128c0da81470ee106d60d981eb125629044e1814901a61cac33381a780a6061a0a7c47107de120420740d78502293c06b83ef04bd053619885e481af1c9c527821301ae0c9c0a3c1c90652179a084c1dd064e1f9206bc34d0032042406b845909460f341cb8019125605244ef8a55107104261a682e100320ddc26681b3087211ec06bc1dd072d0356143822c800306d408488510e4e006415d881d0f5e15d441188250ae6207c4138287058e208421e87dd050e0d3c0ee8ad1161a292426284c109ea087c114814f029a0fec1ff81a70002051c19b841f06be26140e7400181aa035c00041a78596069c4ca42c78dae209215dc1090426293c428839706b21c9c00c81dd0a26144426984ff044e1dfc454883b0832112212fc327107907c60088748821304241e589d3062a1cf2084c1b50212084c0f8881d104e208412f8431069e00644ee41f186b20424109872714a2089c15d801903e2275441b41f1803207c412787e283e300640f8832710710aee08481dd0fc21f944f987e28427084c3d742b183c22772140c3271061097e0ee87dc843310c44ee4213864e1ec20f8c1dd049d06d640c8327102d06c61138a5e82130fc41fa883281cf057c0ea409393120424213828f1226039c1a240198126112c00c85f91075062e1e4839c82f7209c0f8883482ef0d9440d401981260064005881b05e210fc1b2899f121628c41a082130576097c2008a55036211a208dc02705f2255c00b4093814e024c04b40fb804e13a2049c0a70032024c0568027133e037c1b28a8512f610fc4ec82eb025e27f44cb80170a1e2704560405b8802239200cc44d105e05dc22687df089620b42bd85790126105c22884531062046c22484fd0a06141424584710962016c1e289770e52068c4968a2104060b1c16282cf01f604440c5847d07c211e40a484db003205ea02dc41708921414258844d0fbe15ec2bc844f08a2114c10c882b0da60694101820b117e016c0da8131147222ca10cc177089a1f7c225882d0126239439481a3035622fa0bbc44d106211340bb4089822202220bbc3fb023620ba044c0891441046e20b844d0fbe114448481a50da5025e1818ad48127113c3d88093014e130a049c44f0f620cc42e44089895a11c446b407d86ca0c42037c15700a601bc1078219055901be0138093002d016e07d89090dc6062c158807d00b501b6119830080bf009c05484be805b0224525402b812e02ea014c36103c207ca013c029005a)) (q (ReplayFast.packedGroup 6 0x23f2070c44b0032038419e842b096612a426f85f30d4615140d2820b06e6265219ecacf0032137c19e43538b92163a19ec5f303ca2b7a189c0090a4504be193878081c30fa41f5877681bf044430140c3865a000200cc0c300322b3c26f80df03ca10d42248505096204441058b03034a14b206fc3270ced01f606382f1087e01f2061c01903960c9c05387fa80332b3c06180df01c2006409789f9064e10d4224850308e2137422585d9067a0dc44ef83530ce2150c178831281c304bc00c874f03960384053832708410dc62a084f113b903860e580c3025e006400480a30e9e0c9c21a844909fa126c225859113be11444cf80cd0ade195c3df4019886a04bc2248505096213f424d80df0186072c00c89f9024a029404d8a2d055a08ec2614019825e072c5678019014e10d42248505096213f424d8371064e112c493895f13bd00661938acf018604bc0e580a712be029421a84490a06112c00c89df157219c42f3857501c2267a00cc95f086a112428184dd08ae07942a780190c2e24f40d28a9f043a1b8c33a82c3059a032c4aa800088a32a8c1a589230f79108622585d913be2ae41ab862886e328b432542e385c21082097cacf025e072c0538a270bde112c21a845113b904be0e580df014e04bc052809b055a08ec1b8412f8396030c56780a7144e0c9c4af856b089610d422489dd0a06249c26e80a505c6026c00d812f002e0bc4312411586ba0d3c32c40df8896072c06f811509c2029c23e866913bd13862288327014e1762228c327014e162208ac0df0396002405182d1022a10d422484fd09360c9c2f2872d1246280a08ac0df0012072c05182d1086a0452168c3270b21037e22581cb159e037c05386690a8e277a06fcacf0186072c06f84df086a112428184dd03ca0cb419386650c2e0b44339853d0c6a153a168c1e50c2e10d422a893d043a032c168827b05861cec2a742d184a20964316867481bf0c9c21a84490a0613740538397124e037c3fb853d05c5037e36280a50ad610d4224850309ba24f406f821d0196031c13d848b126e0afc171818302ae0b42177c1eb151621b208ac32708961f9c1f5835513b9037e12882590c5a1fe2061c1cb0c5e156c21a84490a06137422880a70172045421a80a701720de41f4893d043a160c40d84490a0a12c427e84e30936112c11e8a2d0b26079406189df08fe19c4052895d013605240a9815712de0bbc00b828501be091c270411581ea0454208455b8396156c21a84490a0613742284635953e19d2228c0a7103621e44328411153e11422adc1cb0ab62b3c05386688ab710d4317844909fa112c567855b07d227740f284df0b25156e215867d03ca2adc31a423581a615ba092c9e3014a026c1568281046a005c0ab8185030e0494040855a8c53185c08a86288033112c4af80190ce50d4e1a980bf153e1a5232bc713022a1aca324c2bf050514364ec850c8bcb112c1f585e48c6f018c4ff4635863e211a171c7fd0ff22a7c3624225844a0b8a317c1cb014e26c2316c13111d518960ab81db83b616cc23a45fd863e17f22ddc31f0b75035611380d48b530c7c2d44423847e108a2eac3270ba918861be88d888870434221402d941200b40d3453d878614f22ffc2c90f6517e651585368be70c9c3b3447988f202ba2f7c3ed07ce1c8a2f3c5410bce150a1a1c3690685179e1fe814e8bcb0d544ef45d983ca078c31445d183ca077431a45c983ca078c310444382261982211c09f015a0ab211bc9e3046e167c1ef431788460c5a1dbc443076d16fe0ee89cc837710c40dd439b87ce25ca116c39b045914061e18ab0888f0f0c280420f841e2b621cdc3810735033e2158446806f00dc06741f3889e07ca2d5c44b12f9083610683e08b4f113c465449f8872127a25ec3f509790f461f383d0858f112c477414383ba050a156c9e3058d07660ec82ac847b069c11e88688b3716bc1f485958b2a04442ec45958cb6044c2d54593864e0c7c33745918b221c740ef87a28b23078c0ee87128b1f18dc0f387028b1b1d7c0f086368b131c740f386568af715ec32a81e70e3515ee0f181e50c4d15e62bc87a103c219522bcc1e503ba192215ec051004a29da14ac1f5052a01d407182bc8aef0844126c0250499042e21e810a849310a410882ff0491042e096810a8aeb271c178812e842707ec0fc821285c70b8c3f94573933214342b3c5670601023e12c844305d2023a2b3c2ed07bd153e33c81e50ff9085610a864f03ca1e9a210c42109f908560ee81e10cb5073e00a8215039d15361a8878e8a97254c2144549864e0c7c3be4547864e13322a2c3270f0d150e1a983570ce915061a983570cf114f612c859f06fa29fc2804531886a10c43c940df81be0d1a058c2590162040c187452f889e112c35d40b9864e02e2219c4310865135619885be88ef11dc26a865a8a5b0c9c372452b8a5618bc0f1865c8a5707940f387208a4f0c9c3c1444586621112292c35506a61dca291c52303c6077438045238ebe077c381450f86ae143a28fc35306ae18ea28ec35506ae185228dc111098d143e1aa86388a03110c45344f982221422219c433086a1e2a274c7ef06ba198226fc0a70395136e1ae83510ee913560f3871e873708d41cd4403830e061404080568527100c149418f938a063a1ddc44103ee) (ReplayFast.packedGroup 6 0x15c633d8443863219fa05bc0b714de0c6443f40b790ce2244437407980f20d0c0ff80b680ab01542f685c0865f0ff424b410d893e043419785dc821b10342b88101021a110a079c1e70d16217c079875c8bd31e9c088864e8b431f1c18c87c48b33220418c88748aff1f5c343888d151e1e6a2b1c7d303d61e5a2b0c80d11361f4c3cb88d30ea51566226844f0f49155e2ac88d7089e1c6214ac883063221da078c8550fa61a0c3cb88890ea6010c07841f5852a27ec0fa414d822e053229dc5a10a76158c2ab857f0ac216621ebc6171186142a149c03f05260f92089c617022610b431741138c2e15c42598113113106c619487fe8203077c25b860d15c1038e06781b1102901ee1788365133e01ec071810107ae25b2299c42f148d06b602e8069035a14ca2e1c78910f61d1449187c4829b05342ee45b1889e291a0a6caa70b8617a40a685b0821f045c55381e7021d03ce48a80f28c5f20342ca85a28c5b045c2168595115918ae4a382ac8b1f278c14040998b1e0b1c1fe80988b1f093c2c745d5889e112c3ec45c7902a20342ea88108b47222434187d3153a1e5a2b8c5b10b8e291a0a1c14b028514ce034806b0a7614cc2b885570b42168c205890c8c53201c53787fe8c2f07940ee8652821f043c392410d8c2e231408684b68bef177419088028ab3275c24b85f680ff156403f84688c4f0584235807300ee101456e41b1901a06c43ff46178c2e183230cc16108d612d4039807715b9185e08985c68c1b116425b84b114421c640f5870c821f198c3f8810f01e5011657080448b8f173c0f585c6821b04342e1460987f20fcc42f46078a9226c4277847e8c0b28a4010891a8c070fbc4ef40078ad60f941f0800705250b660b7844514ea1272011c2d90045157e1088a228a53008405743a584fe0e92148c03f007a03ec1488016872710ac2af852112521374286851109960e4c19885288acf027c05680170422159a300c4d70a15107e4ec841e8a9b153432045f9928229522f7c507064e1cfc1f988728a0f0fbc1fb83270e8505ee226844f02f6141c3e4458d8ade163449545e7889e11fe193847e82f7113c22685250e2a1e940bd864c8a4f10c421a85268bcb113422783270f7917164ee89df08620cc42e2457b93ba277c21887628a8f0ba404f80ad01f629ea295c3270f8511de22a852b0af611dc4f985468bc303dc0b5423391a202b411983de8bb317641f983f71015176639183ef0e3d024e23180928b1b052406686448987044c08740ef90261a2426180ee83cf079c2c687248b672abc2d98474883f03ec20f410f8bba043c33145b380e6058c2d945d78f8a28b43c445d59026013c39245d381a6222a2e8c8090f521974158c3ef056106c640881b10fe1125e0f18496821b043431945c9808628f21dcc38507c225041dc4591913a2314406452d834613ba261c81303ca1a2224fc4c30eba0fbc3a941df83be164223ec47d093e14b22e0c9fb002d16f610b807104c103ae03080ea83bf077c0f187ac8b2f17740ee85ce8b231c640ee87248b1f2a0444f43eb90f60fac3e24583872a160c44e458d83c60794319458b90fa0b2442240f181a603c22c4c9dd0dc624c22c1c3ef07ea217a2b5ca9703090d361a6886f06a219ea2adc56f10de034c33d454f93be152218ec2cd0639151e2ec858883cf079c0f18662872b0fc41f78854851b10b41ca423384660a322a1ca191372227a2a0c44d089e1f3a24fc3f307de16f4194873e88fb11f424f452d8b820ca43a14525889a113c3e645239146160444e451f8b06162c18c8596808b21f43cf868b112601143ed450f8c0e0ca443a44f78c120ca443b44f1862e09b2273c22f048e09f2270c2c91329137626e83f307e20fbc39844dd89ba1d441fc885289bb0fd41fb873689b721f4194860c89870fcc1fb889c893f0fcc1fb860488fb0fcc1fb832910e5115e04e80a9050210a2134c26900010e96131800085eb02b41d242f3870a09b617a82f3002d09ae1c288d884d309b4135826911c109b646e826d12491146197832d0b6d039e0738008863b20f416488188337047c0cd88f8812f0c7404b43e3846627241ef431d8bc20c721d7c4f7075e262a01fc3e107c600fc07d4421804a133a009c013000e02ba133c3fd081d009e468802684c7099c131431d865e0c7430043eb82961d121a6c35b069a1a021d3c37b07fa127a1cdc12b0df90dc61d388f486ab0c9c196882486a70d541a5884a86471fa419185d2867b175c191880086270c4c1ae834f0c550c4e31383510e5d045608a87eb06a2195211ec619069a185a097ca09034e06343e540a38662175200cc0a30032072c19380a70f09038626d8639069e18f2051c0a30032072c05380a10a3d028e05180190896072c09780a7047a03841e6829f0a4e10c44ee83ed11f908f6053809b014a0ab411d83cc825f006419e84df06e2137c19e80a30032112c215812f07d20de45408513043a139c11e86a30be60c9c21584b3095218ec0888a0b0a8903861898352814700640e580a301c2112c00c84df073610841f580190856144c23883cd0a92277421885270a0215141fd88f48737137c0708019039615241e680a106a614f42a285270bf20e6a070c01903960384051c5250146143a210c3270ee50dce2e8858c86e304bc2c086a30256)))) (q (q (q (ReplayFast.packedGroup 6 0x152407a847f136206844f6414b8cc61eb4409814b100d0a3e1bc826782560a32120c1ab0d361bf435f861f15b61bcc0a5c14b01a6240a06ac6dd0de61bdc37e80d50dd106d64f581b5153d02e63dc866d10b21fc430b884c816f02e400c84370baa173426f80b7122e0b7c14780cf07d206f425984d909d6192c120879b0f3a1e7c0d282668483006448b85d50b9a0ac4120428f8032173448b82df03960c141478345803217d448b85d50b9a090418c842f0ffe19ec43e858b034a247a18cc4b30a1612a426c84f5145a192a182c9e3014a026c1568ac5045909063ec87c50fb610bc1f3824085bf10dc2ea86fd0df61aac35f86ed0dd21bfc1bd81b305be10bc29c42ef9136227444b879706e22152158c42d07d212cc288849309521364265864b05de1702120c5d50fae1f6452287db0c022a7a0dec7d31136227444b87970ac60e9a08cc3310b5102e605b82b109be090406780b9086e04642cc81bd051f0c643c441bd930e0fbc28d844f122e06cc0de88e7051e17340a480cd12e906f60d9898707de113c48b81bd068a078422141bd8366261c1f7844f122e21dc33d886706ee04c40f08a8708f6124c18281bc868b144c269829506ee279445485ba8233137c2d080b989be02dc12080cf0172152423f859310ca27841f784fd06ae0462147c28f13560d14213845f142109064f18645135e28d41e482410ad60564114809b052d0ac626f80b70caa0ac406785410b4216641b3844306ce0c640d98987086e05c433881e113ca0a5218cc3190f190d9e21b817110ee19ec3c4886706ce21ba158c0b709be195433884330c9e113c05c85930562219232ac645000d193e26f847e8c8b2b244d7400793c60dfc4d78a35000e0f240ac82290136072a31dc7f10dba19b431ac1eb11e513b627687fe8c53089c43843f587ea0fbc21d87ef0376215a2e7c2290791172e08b85a512010c863e383210b9d126608884988b7f222437b87d30d06225c3cb80d30b7e203218fc331063e172a21dc3f50db110de21d878d086e1e6a21dc4390876220a239c4730b6d0e761ce860d958a0e82296c2f90a5916ee16f88488b6b221418c887a8b3f067c068452d803217aa268c4d110250be648b852d05f210bc31a413b8276066c2cf452f87f21fba283c60d0d320fe436d44ed8c5219ea26bc63b0e49132639187170eaa232438542258d2a0c6c34b40b7844a02da1adc16d0256040619885ba81e70cc418f85b4816f072c06480cb014e03cc06781ab078e0d6c24f89170c9a02dc08084c9089e1eb21adc3c7035600641ad88e7023e235428d435b881a19c4283835a81e7247407941098e32113c08443ed8d06044440640f38cd2033c20681ab078e13741ad85eb0b420fb4079844f034a04242c8812b12310d6e21985e713b908f611e835106b61b82268c1a107fa103c27584ed09c613444678a9f0ec911ce19086ec844b072c053840d044a00640bf89170a5a175442d842f0a16135c2b886350c9508960e580c9081a26bc51a83c90476247433484730c12089407986450a5e198a239c9af146a0f2411d8433089213fc23985928a5f182433481a50c8218f225fc4bf07e60fc4382871103761c6a084c40d0e1a1c6431981090e49146e20883ed8dda0c6437442f98c66067c17c417f803214bc37e86cf0d36245c1f6817e8203033c48b849f0c9e1644080851b122a04ac0d2871901a218ca327c44f117e06940cf87168c9b1bdc367861f0d7e2b6c4f3464b80321db44088815153e204a31ac0190baa216c31a46458bd619064c38609034a0444236858b059215fe18c8848844b1b3c11286fe88e710ac33489b1130e11fc317844f11d10d9e1bb836685f3194c32182f90d1105fe37e86e90d561afc0a5842f07ad03c62a080f1101a1b3c39286630fe210b4095817f03422052078cab5093e150420680f1085a11640808473094604442bf861f0ca6232432145078a0e02e2022c8931596011231ec67b0ca6190c21789ec8c771c343ab87190c66185c3a642258dd2187c34d86bf15b610bc1f980d08053150440387ff0cc6200c3d68225085e00a231cc42f0c6b0444080462f87e603d2021c1a10262010c478462990de1e2443b86e90f8a185e06985be8aaf18242ab88f50fe10dc61fe837b06e11826304873907e21d72306c3f307e21a4a0fdc1fb11d917ee3ff81e50cf5043600081df0a822ad4317842d021917b620082908bbb250c3c645cd8c2e198c0f087ac8b231d4c2b185908b870bac4ec8a5907bd16ae2fc865e826f16bc1fe81368b3b04443284543889a113c2e643e98b3a0fa4529452390ee21ec1bd88770cf621f443d81e507ce0ff42d54173801a144429184cb0a861f4c44b87531136068c0b9452d8f8a1e243ff874510fa0fac29645c18a86148a2b1c563101902de05b86170b821eb205bc541122e02dc28a45c1922e18a4331455b8a22116425d84a305fa1e242ad87fe8b1b1f1419287b08ac3157c1d0451b819e127c206851309a6146c40688111372205228dc0cf093e103428984d30b82116425185610a362674450451b93721a1c3cd875703d6068c28d45618f2e16342b045c18fae1f4c4dc87da8993033c24f840d08b212c425185710bd6168426485c10632221a2e0c11106321d1c3c681eb0bf513263c4858d0b8502de26485a1016e) (ReplayFast.packedGroup 6 0x442158019003a02dc06188ff0c8a137c06f880f0ed61eac40588050ffa10c4548837705c5037e2a28435089213f427d849b092214ac464856f0ba61a12061c0b7003a24c400c8011000e030c407876b0f56202c2748431089e0fd44ee40c3926219ac06f80c30f321de43ca84310ad9030e21a89df0892272c06140df92e21492061c7b711920fd444a40b7803a24c400c80110d9a1af4354861d016e23fc55f86f0816f007435e844f0c3a1aa437c89310032001c36d86f506ba10ec549401d8032004405b801d11fe19142ac8aa109be030c2f9843501c22772061c3ef0fed007605b80c3003200a40088007078e007406f844f14ad037e552810d06e6037a00ec0fd154a10fc1748971127e156406f8579042a0dcc16484350dc617440ce8a9b003a051206fc0fd0856144427f89e115221da205bc0c3003200440d280b711fe19141e380df09be19c408980e10229044e226844f117e1d8451c811281bf069422a83ef0a62112428284b10406082c2f4811103d618fa05bc0c30032004405b8669000e037c070811512e21792070c327124d001e014801112e2001a05bc0c3003200a4008843f05d225c449f800701c20f1c06f813b06e602dc22780a70b8902de05b87608277069421a86e30226277c16485788227113422788b302621f2206fc3f107de1ed442781bb0eed030e00c80c30d3a1ab43098357089e078406f86c30c8a180c36540df87e2277a061c0190022030c06f88ff0c8a072c053867102260fbc0ba844f04dd044e06186b70d4a1bbc55f861a81bf037c1f8851d018610ac008897102ea113c4ef851115661a9a06fc0c30d62185406f86a0821b03f421a89dd0ba215e410a8a83124d03f61f883ef0fd9030e0ee81e50c2100a6014801901861d743cf87db0dfe205448a88a3033e050a061c0290032216c02280c31022134439240c38052006402284df05f100a62068029018603c657088a10f3e1f6c37f8815122a256a061c029081a004402280c301e223fc55a854109ae068407e87ad0cc6201c069810d0ffe10bc144836d1329043600888ff0052029c494817f021903f60148045002203c447f84d703422ad4061811301fa18f2089c029008a004407888ff09ae06842a08ab50186029c0bf811281e300440148045018606ac2068aa701e21eb440887250eda1fc4227813103420b244ca842d116204ec40640f1805201140d2801101862a9c078863d12e203f627685410c7103c6014801112e205fc07840c38c120fcc47f84d6808b06ac34d86ab0d7e187c56d86cf07e607ac1ab8111098e22ac07e88b480531034008842b008a05ec01488ff0a4a030c14685110a9a0b7c55040c3802200a447f804502f610340618353101e17643fe876b100a19843d58a9101a606cc27e849b094e074419c8149050a18c21a9c54505bf10d422484fb0a0a124425884c909ca14240f5859c81870044014892902fe030a014c04502f610ac206866b00520a342558511089e1c5c3d584f90ca10a3621584ff092a2a4426487d50d0a167c4074029808a05ec00884dd02fe0a3401484ac851b1c2c1fc8778805310d401481eb0a5505ee20686cd0d7a1aa406f861c808b00444b88045081a00440bd82df051a137c33842df85be011400883f307de0d4c47e840d13c214142588361064e1c721b0c1a50416080c0f581110c450d4e053892902fe178a16fc04502f6103400880e1097e0a36146817f022b10ac28884ff0a4e1122070c35301c22ab40dd8114851b10ac28884ff13c2277420c84310a620a340958708808b00444b8804509be08f2022c40d008a0fcc0ba844f09be09be4ef86a282ff0ba41bf8a7a82eb2ab435a80b7889a15ea022c40d0d22183c34680df0d1d00a622484fb0a0a124425884c909ca14ba008c01109be00a402285a08053004426f8917005202dc13780cf06c217541f4817f021211642588175102a2b8448a820482eb1754067891705be0d9c3ff880d0eda05d44014367819e245c0d280d181a218f21b0c0cf122e0e1420083e11422052428d85830b42113c2f583d70f3e113c0d283d7132a0b243bd426f89be0d4405b41098d7e194c52287db0fa61eb408889ac8053004426f85a1005201160f08570805302dc00884df0b4205c42a08ab5008a0d44067859907de142c01481090982069431e826f0c6a034c2ee435190f2206a1a7c6ab03e6187a16fc253102509be37986350f21094e34486fd0c6a1e7211ac2350d020d3c336423586ba0d4442641f38d9e08d43794011803202dc1c2840107c20524008841110ca26c40d286068023004405b8019087a0e14497840107c20e3408f81770782094c1ef417f819e175437e86ab0d7e1bb437486f702eb0de40d9817482131bb430f81090de503d647c898b0786047c1ed401189be02dc07a80110a5a05fa084c36103e5004626f80b701ea103421e8385080217e42d583c106ce0f0c129826f019e127c0088a110a3604243ed868b15c216c440a4109893e033c0d5810903420b7c22788b70f8a1f443dc42df819e127c08481a1122e10342898591132a134c2c58399044e1ee431d877a80230e1421e8a3f0c4e05744da801105f503d6206843d00320e1420085f90b5603d4508866905be179c2a74367875e0f2a16fc38509ba0f0c0bb40f590ca146c31786710856)) (q (ReplayFast.packedGroup 6 0x57c11981cb01fb03f428d411b828a10f408d4145800e03c40a1c8d10396026c052822d0502183209dc5fb0263079422141158a461ffa044c6fd0dfe1bec1fe869b0dfe187c04486ce81e3001c0788115087a046c31281270aee076c0a9811f11a2072c065809b014a005c0968217077a0f2c13d82bf126e0622093c8d1015a027c085411b86fa137c1728560822b03c400ac00703b6047c21e88d109be072c04d80a5025a10a44a78015042e287c2d940f18396029c078800703b6056c00c8171046a189405288d10136005c08980d500220bbc2da84bd0afd044e156858f0462062a06ac6fd01aa1bfc1fe86fa821b139410281110c6503c60e580a7000e076c0a480f10212047c0d5810d01962352021c6630fe2204440a876d00861c92086c00711a2072c04d80a5078e0a0405381db029203c4084817103ce182411a811f035603f40708011085e2b1c0ed8149021a08741d0401190de0044422410d8a2a298429140fd814a026c468815f01fa005a084c1e70c1208d434d86e90c3e1bcc36e8adb085e11342e440f183b6047c052809b014e06ac468801902be005c07880fd91a2026c05280fb019623541e383c904620e82078c8d10032057c00b843301e208f40848507035628d423b848d044a03f44ee410980320f1c1e48231135d041e45e894881c3006440880e1102903f60d188be81e31b1c18d86c481c3204c3b681b50fe2204c1438806800f2b3c00340df8236117c14840118f1221f443b801110f5034e27184b3085e105443d83eb07a5007655d8893109a007443740d18b162b9c43e40b790de21f443b8845066621ea014c6bb0d721ac435a837b0051023e30486dd0dd22b6c06f404795122172022c3270d6500de37483290b6d00d624e84da80530ff414382c907a1007621782c915cd004614381b4800f004400380291262007406880190baa0fa4570868b008a205200ec0291262004400e879f0fb61a2c01a8814803b0044003801d0c420a7c0148354803b00a40038011006e205400c801d01a100de0148931000e004401b80d1003217541f48ae10d16011646f889c806f00a449880070022007400c879f0fb61a2c01ac499019a034c4cf8892803b0df421f8401016e262c00e83c08053001c00880290b9a011406885d507d200d43d6876d0cc61b3c409880d036610b4554828f08b2142c2898725094613040a784df0ffe00dc4b88806806f034c0e883cf067100d6047829d00520114008800701a20fa42ea85cd0212137c067891704a612cc22c84a909d612142518047034a18f431a855d0f2e1e24088828f040e2a042c08995081e07b40f7822b0442049c16282cf006a00dc3a540478d560d3c023856e811f0044003804501a200a42e680e10cc6204c40687f106ba2a0411382230ffe023c3f240e1808a00a41ca8011000e03442ea85cd154e042407080cf0a22094c26580f1034a18f431a877b0f2e2a343c440f1954e173422c84a312e20d3a070c011000e00a402280d112e21734070842d07da168a070c5cd0baa0e5408480e1034a2a9c25984eb08260c74047c0a7011d03861ca86ab0c3e1bdc0f588de81a30e1420080b7048901160148045000e0044068853d070d03460038621002102e60d08724808b00a402285d5000e0df42e68011087e02e40d280d1053e188448b83a10396087403e842905ba09dc1f3863d0b1a156c1e68499085e034c43740d18172069401480450baa001c1be85cd002217d455380d10a7a0c745698413132a13ac279842f093612c42eb40d18c420be205cc029000e0df4008853d0daa2b4c19286e8808b001c1be8029002210fc20080b70a0223e44c583c10292007405c8195040201840d780e1008a16b41748397079a16340d284ee8053001c008843f00320e1420080b70782091422388f91316052400e88ff005202e40f48195040201840d780d101c216b4174839681c30e84150818881a303444fc83cc81a3069421a89e109de141455684b10406114c22a8647059a162205cc38506b20c1c53d4029803202dc2238029065a1b0205bc401023e29c2014c4010a0223e40a48029065a1a7a014c435089213f424d892b065a1aba00ec25b070a236c53d4007803a1734078801d0b9a00a400880070172038405b880d0f5a20443b686cf085a0fbc2278377087206cc23d82b111fe137c40382e10ffd02de008801d0052001c07080b90b9a02dc2ea83e9021203440de842d04a6144c0a783fd06321e6a070c9711569034637d861f0dfa1bdc1ab83fd085a053c28940b9860a072a05bc011000e00742e688ff0c8a2ad42a085bf085a0fbc22c810909460d3c0d284df01a1001e00e8029016e1db436780b9000e030c1a240b9803a02dc3f8866306ba1db440884390d9e04c43d6844f0b9a004421f880d06ee038c54382e909b20ea4053809f04a2041a05bc01d0b9a00a400880b7034a02e400385d50bea2a9c06183450f121dec06fc42f09c1030e21183c9046d02e60d285cd072a02e43b286430ef61e5c227835d018502e60d28971154e0e542e685410b7e02e4061c2c9137502de00e85cd0052004437d86ab0d7e187c36e81eb03660d741f880b7000e1bf41bd83fd039a04440a48187030a02040ce8425035e131c0c888ae816f187c1ae86bf089e173437b842d15a213d44b881f2803b) (ReplayFast.packedGroup 6 0x1c02380ad013e00344f1812905d604b420b8133131a010449d8149014e07a40528945031102262e68aa7011217da058c11908562a842d3833c814f11040e3802b00c2015c0c440a5822e106c4288015027e16542d7842d012e026c2e68aa70c1617da04dc119063e07840888aa1067a161c19140998586176c1fd814e812f0ffc48a4047801a010404f80070882025c0238429060208e41f18123088206140c381c5010206bc03981fd13ed025e0038441001a01040238093815a01542b5405b91aa005202ac03d1382159a021c945010a060a020c0ad013e001c22080c30b1e108c15688fb049100360038441001a003c02d85c30082026c04b82ff084e02b404f893b00a90106049800d00b6025c17f8427000e003c2e181170356103404f8441080228fc1dc8147029225041e5825d04e60abc02081c101760054021813f0b2a10b41fb812b02fa231c247854308b20d2c06e40978602296411c83e280b7001c006800f0126110404b842705d60bfc04c809b127610341ef857300b5026e0b2832b00e60ae204cc427080229544a0862714d6057418a8938812f00340498007081a02b404f844108520d7c1c289d90a1a016e29d805b06b60052006c093000e06ac1e38047001a08e404b400d888224740068043066e05aa023c3c7015a001c22082ed05fe006401880268033006428b400d923a00340234093800e090c0498aeb05fe0df41cf83c3012d024e056809f000e1104049841f03e9024e0038441012610a410783a08127001c056809f08820dfc1c18381050216f4038805d0a76259c16b8521047e09ea044c541096e10b4341888909061f4a03ec0f10a7d01d60b588d50a7d019614f800a80b705b419885810bf9011e0b5804382022b5a01fc0611599008e24589368033259c032808704c209e2008c3850a960d62006c941088216b421489c1038e18641ee8965068d001e567800d000e01f40e54007800e076c008800d087e001c46881570396029402d82bb042e0c34081847508c6075a008c00d039601f400381db001a10fc003802303a600441788365069210a41ee89be8023001c01181f903d2072c0d5800d023e00fc23380430032058c55a81e7158e216c26f81230612022406480cb14f204fc0788915028602e407089a70021010e0e5800d000e23440af80d700b5009e1e48026807f008c0f481cb0356003408f8149007e006455a81e7158e216c26f808901920414065813f061e245405c804304b208241cb8949017a22c40a088a48087001c0d588d5001a03c41e4814304aa09c448e808d042500fe003800d01ae057c0e5843f11a2010c213803e804f00040138262808700340e5843f018e0c42013c2b504d1008e006843f000e008c1788365111e11a2011c00703ae008c08184748047001c0eb81cb0356003421f811f029211a40cb84b5111e029c49a806100ea010c00c81b902c6102c05880cb00462bb40138108808700340038afd087e23440af803f814a097a013c3bf11a900560798472801b2b3c006803f0032010c00a800711a2137c0e580cb014a026c28d809303f2011c22e8461013204b40138157030a061c02681ae813304f41e388e3130e16d41fe8294808f001c04981f903d2010c01f801909be00540e5851b122e026c05280cb001a02642f5813b008d0266468843d025a009c0ab856a808f006402380cf027a0f1c2da85eb11aa112c54a40938086001c26f80150396026c05280cb001a07ec46881d503b2054c0ab82f706be024c1458341078e116c40d85bd09cd024e00388d10396029404d8015001a076417b835f03aa010c01f84df0292006428d8917019e04542f58131029216d4177844b0132261a006c04309be033c01f8019001a245c28d80f503d203bc07e812b012503f63ad86330e4a1d7422588f281eb001c02184df039600fc00c81e7122e146c04d80a5019623440eb81d50292047c078843d025a16d42cc8429058e254c0db40f183561d02077c00d03ce1a0c406838b1135024e0f38581083a204c254810c807f0054003803f02b607540498604807f001c46881cb014a026c07d84df002a00fc0d580ee807f07541f2803f08ca26da077c007014a026c08f815f0bda03f2044c6fd0dd2187c367844b0a65010e00388d109be072c04d80a500860494156856b02ae08a440d4043800e137c0218351028501662f880b91029010e00388d10396026c052828101de00640f381ab0196137c02c86690e6a146c021811f03aa07a40fc813d10360f0c04440b98be202e2044c16b0eb61c9422585f1020d010e0d588d510360f0c00c81e70356022402186410ae103be51a89af0336121c07785ce802b2b3c00a40ef86fe10f420080f502ed02f60f18179017a1392066c42f0b1622ea02dc09b014a005a00ac11b000e051400a8625024e033c078805b00320fa456381db02a610f408f814911a2072c06480cb0136029409680170852157c10b81cf07820f2c1fd840704f60b0c16989370426075c066851b01de04fc1f68915029f29744304015802a051608d800701e205140ed81530c4a0f1c08f88d109be072c065809b014a005c28d88d5103624dc1178282828b046c1e3800703b6047c07881ab028a0064563874f0b66137c00280cb069a033c46a86fd0df61a6c37f832f0d9d05160d5811f000e))) (q (q (ReplayFast.packedGroup 6 0x28d41ce824904ea20fc00a81df0a8218242dc84db1172023c0d0801d019a047406884bb14c50056000837f073a02ac41f80a10b720b4404b83310a85004600080070152027405580a1088200441e3801301f60036033800c8027001c00080ab013a1104214855f05f6206c10b827f04f2021c28c401186fe1582006c03d00ba01a403589f512ce00c2000c00703920002002c5ef093d000e2178992800300040038ac111a22b0c0fb800d08820244001801105ea02bc01080050326070c16d801301ca15941b28316802701840d78188800b00040038ac301220034468800305ea02bc0128021003e11040fb81c714ce03fc2b282f106ca29b4005888f07660eac13e808b0311000e5608ac303ee11044e281c714ce15941b28a6d032e0f645198363081500060018007001a0004002801313c6070c015804d026604d42788015068500ae00381bf13c604cc09a844102d21c1c20082f306b2016c4f783b7068601241e54003800a00040068007000615941da8a308007001c0068001000a004c01580cf035625042068135088229543a7841b038619c400585b9094a0964213830f099e10841b48003003e008413d80c10586091c020814c8057001c0d5800512820004099800d003627c41ef83ad022e00ec01c816b0a7e154429a8553034a03b2002c007006a00bc002802b00020034019800b008e010c0c28051001a09640038441048a1084204893704f5014612c85df015e01360108186808f11042aa8169038e018c0398077016a14a414d4035801a001c01a856506ca25344b2899a806b00d41ba8427001a00040158033083603a4017800502ce1d3c003840d019e19c400582590b7212942ef80c5015e009413d82c30082143c13382408083127452180a2806b001c220802f099e008400f8003000200340158245080e10241fd8033083603a43a781ab081a033c08b867100f2023416189d7006900ce1c28401048900be0038001001a27c41c4802f015a027c4f1810a805f001c006800113e20e241ba82e904d600ac00d8441066e027c05683df00e201744e381a912ce00c41e58929005d00c601c8074805f0174206853b05ae0e4c290821d12a900ae00680070002004e310837d088210841d04001805e00040098005031d004e009802f000227140d583c7000a04e40318abd0111004e003802f000200342208013000a00ac09c819908de018c4b68abd06ca254404a82ab14ee08ec4a5402f8002001c220800d13e2048409c80690acd0006017800d000e11040198001002600140188479071e159415e800708820004019803108f2007c0028013005e009c245802302d20612018c001000a00cc017800713c60034220897101d200c41ce80550082061c028804d050202d40234055800a06240c280510aaa12041404031800a00c420180418aaa06344ff4031800a06240c280570aaa18da000c007005e003422089f105d201041e3805500f624a40368301030a00c40008187066a01341518105054e0994160896c80f7001c220800d05d2024c0174033800e00bc4f1800d0a8e00cc2b284af00f500ce003802f13c61104006854700560f1c08b800501d2002c03e8033010a026410e827f050624dc0fe8405038e0c2c4b640998ce20b642e6850f09b6150412784f68067035c0c4818502aa00ca03ec57700fa06240428023050501f64a2864880670144026801700f20d0c12a8990805f001c0d5800d088200bc4b88033078e01f4002847902ce0084044c16b0b7101f60068971006601f44948031000203c4228407d800e00bc0068971006611041748055078e18b43a7841b0356103448e816b062612cc275807d0eba1d6c3ab83fd0aad01f64ee843109a900ce017807d0066002c1d18094806700bc20d800d000e01f433880e9000a059c00981170356103422083c9012a0e7411d8427094200cc2dc809710b6090426d84f7017204fc0a585af026e022405f4097893a0fcc0404033928a00cc1544095883619c4074800502ce004c08b81ab081a247414c87350b720204120814d021e22e400e85f11616130c143890e810308640b7407d805e001c006844113e225c4174809f015a090c1c183810436015408b8017035a15f4290402f800e06ac00680d7010201f40028095095e00bc2dc4095800e003406b808100fa00141e381ab088203a42dc809501e22514062816b08d6071a04ac5b908fa045c0d585a50b96193448884c503461272017c3c7088224740b5846b02c2071c031848b005e009a03ec3c70356027c05682cb007a00e402e816b12ce01f2044c0d309d502060068007088205fc015400f8856127424b80a2801b001c220800d11a20eec00781f7158602540e3813307be0a5a02dc3850e7a0cec1ac4047838e07f40d74027849a0f1c141802680570dfc21089ae802b06140408186801b0a5c0068089000e02b404f804713c604a417f800f0b8604b420b8133131a29dc026893b030225140a481170082110402d802b14e60a9400a88d5027e16542cd85af0132025a02dc441038e016c0ff84610796087c12b83c08113001c023800d008202b404f844113c604a4096841705d604cc49d898d0292054442880a5033a06bc03080bb038e07a404485950b5e10b404d8321154e276c2fb4089883602242158119063e078452380b0814b) (ReplayFast.packedGroup 5 0x3e04e8000801b001c001800500360004055883f01420acc02f813300221374067800d0066091420d83fb096613ac2dc800f003e103c26d40118266110422382e70741003616881de800b000405580a1052d000e00384410002000c56188d101ee2b0405083bb000a00240ab805f0422085c054809d0312044c04283c707490016468815f01ae017a001c00d000a001c00084410026000c0168a09025e069c029818d01f224dc19f83d4800700040098003078e00340028007015611042bb8011131e03dc0c4808500460e9410b80268023001c22084290aca0bdc00840138006003400280010156028420d801510a220fc00984db0a1e035445c84f70032033c31480e30b162932009c83f10a2106c0408445093a028c0b782d903ba011450181a5044e004a00aca09034e06340d7893714d20f52009c5370f81003600080050006001c054809d015611044f183c701f610a400680df0aca0bdc0ac88e70aee0042006c001000e0274054800513c603ec00183c70026035c16a8159034e0a4a001c0050002001c054809d015602842c7800d000e000400280a9013a163c4f18441055a084400b801d002a1754055839d08520b7410e80a109b6000c00cc59712f207740d840038b0a17d400185f50ffe1ba40d28018802b001c0008005015202742c789e308820ab41088017015610a416e80a1001a005200ec38d02b2061c4e78184802b005420d821d073a20fc24e80a302de10c422484fd0a0612e423882fd099a277400e81dd034a17fc209401d80520774362401582b20832002c0050002001c05580a1088206ac00e83c7002a00842138337052e16e41b285e11335008600a8007000202ac050800c803f016456d4015800a007400080ab0142106c3a780cf0b7200540ef84890a1e171c26d84f702e6013c1cd40158836005424e80a302de1d640d18536803b001c00080ab0142110400e856908ae0bc414b401d800202a404e80a1003a15a4140401d800a106c0038001015602842208429073a0b7439a883f002a077c27b84db0b7220fc39a808f0342006421784b3132a13ac4b5840f07fa2c2a00cc0b70b161ffc1b7846c802b0b440404011800e000405080ab0152110400c881a800b000400380ab0142001404e80a90ad203ec006c565052d00160d580010152028400a83c7001a00040558015019e028400281df093e12242a0850f0a22132c2dc84f7147600da002c0070882000404e80a901f610a400a83c70356004405580a1001616e400282d1014605bc24e82d90862068c10e80b30dc624240f482c307f625b41838278802b001c0d5800101560284220837f135e)) (q (ReplayFast.packedGroup 3 0x3c05482b300be0d7c00380030266000400580ab0142280418180650489002e00580130001003643c862a801700040508569000e0004001800d002a004400d80a101560934159805f026624ec1228151080e002c12c801704f6251400cc0850311005e49b82d700960622008c0a90021005600080150156147a00ac007001a000c00080a1088202ac04e80a905660d7c2af81f105f60ab44d18217002a01fc5358135037e1cf44ff8469007e06bc0c24015880e1024200896100860e941e5827b126e0b5c0418182801b00040068013813a00140008003015215d2006c001014215a4006401195d60df41d089bd142d) (q (ReplayFast.packedGroup 2 0x9b4037821704220f14006800b158603dc00c400b874a0f2c1d8827b14da0adc1b5400983ee234400480e70e7a268c02f4005800202842b480010016000c0028053013a02a41af802d1412069c00780f9031a06bc2ba80ea801f014c0168a09034e03e40c68937141e0f5419f820e800b000400180050036) (ReplayFast.packedGroup 1 0x1c22080010142000c00288d103ee2b0c06c83911582036c00480a902ae092c096835f0216))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17163 : (runProg 6 (evenMask 217) (s17163,get4 s17163 0) p17163).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4481 := (m.poolC true [35, 44] [2] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5985 := (m.poolC false [3, 23] [57] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [57] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 54] [57] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 23] [57] 0 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6503 := (m.poolC false [23, 33] [60] 0 0 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  intro h28 h44 h48 h52 h64 h82 h84 h89 h90 h94 h108 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u112 := (R u48 Z2454 48)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u63 := (R u127 Z3211 127)
  have u124 := (R u128 (R u127 (R u126 Z3291 126) 127) 128)
  have u120 := (R u128 (R u127 (R u126 Z3292 126) 127) 128)
  have u96 := (R u128 (R u127 (R u126 Z3294 126) 127) 128)
  have u92 := (R (R (R u90 (R (R Z1336 u82 82) u89 89) 90) u94 94) u122 122)
  have u74 := (R (R (R u90 (R (R Z1339 u82 82) u89 89) 90) u94 94) u122 122)
  have u10 := (R u74 Z440 74)
  have good : Claims4 f s17163 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z5617 u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,(R Z1600 u96 96),(R u127 Z2862 127),(R Z4874 u124 124)⟩,⟨⟨(R u71 Z363 71),(R Z5805 u124 124),(R u71 Z363 71),(R u71 Z363 71)⟩,(R Z1869 u108 108),Z3451,(R Z5034 u124 124)⟩,⟨⟨(R u71 Z745 71),(R Z7305 u52 52),(R u71 Z745 71),(R u71 Z745 71)⟩,(R (R (R Z2183 u108 108) u110 110) u122 122),Z3861,Z5208⟩,⟨Z1105,(R u121 Z2541 121),Z4554,Z5467⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z5667,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,Z1720,(R u57 Z2948 57),Z4922⟩,⟨⟨(R u90 (R u74 Z478 74) 90),(R (R Z5866 u120 120) u124 124),(R u90 (R u74 Z478 74) 90),(R u90 (R u74 Z478 74) 90)⟩,Z1957,Z3595,(R Z5091 u84 84)⟩,⟨⟨(R u65 Z853 65),(R Z7641 u52 52),(R u65 Z853 65),(R u65 Z853 65)⟩,(R u48 (R u44 Z2249 44) 48),Z4004,(R Z5242 u96 96)⟩,⟨Z1195,(R (R (R Z2611 u82 82) u118 118) u122 122),(R Z4716 u124 124),(R Z5510 u96 96)⟩⟩,⟨⟨⟨Z247,Z5713,Z247,Z247⟩,Z1754,(R u127 (R u121 Z3057 121) 127),(R Z4963 u120 120)⟩,⟨⟨(R u44 Z555 44),(R Z6717 u82 82),(R u44 Z555 44),(R u44 Z555 44)⟩,(R u71 Z2021 71),Z3733,(R (R Z5115 u84 84) u96 96)⟩,⟨Z973,(R (R Z2342 u110 110) u125 125),(R Z4142 u84 84),Z5273⟩,⟨(R u92 Z1373 92),Z2665,(R Z4781 u120 120),Z5547⟩⟩,⟨⟨⟨(R u71 Z320 71),Z5755,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1817,(R u128 (R u127 Z3246 127) 128),(R (R Z4988 u96 96) u120 120)⟩,⟨⟨Z644,(R Z6876 u52 52),Z644,Z644⟩,(R u57 Z2089 57),Z3801,(R Z5149 u84 84)⟩,⟨Z1070,(R u48 Z2402 48),Z4408,Z5423⟩,⟨(R u62 Z1510 62),(R (R Z2767 u118 118) u125 125),Z4840,(R Z5592 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5638 u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R Z1631 u28 28) u64 64),(R u127 Z2869 127),(R Z4896 u124 124)⟩,⟨⟨(R u71 Z368 71),(R Z5826 u124 124),(R u71 Z368 71),(R u71 Z368 71)⟩,Z1885,Z3527,(R Z5052 u124 124)⟩,⟨⟨(R u71 Z751 71),(R Z7400 u82 82),(R u71 Z751 71),(R u71 Z751 71)⟩,Z2232,Z3868,Z5217⟩,⟨(R (R (R Z1128 u82 82) u94 94) u118 118),(R u121 Z2548 121),(R Z4583 u124 124),(R Z5471 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5678 u124 124),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1731,(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),Z4927⟩,⟨⟨(R u90 (R u74 Z483 74) 90),Z6043,(R u90 (R u74 Z483 74) 90),(R u90 (R u74 Z483 74) 90)⟩,(R Z1973 u118 118),Z3615,(R (R Z5099 u84 84) u120 120)⟩,⟨Z871,(R u48 (R u44 Z2255 44) 48),Z4028,Z5250⟩,⟨(R (R Z1229 u84 84) u96 96),(R Z2637 u52 52),Z4742,(R Z5516 u96 96)⟩⟩,⟨⟨⟨Z286,(R Z5723 u124 124),Z286,Z286⟩,Z1760,(R (R (R Z3093 u28 28) u52 52) u64 64),Z4968⟩,⟨⟨(R u92 (R u74 Z584 74) 92),Z6753,(R u92 (R u74 Z584 74) 92),(R u92 (R u74 Z584 74) 92)⟩,(R u48 Z2044 48),Z3739,(R (R Z5119 u84 84) u96 96)⟩,⟨Z1023,(R Z2347 u125 125),(R Z4170 u84 84),Z5288⟩,⟨(R u92 (R u90 Z1423 90) 92),(R (R (R Z2717 u84 84) u120 120) u124 124),Z4814,Z5561⟩⟩,⟨⟨⟨(R u71 Z325 71),Z5762,(R u71 Z325 71),(R u71 Z325 71)⟩,(R u44 Z1829 44),(R u127 (R Z3263 u125 125) 127),Z5002⟩,⟨⟨Z650,Z6905,Z650,Z650⟩,(R u121 Z2112 121),Z3823,(R (R Z5155 u84 84) u124 124)⟩,⟨Z1075,(R u127 Z2446 127),(R Z4431 u96 96),(R Z5438 u96 96)⟩,⟨Z1553,(R u62 Z2777 62),(R Z4857 u124 124),(R Z5599 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5645 u96 96) u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u65 Z1695 65),(R Z2902 u64 64),(R Z4907 u84 84)⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R Z5833 u124 124),(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,Z1914,Z3572,(R (R Z5060 u84 84) u96 96)⟩,⟨⟨(R u48 Z774 48),(R Z7442 u52 52),(R u48 Z774 48),(R u48 Z774 48)⟩,(R Z2238 u108 108),Z3876,Z5224⟩,⟨(R u71 Z1165 71),Z2560,Z4606,(R Z5486 u124 124)⟩⟩,⟨⟨⟨(R Z191 u84 84),(R Z5685 u124 124),(R Z191 u84 84),(R Z191 u84 84)⟩,Z1741,(R u57 Z3020 57),(R Z4934 u120 120)⟩,⟨⟨Z526,Z6405,Z526,Z526⟩,(R u7 Z1987 7),Z3619,(R Z5104 u84 84)⟩,⟨Z926,(R u48 (R u44 Z2261 44) 48),(R Z4042 u124 124),Z5262⟩,⟨(R (R (R Z1234 u84 84) u96 96) u120 120),Z2646,(R Z4749 u124 124),(R Z5530 u124 124)⟩⟩,⟨⟨⟨Z292,Z5739,Z292,Z292⟩,Z1765,(R u62 Z3181 62),(R Z4976 u120 120)⟩,⟨⟨Z605,(R Z6794 u82 82),Z605,Z605⟩,Z2057,Z3778,(R Z5128 u84 84)⟩,⟨Z1050,(R u62 Z2358 62),(R Z4204 u96 96),(R Z5300 u120 120)⟩,⟨Z1472,Z2740,(R Z4826 u96 96),(R Z5574 u120 120)⟩⟩,⟨⟨⟨(R u71 Z329 71),Z5775,(R u71 Z329 71),(R u71 Z329 71)⟩,Z1850,Z3335,Z5013⟩,⟨⟨Z676,Z6960,Z676,Z676⟩,(R u121 Z2121 121),Z3830,(R (R Z5169 u84 84) u120 120)⟩,⟨Z1081,(R u48 Z2463 48),(R (R Z4464 u96 96) u124 124),(R Z5452 u124 124)⟩,⟨Z1558,(R u62 Z2786 62),Z4863,(R (R Z5606 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z5661 u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,(R u65 Z1703 65),(R u57 Z2939 57),(R Z4913 u84 84)⟩,⟨⟨(R u65 Z431 65),(R Z5857 u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,Z1922,Z3589,(R (R Z5070 u84 84) u120 120)⟩,⟨⟨(R (R Z808 u96 96) u112 112),(R (R Z7520 u52 52) u82 82),(R (R Z808 u96 96) u112 112),(R (R Z808 u96 96) u112 112)⟩,(R u48 (R u44 Z2243 44) 48),Z3881,(R Z5233 u124 124)⟩,⟨(R u71 Z1172 71),(R Z2586 u52 52),(R Z4644 u124 124),(R Z5500 u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5700 u124 124),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,Z1749,(R u57 Z3033 57),Z4955⟩,⟨⟨Z540,Z6509,Z540,Z540⟩,(R u71 Z2013 71),Z3708,(R Z5110 u84 84)⟩,⟨(R Z966 u84 84),Z2320,(R Z4114 u124 124),(R Z5266 u124 124)⟩,⟨Z1360,Z2661,Z4774,(R Z5540 u124 124)⟩⟩,⟨⟨⟨Z298,(R Z5745 u124 124),Z298,Z298⟩,Z1799,(R (R u62 Z3194 62) u64 64),(R Z4983 u96 96)⟩,⟨⟨Z628,Z6818,Z628,Z628⟩,(R (R Z2081 u112 112) u120 120),Z3786,(R Z5142 u84 84)⟩,⟨Z1056,(R u62 Z2365 62),Z4329,(R Z5307 u120 120)⟩,⟨(R (R Z1497 u94 94) u125 125),Z2758,(R Z4832 u96 96),(R Z5582 u124 124)⟩⟩,⟨⟨⟨(R u71 Z333 71),(R Z5783 u120 120),(R u71 Z333 71),(R u71 Z333 71)⟩,(R Z1865 u108 108),Z3373,(R Z5018 u120 120)⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z7188 u82 82),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,(R u121 Z2128 121),Z3837,(R (R Z5184 u84 84) u120 120)⟩,⟨Z1098,(R u57 Z2512 57),Z4481,(R Z5461 u120 120)⟩,⟨(R u127 Z1594 127),(R u62 Z2792 62),Z4868,(R Z5612 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5623 u96 96) u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,(R (R Z1628 u28 28) u64 64),(R u127 Z2865 127),(R Z4881 u124 124)⟩,⟨⟨(R u71 Z364 71),(R Z5809 u124 124),(R u71 Z364 71),(R u71 Z364 71)⟩,(R Z1870 u108 108),Z3456,(R Z5045 u124 124)⟩,⟨⟨(R u71 Z746 71),Z7332,(R u71 Z746 71),(R u71 Z746 71)⟩,Z2189,Z3862,(R Z5209 u96 96)⟩,⟨(R (R Z1123 u82 82) u94 94),(R u121 Z2542 121),Z4556,Z5468⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5668,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1724,(R u121 Z2955 121),Z4923⟩,⟨⟨(R u74 Z479 74),(R (R Z5869 u120 120) u124 124),(R u74 Z479 74),(R u74 Z479 74)⟩,Z1963,Z3596,(R Z5092 u84 84)⟩,⟨⟨(R u65 Z856 65),(R Z7801 u52 52),(R u65 Z856 65),(R u65 Z856 65)⟩,(R u44 Z2252 44),Z4010,(R (R Z5244 u96 96) u120 120)⟩,⟨Z1197,(R (R (R Z2612 u82 82) u118 118) u122 122),(R (R Z4724 u120 120) u124 124),(R Z5511 u96 96)⟩⟩,⟨⟨⟨Z267,(R Z5714 u120 120),Z267,Z267⟩,Z1755,(R u121 Z3058 121),(R Z4964 u124 124)⟩,⟨⟨(R u44 Z564 44),Z6719,(R u44 Z564 44),(R u44 Z564 44)⟩,Z2030,Z3735,(R (R Z5116 u84 84) u96 96)⟩,⟨Z976,(R (R Z2344 u110 110) u125 125),(R Z4150 u84 84),(R Z5274 u120 120)⟩,⟨(R u92 Z1375 92),Z2695,(R Z4782 u124 124),(R Z5548 u120 120)⟩⟩,⟨⟨⟨(R u71 Z321 71),Z5756,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u44 Z1820 44),(R u128 (R u127 Z3247 127) 128),(R (R Z4989 u96 96) u124 124)⟩,⟨⟨Z646,(R Z6883 u52 52),Z646,Z646⟩,(R u57 Z2095 57),Z3803,(R Z5151 u84 84)⟩,⟨Z1072,Z2438,(R Z4416 u124 124),Z5426⟩,⟨(R u62 Z1515 62),(R (R Z2769 u118 118) u125 125),Z4843,(R Z5593 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5640 u96 96) u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,(R (R Z1632 u28 28) u64 64),(R Z2874 u120 120),(R Z4899 u124 124)⟩,⟨⟨(R u71 Z370 71),(R Z5829 u120 120),(R u71 Z370 71),(R u71 Z370 71)⟩,Z1902,Z3528,(R (R Z5054 u120 120) u124 124)⟩,⟨⟨Z754,Z7412,Z754,Z754⟩,Z2233,Z3873,(R Z5219 u120 120)⟩,⟨(R u7 Z1149 7),(R u121 Z2550 121),(R Z4584 u124 124),Z5476⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5682,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1732,(R u62 (R u57 Z2966 57) 62),Z4929⟩,⟨⟨(R u90 (R u74 Z485 74) 90),Z6305,(R u90 (R u74 Z485 74) 90),(R u90 (R u74 Z485 74) 90)⟩,(R (R Z1974 u110 110) u118 118),Z3616,(R (R Z5100 u84 84) u124 124)⟩,⟨Z877,(R u44 Z2258 44),Z4030,(R Z5256 u124 124)⟩,⟨(R (R (R Z1230 u84 84) u96 96) u120 120),Z2640,Z4745,(R (R Z5518 u96 96) u120 120)⟩⟩,⟨⟨⟨Z287,Z5727,Z287,Z287⟩,Z1762,(R u62 (R u57 Z3129 57) 62),Z4969⟩,⟨⟨(R u92 (R u74 Z586 74) 92),(R Z6779 u82 82),(R u92 (R u74 Z586 74) 92),(R u92 (R u74 Z586 74) 92)⟩,Z2046,Z3763,(R (R Z5121 u84 84) u96 96)⟩,⟨Z1032,(R u62 (R u48 Z2351 48) 62),(R Z4174 u84 84),(R Z5289 u120 120)⟩,⟨(R (R (R u92 (R Z1445 u84 84) 92) u96 96) u124 124),(R (R (R Z2718 u84 84) u120 120) u124 124),Z4817,Z5562⟩⟩,⟨⟨⟨(R u71 Z326 71),Z5764,(R u71 Z326 71),(R u71 Z326 71)⟩,(R u44 Z1833 44),Z3317,(R Z5009 u120 120)⟩,⟨⟨Z651,Z6906,Z651,Z651⟩,(R u121 Z2115 121),Z3827,(R (R Z5162 u84 84) u120 120)⟩,⟨Z1077,(R Z2449 u112 112),(R Z4432 u96 96),(R (R Z5440 u96 96) u120 120)⟩,⟨Z1554,(R u62 Z2780 62),Z4859,(R Z5600 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5648 u96 96) u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u65 Z1698 65),(R (R Z2904 u52 52) u64 64),(R (R Z4908 u84 84) u96 96)⟩,⟨⟨(R u74 (R u65 Z422 65) 74),(R (R Z5835 u120 120) u124 124),(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,Z1919,Z3574,(R Z5062 u84 84)⟩,⟨⟨(R u48 Z777 48),Z7443,(R u48 Z777 48),(R u48 Z777 48)⟩,(R Z2239 u108 108),Z3877,Z5225⟩,⟨(R u71 Z1167 71),(R Z2581 u52 52),(R Z4610 u120 120),Z5494⟩⟩,⟨⟨⟨(R Z192 u84 84),(R Z5695 u120 120),(R Z192 u84 84),(R Z192 u84 84)⟩,Z1743,(R u57 Z3021 57),(R Z4935 u124 124)⟩,⟨⟨Z529,(R Z6443 u52 52),Z529,Z529⟩,(R u71 Z2007 71),Z3620,(R Z5105 u84 84)⟩,⟨Z958,Z2316,(R Z4044 u124 124),Z5263⟩,⟨(R u57 Z1248 57),Z2651,(R (R Z4755 u84 84) u96 96),Z5532⟩⟩,⟨⟨⟨Z293,(R Z5740 u120 120),Z293,Z293⟩,Z1794,(R u62 Z3183 62),(R Z4977 u124 124)⟩,⟨⟨Z609,(R Z6795 u82 82),Z609,Z609⟩,Z2069,Z3780,(R Z5130 u84 84)⟩,⟨Z1051,(R u62 (R u48 Z2360 48) 62),(R Z4244 u120 120),(R Z5301 u124 124)⟩,⟨Z1487,Z2741,(R Z4827 u96 96),(R Z5575 u124 124)⟩⟩,⟨⟨⟨(R u71 Z330 71),(R Z5776 u120 120),(R u71 Z330 71),(R u71 Z330 71)⟩,Z1854,Z3339,Z5015⟩,⟨⟨(R Z678 u10 10),Z6976,(R Z678 u10 10),(R Z678 u10 10)⟩,(R u121 Z2123 121),Z3832,(R (R Z5170 u84 84) u124 124)⟩,⟨Z1082,(R u48 (R u44 Z2472 44) 48),Z4473,Z5454⟩,⟨Z1559,(R u62 Z2787 62),Z4864,(R Z5608 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z5663,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u65 Z1704 65),(R u57 Z2940 57),(R Z4915 u84 84)⟩,⟨⟨(R u90 (R u74 Z469 74) 90),(R Z5858 u124 124),(R u90 (R u74 Z469 74) 90),(R u90 (R u74 Z469 74) 90)⟩,Z1923,Z3591,(R (R Z5071 u84 84) u124 124)⟩,⟨⟨(R (R Z809 u96 96) u112 112),(R (R Z7566 u52 52) u82 82),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,(R u44 Z2245 44),(R Z3978 u84 84),(R Z5236 u96 96)⟩,⟨(R u71 Z1174 71),(R (R Z2607 u118 118) u122 122),Z4678,(R Z5501 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5703 u124 124),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,Z1750,(R u57 Z3034 57),Z4956⟩,⟨⟨Z541,Z6513,Z541,Z541⟩,(R u71 Z2016 71),Z3710,(R Z5111 u84 84)⟩,⟨(R Z967 u84 84),Z2332,(R Z4116 u124 124),Z5268⟩,⟨(R Z1363 u28 28),Z2662,Z4775,Z5542⟩⟩,⟨⟨⟨(R u7 Z317 7),(R Z5747 u120 120),(R u7 Z317 7),(R u7 Z317 7)⟩,Z1808,(R u128 (R u127 Z3243 127) 128),(R Z4985 u96 96)⟩,⟨⟨Z631,(R Z6837 u52 52),Z631,Z631⟩,(R (R Z2082 u112 112) u120 120),Z3787,(R (R Z5145 u84 84) u120 120)⟩,⟨Z1058,(R u62 Z2367 62),Z4331,(R Z5308 u124 124)⟩,⟨(R (R (R Z1498 u89 89) u94 94) u125 125),Z2761,(R Z4834 u96 96),(R (R Z5584 u120 120) u124 124)⟩⟩,⟨⟨⟨(R u7 Z338 7),(R Z5784 u124 124),(R u7 Z338 7),(R u7 Z338 7)⟩,(R Z1866 u108 108),Z3382,(R Z5019 u124 124)⟩,⟨⟨(R u7 Z713 7),(R Z7203 u82 82),(R u7 Z713 7),(R u7 Z713 7)⟩,Z2131,Z3858,(R (R Z5185 u84 84) u124 124)⟩,⟨Z1100,(R u57 Z2518 57),Z4483,(R Z5462 u124 124)⟩,⟨(R u127 Z1595 127),Z2825,Z4870,(R Z5613 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5629 u96 96) u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R Z1629 u28 28) u64 64),(R u127 Z2866 127),(R Z4891 u120 120)⟩,⟨⟨(R u71 Z366 71),(R Z5812 u124 124),(R u71 Z366 71),(R u71 Z366 71)⟩,Z1871,Z3458,(R Z5048 u120 120)⟩,⟨⟨(R u71 Z748 71),(R Z7351 u52 52),(R u71 Z748 71),(R u71 Z748 71)⟩,(R u44 Z2193 44),Z3864,Z5211⟩,⟨(R (R (R Z1124 u82 82) u94 94) u118 118),(R u121 Z2544 121),(R Z4581 u124 124),Z5469⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R Z5669 u120 120),(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,Z1726,(R u121 Z2956 121),(R Z4924 u96 96)⟩,⟨⟨(R u90 (R u74 Z480 74) 90),Z5985,(R u90 (R u74 Z480 74) 90),(R u90 (R u74 Z480 74) 90)⟩,(R (R Z1971 u110 110) u118 118),Z3610,(R Z5096 u84 84)⟩,⟨⟨(R (R Z859 u82 82) u89 89),(R Z7810 u52 52),(R (R Z859 u82 82) u89 89),(R (R Z859 u82 82) u89 89)⟩,(R u48 (R u44 Z2253 44) 48),Z4014,(R (R Z5245 u96 96) u124 124)⟩,⟨Z1200,Z2613,(R Z4733 u84 84),(R Z5513 u96 96)⟩⟩,⟨⟨⟨Z269,(R Z5715 u124 124),Z269,Z269⟩,Z1757,(R u121 Z3059 121),(R Z4966 u96 96)⟩,⟨⟨(R u74 Z574 74),Z6720,(R u74 Z574 74),(R u74 Z574 74)⟩,(R u48 Z2038 48),Z3737,(R (R Z5117 u84 84) u96 96)⟩,⟨Z982,(R (R Z2345 u110 110) u125 125),(R Z4154 u84 84),(R Z5275 u124 124)⟩,⟨(R u92 Z1376 92),(R (R Z2713 u120 120) u124 124),Z4808,(R Z5549 u124 124)⟩⟩,⟨⟨⟨(R u71 Z322 71),(R Z5758 u120 120),(R u71 Z322 71),(R u71 Z322 71)⟩,(R u44 Z1823 44),(R u127 Z3255 127),Z4992⟩,⟨⟨Z647,Z6902,Z647,Z647⟩,(R u57 Z2100 57),Z3805,(R Z5153 u84 84)⟩,⟨Z1073,(R u127 Z2439 127),(R Z4429 u96 96),(R Z5429 u124 124)⟩,⟨(R u62 Z1516 62),(R (R Z2770 u118 118) u125 125),(R Z4846 u120 120),(R (R Z5596 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5641 u96 96) u124 124),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u65 Z1692 65),(R (R Z2899 u52 52) u64 64),(R (R Z4901 u120 120) u124 124)⟩,⟨⟨Z386,(R Z5830 u124 124),Z386,Z386⟩,Z1903,Z3531,(R Z5058 u84 84)⟩,⟨⟨Z770,Z7423,Z770,Z770⟩,(R Z2236 u108 108),Z3874,(R Z5220 u124 124)⟩,⟨(R u71 Z1158 71),(R u121 Z2551 121),Z4598,(R Z5479 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5683,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1734,(R u62 (R u57 Z2970 57) 62),Z4931⟩,⟨⟨(R u90 (R u74 Z486 74) 90),(R Z6341 u52 52),(R u90 (R u74 Z486 74) 90),(R u90 (R u74 Z486 74) 90)⟩,(R (R Z1975 u110 110) u118 118),Z3617,(R (R Z5102 u84 84) u96 96)⟩,⟨Z883,(R u48 (R u44 Z2259 44) 48),Z4034,Z5258⟩,⟨(R (R Z1232 u96 96) u120 120),Z2643,Z4746,(R (R Z5519 u96 96) u124 124)⟩⟩,⟨⟨⟨Z289,(R Z5730 u124 124),Z289,Z289⟩,Z1763,(R u62 (R u57 Z3130 57) 62),Z4971⟩,⟨⟨Z599,Z6780,Z599,Z599⟩,(R u48 Z2047 48),Z3775,(R (R (R Z5124 u84 84) u96 96) u120 120)⟩,⟨Z1038,(R u62 Z2354 62),(R (R Z4178 u84 84) u120 120),(R Z5290 u124 124)⟩,⟨Z1469,Z2731,Z4818,(R Z5563 u120 120)⟩⟩,⟨⟨⟨(R u71 Z327 71),(R Z5765 u120 120),(R u71 Z327 71),(R u71 Z327 71)⟩,(R u44 Z1836 44),Z3319,(R Z5010 u124 124)⟩,⟨⟨Z654,Z6920,Z654,Z654⟩,(R u121 Z2117 121),Z3828,(R (R Z5163 u84 84) u124 124)⟩,⟨Z1078,(R u48 (R u44 Z2459 44) 48),(R Z4434 u96 96),(R (R Z5441 u96 96) u124 124)⟩,⟨Z1555,(R u62 Z2781 62),Z4860,(R Z5602 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R (R Z5650 u96 96) u120 120) u124 124),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u65 Z1700 65),(R u57 Z2935 57),(R Z4910 u84 84)⟩,⟨⟨(R u65 Z424 65),(R Z5854 u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1920,Z3575,(R Z5063 u84 84)⟩,⟨⟨(R u48 Z778 48),(R (R Z7499 u52 52) u82 82),(R u48 Z778 48),(R u48 Z778 48)⟩,(R Z2240 u108 108),Z3878,Z5227⟩,⟨(R u71 Z1169 71),(R Z2582 u52 52),(R Z4614 u124 124),(R Z5496 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5696 u124 124),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,Z1744,(R u57 Z3022 57),Z4952⟩,⟨⟨Z535,Z6497,Z535,Z535⟩,(R u71 Z2010 71),Z3632,(R Z5107 u84 84)⟩,⟨Z961,Z2318,Z4056,Z5264⟩,⟨Z1341,Z2655,(R Z4759 u84 84),Z5536⟩⟩,⟨⟨⟨Z294,(R Z5741 u124 124),Z294,Z294⟩,Z1796,(R u62 Z3192 62),(R Z4980 u96 96)⟩,⟨⟨Z615,(R (R Z6804 u52 52) u82 82),Z615,Z615⟩,(R (R Z2077 u112 112) u120 120),Z3783,(R (R Z5136 u84 84) u124 124)⟩,⟨Z1053,(R u62 (R u48 Z2362 48) 62),(R Z4246 u124 124),(R Z5304 u120 120)⟩,⟨(R (R (R Z1495 u89 89) u94 94) u125 125),Z2744,(R Z4828 u96 96),(R Z5578 u120 120)⟩⟩,⟨⟨⟨(R u71 Z331 71),(R Z5777 u124 124),(R u71 Z331 71),(R u71 Z331 71)⟩,Z1856,Z3341,Z5016⟩,⟨⟨(R u74 Z679 74),(R Z6980 u52 52),(R u74 Z679 74),(R u74 Z679 74)⟩,(R u121 Z2125 121),Z3833,(R (R Z5180 u84 84) u120 120)⟩,⟨Z1087,Z2507,Z4475,Z5456⟩,⟨(R Z1579 u63 63),(R u62 Z2789 62),(R Z4865 u120 120),(R Z5609 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z5664,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1712,(R u57 Z2942 57),(R (R Z4918 u84 84) u120 120)⟩,⟨⟨(R u90 (R u74 Z472 74) 90),(R (R Z5860 u120 120) u124 124),(R u90 (R u74 Z472 74) 90),(R u90 (R u74 Z472 74) 90)⟩,Z1924,Z3593,(R (R Z5089 u84 84) u96 96)⟩,⟨⟨(R (R Z810 u96 96) u112 112),(R Z7586 u52 52),(R (R Z810 u96 96) u112 112),(R (R Z810 u96 96) u112 112)⟩,(R u48 (R u44 Z2247 44) 48),Z3994,(R Z5237 u96 96)⟩,⟨Z1182,(R (R (R Z2608 u82 82) u118 118) u122 122),(R Z4682 u120 120),(R Z5504 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5705 u120 120) u124 124),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,Z1751,(R u127 (R u121 Z3055 121) 127),Z4958⟩,⟨⟨Z546,(R Z6525 u52 52),Z546,Z546⟩,(R u71 Z2018 71),Z3712,(R (R Z5112 u84 84) u120 120)⟩,⟨(R Z968 u84 84),Z2334,(R Z4122 u84 84),Z5269⟩,⟨(R Z1365 u28 28),Z2663,Z4778,Z5543⟩⟩,⟨⟨⟨(R u71 Z318 71),(R Z5748 u124 124),(R u71 Z318 71),(R u71 Z318 71)⟩,Z1813,(R u128 (R u127 Z3244 127) 128),(R Z4986 u96 96)⟩,⟨⟨Z635,(R Z6861 u52 52),Z635,Z635⟩,Z2083,Z3789,(R (R Z5146 u84 84) u124 124)⟩,⟨Z1062,(R u62 Z2368 62),(R Z4361 u124 124),(R (R Z5310 u120 120) u124 124)⟩,⟨(R u62 Z1504 62),Z2764,(R (R Z4836 u96 96) u124 124),(R Z5588 u96 96)⟩⟩,⟨⟨⟨(R u7 Z343 7),(R (R Z5786 u120 120) u124 124),(R u7 Z343 7),(R u7 Z343 7)⟩,Z1867,Z3384,Z5023⟩,⟨⟨(R u71 Z739 71),(R Z7204 u82 82),(R u71 Z739 71),(R u71 Z739 71)⟩,(R Z2161 u10 10),Z3859,(R (R Z5188 u84 84) u124 124)⟩,⟨Z1101,(R u121 Z2535 121),Z4524,Z5464⟩,⟨(R u127 Z1597 127),Z2826,Z4872,(R (R Z5614 u96 96) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5630 u96 96) u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1630 u64 64),(R u127 Z2868 127),(R Z4892 u124 124)⟩,⟨⟨(R u71 Z367 71),(R (R Z5814 u120 120) u124 124),(R u71 Z367 71),(R u71 Z367 71)⟩,Z1879,Z3515,(R Z5049 u124 124)⟩,⟨⟨(R u71 Z749 71),(R Z7398 u82 82),(R u71 Z749 71),(R u71 Z749 71)⟩,Z2226,Z3866,Z5212⟩,⟨(R (R (R Z1127 u82 82) u94 94) u118 118),(R u121 Z2547 121),(R Z4582 u124 124),(R Z5470 u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5670 u124 124),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1729,(R u121 Z2961 121),Z4926⟩,⟨⟨(R u90 (R u74 Z482 74) 90),Z6041,(R u90 (R u74 Z482 74) 90),(R u90 (R u74 Z482 74) 90)⟩,(R Z1972 u110 110),Z3614,(R Z5097 u84 84)⟩,⟨⟨Z868,(R Z7825 u52 52),Z868,Z868⟩,(R u48 (R u44 Z2254 44) 48),Z4026,Z5248⟩,⟨Z1202,(R Z2635 u52 52),Z4739,(R Z5515 u96 96)⟩⟩,⟨⟨⟨Z270,Z5719,Z270,Z270⟩,Z1759,(R u121 Z3060 121),Z4967⟩,⟨⟨(R u92 (R u74 Z575 74) 92),(R Z6750 u82 82),(R u92 (R u74 Z575 74) 92),(R u92 (R u74 Z575 74) 92)⟩,(R u48 Z2041 48),Z3738,(R (R Z5118 u84 84) u96 96)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R Z2346 u110 110) u125 125),(R Z4166 u84 84),(R Z5283 u124 124)⟩,⟨(R Z1393 u89 89),(R (R (R Z2714 u84 84) u120 120) u124 124),(R Z4811 u124 124),(R Z5557 u124 124)⟩⟩,⟨⟨⟨(R u71 Z324 71),(R Z5759 u124 124),(R u71 Z324 71),(R u71 Z324 71)⟩,(R u44 Z1827 44),(R u127 Z3257 127),(R Z5000 u124 124)⟩,⟨⟨Z649,(R Z6903 u82 82),Z649,Z649⟩,(R u57 Z2102 57),Z3806,(R (R Z5154 u84 84) u120 120)⟩,⟨Z1074,(R u127 Z2444 127),(R Z4430 u96 96),(R Z5433 u96 96)⟩,⟨(R u62 Z1520 62),(R u62 Z2774 62),(R Z4847 u124 124),(R Z5598 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5644 u96 96) u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,(R u65 Z1694 65),(R (R Z2900 u52 52) u64 64),(R Z4904 u84 84)⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R Z5832 u120 120),(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,Z1905,Z3534,(R Z5059 u84 84)⟩,⟨⟨(R u48 Z771 48),Z7438,(R u48 Z771 48),(R u48 Z771 48)⟩,(R Z2237 u108 108),Z3875,(R Z5222 u96 96)⟩,⟨(R u71 Z1161 71),Z2556,Z4602,(R Z5485 u120 120)⟩⟩,⟨⟨⟨(R Z188 u84 84),(R Z5684 u120 120),(R Z188 u84 84),(R Z188 u84 84)⟩,Z1739,(R u62 (R u57 Z2971 57) 62),Z4932⟩,⟨⟨(R u74 Z488 74),Z6345,(R u74 Z488 74),(R u74 Z488 74)⟩,(R (R Z1976 u110 110) u118 118),Z3618,(R Z5103 u84 84)⟩,⟨Z917,(R u48 (R u44 Z2260 44) 48),(R Z4038 u120 120),Z5260⟩,⟨(R (R (R Z1233 u84 84) u96 96) u120 120),Z2645,Z4747,Z5522⟩⟩,⟨⟨⟨Z291,Z5738,Z291,Z291⟩,Z1764,(R u62 (R u57 Z3131 57) 62),Z4973⟩,⟨⟨Z602,Z6782,Z602,Z602⟩,(R u48 Z2050 48),Z3776,(R (R (R Z5125 u84 84) u96 96) u124 124)⟩,⟨Z1041,(R u62 Z2356 62),(R (R Z4182 u84 84) u124 124),Z5299⟩,⟨Z1470,Z2735,(R Z4824 u124 124),(R Z5564 u124 124)⟩⟩,⟨⟨⟨(R u71 Z328 71),(R Z5766 u124 124),(R u71 Z328 71),(R u71 Z328 71)⟩,Z1847,Z3333,Z5012⟩,⟨⟨(R Z675 u10 10),(R (R Z6957 u52 52) u82 82),(R Z675 u10 10),(R Z675 u10 10)⟩,(R u121 Z2119 121),Z3829,(R Z5166 u84 84)⟩,⟨Z1079,(R u48 (R u44 Z2461 44) 48),(R (R Z4462 u96 96) u124 124),Z5444⟩,⟨Z1556,(R u62 Z2783 62),Z4862,(R (R Z5605 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z5653,(R u65 Z34 65),(R u65 Z34 65)⟩,(R u65 Z1701 65),(R u57 Z2938 57),(R Z4911 u84 84)⟩,⟨⟨(R u65 Z428 65),(R Z5855 u124 124),(R u65 Z428 65),(R u65 Z428 65)⟩,Z1921,Z3579,(R Z5064 u84 84)⟩,⟨⟨(R (R Z807 u96 96) u112 112),(R (R Z7510 u52 52) u82 82),(R (R Z807 u96 96) u112 112),(R (R Z807 u96 96) u112 112)⟩,Z2241,Z3879,(R Z5232 u120 120)⟩,⟨(R u71 Z1171 71),Z2585,(R Z4616 u124 124),(R Z5497 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5699 u120 120),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,Z1746,(R u57 Z3032 57),(R Z4953 u96 96)⟩,⟨⟨Z538,Z6503,Z538,Z538⟩,(R u71 Z2012 71),Z3677,(R Z5109 u84 84)⟩,⟨(R Z964 u84 84),Z2319,Z4082,(R Z5265 u120 120)⟩,⟨Z1353,Z2660,(R (R Z4766 u84 84) u124 124),(R Z5539 u120 120)⟩⟩,⟨⟨⟨Z295,(R Z5744 u120 120),Z295,Z295⟩,Z1797,(R u62 Z3193 62),(R Z4981 u96 96)⟩,⟨⟨Z618,(R Z6816 u52 52),Z618,Z618⟩,(R (R Z2080 u112 112) u120 120),Z3784,(R Z5138 u84 84)⟩,⟨Z1054,(R u62 (R u48 Z2364 48) 62),(R Z4248 u124 124),(R Z5305 u124 124)⟩,⟨(R (R (R Z1496 u89 89) u94 94) u125 125),Z2757,(R Z4830 u96 96),(R Z5579 u124 124)⟩⟩,⟨⟨⟨(R u71 Z332 71),(R Z5781 u124 124),(R u71 Z332 71),(R u71 Z332 71)⟩,Z1863,Z3372,Z5017⟩,⟨⟨(R u74 Z683 74),(R Z6990 u52 52),(R u74 Z683 74),(R u74 Z683 74)⟩,(R u121 Z2126 121),Z3835,(R (R Z5181 u84 84) u124 124)⟩,⟨Z1088,(R u57 Z2509 57),Z4478,Z5458⟩,⟨(R u127 Z1592 127),(R u62 Z2790 62),(R Z4866 u124 124),(R Z5611 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z5666,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,Z1718,(R u57 Z2947 57),(R (R Z4919 u84 84) u124 124)⟩,⟨⟨(R u90 (R u74 Z476 74) 90),(R Z5864 u124 124),(R u90 (R u74 Z476 74) 90),(R u90 (R u74 Z476 74) 90)⟩,Z1945,Z3594,(R Z5090 u84 84)⟩,⟨⟨(R u65 Z849 65),(R Z7632 u52 52),(R u65 Z849 65),(R u65 Z849 65)⟩,(R u48 (R u44 Z2248 44) 48),Z4002,(R Z5241 u96 96)⟩,⟨Z1193,(R (R Z2610 u82 82) u122 122),(R Z4710 u120 120),(R (R Z5506 u120 120) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z5709,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,Z1752,(R u127 (R u121 Z3056 121) 127),Z4960⟩,⟨⟨(R u44 Z553 44),(R Z6527 u52 52),(R u44 Z553 44),(R u44 Z553 44)⟩,(R u71 Z2019 71),Z3713,(R (R Z5113 u84 84) u124 124)⟩,⟨Z971,Z2339,(R Z4124 u84 84),Z5271⟩,⟨(R u92 Z1372 92),Z2664,Z4779,Z5545⟩⟩,⟨⟨⟨(R u71 Z319 71),(R (R Z5750 u120 120) u124 124),(R u71 Z319 71),(R u71 Z319 71)⟩,Z1814,(R u128 (R u127 Z3245 127) 128),(R Z4987 u96 96)⟩,⟨⟨Z641,(R Z6867 u52 52),Z641,Z641⟩,(R u57 Z2086 57),Z3792,(R Z5148 u84 84)⟩,⟨Z1067,Z2401,Z4392,(R Z5418 u96 96)⟩,⟨(R u62 Z1509 62),(R (R Z2766 u118 118) u125 125),Z4839,(R Z5590 u96 96)⟩⟩,⟨⟨⟨(R u71 Z361 71),(R Z5794 u124 124),(R u71 Z361 71),(R u71 Z361 71)⟩,(R Z1868 u108 108),Z3386,(R Z5027 u124 124)⟩,⟨⟨(R u71 Z742 71),Z7227,(R u71 Z742 71),(R u71 Z742 71)⟩,(R u74 Z2171 74),Z3860,(R (R (R Z5190 u84 84) u120 120) u124 124)⟩,⟨Z1102,(R u121 Z2538 121),(R Z4548 u124 124),Z5465⟩,⟨(R u127 Z1598 127),Z2828,(R Z4873 u120 120),(R (R Z5615 u96 96) u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17163 ok17163)
