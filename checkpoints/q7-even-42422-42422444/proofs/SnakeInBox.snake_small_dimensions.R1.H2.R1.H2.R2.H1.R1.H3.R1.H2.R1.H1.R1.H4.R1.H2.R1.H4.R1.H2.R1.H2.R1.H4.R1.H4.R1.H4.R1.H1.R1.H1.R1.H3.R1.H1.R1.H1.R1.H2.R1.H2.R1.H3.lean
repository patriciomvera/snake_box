import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s38759 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3211615) (lf 7453340386469849055280) (lf 155653)) (node (lf 4228112411) (lf 810733700605444124) (lf 4228112411) (lf 4228112411)) (node (lf 4765294659) (lf 1053942376416755766) (lf 4765294659) (lf 4765294659)) (node (lf 122610245001371) (lf 6125012661583527231496) (lf 122610245001371) (lf 122610245001371))) (node (node (lf 1646729) (lf 954862086109429812) (lf 1646729) (lf 1646729)) (node (lf 56628540137507) (lf 8633895976193365557292) (lf 56628540137507) (lf 56628540137507)) (node (lf 98531217821735768159698950) (lf 119854284357696) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 61029942616135) (lf 6493920523659648335884) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 5436088337) (lf 9329049664) (lf 5436088337) (lf 5436088337)) (node (lf 97318390243469) (lf 837768493180338228) (lf 97318390243469) (lf 97318390243469)) (node (lf 8634058124478226456714) (lf 1035940071327055948) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 62129856913457) (lf 7453277320681902964756) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 12416458903) (lf 9328918614) (lf 12416458903) (lf 12416458903)) (node (lf 101167217918116) (lf 7822257256844736544822) (lf 101167217918116) (lf 101167217918116)) (node (lf 1728595) (lf 128650914381910) (lf 1728595) (lf 1728595)) (node (lf 3293453) (lf 936849888300892192) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1597575) (lf 9060679691) (lf 972886383511928902) (lf 1597575)) (node (lf 35736342732817) (lf 837755300114546716) (lf 35736342732817) (lf 35736342732817)) (node (lf 42336097181763) (lf 918836586618650682) (lf 42336097181763) (lf 42336097181763)) (node (lf 12913148743045081579550) (lf 8191093033839028895752) (lf 12913148743045081579550) (lf 12913148743045081579550))) (node (node (lf 81000834017446539126980612) (lf 100064886784054) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11879637129) (lf 900814491527741484) (lf 11879637129) (lf 11879637129)) (node (lf 57730333745223) (lf 918844281589432392) (lf 57730333745223) (lf 57730333745223)) (node (lf 1071983720075411622) (lf 7010483400919983849484) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1812127763) (lf 109957605818379) (lf 1812127763) (lf 1812127763)) (node (lf 7449600047) (lf 900818887963639860) (lf 7449600047) (lf 7449600047)) (node (lf 936861435992506508) (lf 8634112166567665778764) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2023603) (lf 828753600967917590) (lf 2023603) (lf 2023603))) (node (node (lf 972878685320429716) (lf 1026940571136852058) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 105015642742935) (lf 7822320307239519846454) (lf 105015642742935) (lf 105015642742935)) (node (lf 1744981) (lf 1053967664244621408) (lf 1744981) (lf 1744981)) (node (lf 3293463) (lf 7453277329477995986980) (lf 3293463) (lf 3293463)))) (node (node (node (lf 4630814725) (lf 85769960259591) (lf 7969885257028256448574) (lf 4630814725)) (node (lf 11476983971) (lf 1035913683047989276) (lf 11476983971) (lf 11476983971)) (node (lf 112713432342723) (lf 1035930175722487866) (lf 112713432342723) (lf 112713432342723)) (node (lf 6778806339) (lf 8191147077034557440008) (lf 6778806339) (lf 6778806339))) (node (node (lf 7527046286980775231620) (lf 100064618807350) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 58827831877675) (lf 1053936877918928940) (lf 58827831877675) (lf 58827831877675)) (node (lf 119310502125765) (lf 1035937872303800392) (lf 119310502125765) (lf 119310502125765)) (node (lf 1925227) (lf 7453277316283856453644) (lf 1925227) (lf 1925227))) (node (node (lf 46732801122309) (lf 981896878281670732) (lf 46732801122309) (lf 46732801122309)) (node (lf 62126769446929) (lf 954862083492184116) (lf 62126769446929) (lf 62126769446929)) (node (lf 14027448519) (lf 1026937269984690260) (lf 14027448519) (lf 14027448519)) (node (lf 66528373178456) (lf 936831192845123606) (lf 66528373178456) (lf 66528373178456))) (node (node (lf 120409073885339) (lf 9329049696) (lf 120409073885339) (lf 120409073885339)) (node (lf 34088820293658) (lf 954863182332723254) (lf 34088820293658) (lf 34088820293658)) (node (lf 65427317923927) (lf 128650914431082) (lf 65427317923927) (lf 65427317923927)) (node (lf 3260711) (lf 936849888703545382) (lf 3260711) (lf 3260711)))) (node (node (node (lf 581639) (lf 94564442800139) (lf 999907975907491910) (lf 581639)) (node (lf 99517413499043) (lf 6715425585324827770924) (lf 99517413499043) (lf 99517413499043)) (node (lf 8412670172896167502018) (lf 1035937872303685696) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1876069) (lf 7969876220142187741192) (lf 1876069) (lf 1876069))) (node (node (lf 1302663) (lf 102263642062906) (lf 1302663) (lf 1302663)) (node (lf 8633859947400709554314) (lf 1053936878858616876) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 58829174300739) (lf 8634103157169387765832) (lf 58829174300739) (lf 58829174300739)) (node (lf 62129856929871) (lf 972854492306014220) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 99516339626117) (lf 1026937269984591879) (lf 99516339626117) (lf 99516339626117)) (node (lf 12148170915) (lf 981883682330198068) (lf 12148170915) (lf 12148170915)) (node (lf 62128917192781) (lf 1035947767908483158) (lf 62128917192781) (lf 62128917192781)) (node (lf 3187075) (lf 7453340374375221149722) (lf 3187075) (lf 3187075))) (node (node (lf 17594132365324) (lf 126452897874022) (lf 17594132365324) (lf 17594132365324)) (node (lf 35738356211759) (lf 8412697182392592056374) (lf 35738356211759) (lf 35738356211759)) (node (lf 53332287332425) (lf 5682263782215928414216) (lf 53332287332425) (lf 53332287332425)) (node (lf 3178821) (lf 7969786166841337839658) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 548875) (lf 3342697) (lf 7969930285327948841008) (lf 548875)) (node (lf 10805829787) (lf 810733702887145500) (lf 10805829787) (lf 10805829787)) (node (lf 6644392003) (lf 102262634971194) (lf 6644392003) (lf 6644392003)) (node (lf 122060489179290) (lf 7010456377123196321800) (lf 122060489179290) (lf 122060489179290))) (node (node (lf 352267) (lf 1026919680147488820) (lf 352267) (lf 352267)) (node (lf 10847144912193109417990) (lf 837764095133827116) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 8486430125394151096454) (lf 7516979264) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 61029808136231) (lf 7453151215494289850380) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 11879456909) (lf 9329115200) (lf 11879456909) (lf 11879456909)) (node (lf 95119165653132) (lf 954862082686713908) (lf 95119165653132) (lf 95119165653132)) (node (lf 44535388921925) (lf 981896875395989580) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129789796400) (lf 101165002719252) (lf 62129789796400) (lf 62129789796400))) (node (node (lf 14564139159) (lf 126450683002891) (lf 14564139159) (lf 14564139159)) (node (lf 101167217803412) (lf 837769594302578742) (lf 101167217803412) (lf 101167217803412)) (node (lf 5704933395) (lf 1053962166686449754) (lf 5704933395) (lf 5704933395)) (node (lf 3260687) (lf 882793494874718240) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1335443) (lf 900805696441352220) (lf 111063023288394) (lf 1335443)) (node (lf 10625756950164884652048) (lf 8043681221830785957916) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 55531042021443) (lf 8486457139288823463994) (lf 55531042021443) (lf 55531042021443)) (node (lf 53332690018385) (lf 8191102041038283653128) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 112709673787525) (lf 918834384642424839) (lf 112709673787525) (lf 112709673787525)) (node (lf 12416491657) (lf 8486421102795223040044) (lf 12416491657) (lf 12416491657)) (node (lf 57729796874309) (lf 918844283200045128) (lf 57729796874309) (lf 57729796874309)) (node (lf 62129454243941) (lf 7453223273088327909388) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 12013707411) (lf 1053952273296474184) (lf 12013707411) (lf 12013707411)) (node (lf 16040468655) (lf 900818889574252596) (lf 16040468655) (lf 16040468655)) (node (lf 1695823) (lf 112158240014412) (lf 1695823) (lf 1695823)) (node (lf 135255098540210) (lf 6494019608349008805910) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 1269787) (lf 119854821228551) (lf 1269787) (lf 1269787)) (node (lf 9076626847213796245654) (lf 8412616117599299239990) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 48384216547396) (lf 126451891093600) (lf 48384216547396) (lf 48384216547396)) (node (lf 3244315) (lf 972878685588357156) (lf 3244315) (lf 3244315)))) (node (node (node (lf 13221568645) (lf 810742500255236140) (lf 891820485338775620) (lf 13221568645)) (node (lf 15235113123) (lf 981870488727535644) (lf 15235113123) (lf 15235113123)) (node (lf 125907840311491) (lf 1026922977138868282) (lf 125907840311491) (lf 125907840311491)) (node (lf 7181459523) (lf 909828288926007304) (lf 7181459523) (lf 7181459523))) (node (node (lf 647185) (lf 900822189384204346) (lf 647185) (lf 647185)) (node (lf 90068884478223274941366282) (lf 8412697176895033917484) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 119310502109321) (lf 981894676372734024) (lf 119310502109321) (lf 119310502109321)) (node (lf 60480320782378) (lf 891813890684928012) (lf 60480320782378) (lf 60480320782378))) (node (node (lf 10537312403) (lf 112159515082828) (lf 10537312403) (lf 10537312403)) (node (lf 11879686289) (lf 954862084565925940) (lf 11879686289) (lf 11879686289)) (node (lf 14966972619) (lf 116556286394452) (lf 14966972619) (lf 14966972619)) (node (lf 2023663) (lf 7010483408616565243930) (lf 2023663) (lf 2023663))) (node (node (lf 8043492070650799079562) (lf 9329115232) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 105015911276699) (lf 8486457137089800208438) (lf 105015911276699) (lf 105015911276699)) (node (lf 65426780905495) (lf 6124949611188743929864) (lf 65426780905495) (lf 65426780905495)) (node (lf 3195179) (lf 7674728331454972461094) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1630343) (lf 94565516541963) (lf 8781623070961850581072) (lf 1630343)) (node (lf 11611185285) (lf 8043591158634331406380) (lf 11611185285) (lf 11611185285)) (node (lf 8412670172895966150788) (lf 112158239719488) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 57731139018789) (lf 7969885227341442498568) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1695903) (lf 112159514787904) (lf 1695903) (lf 1695903)) (node (lf 1417261) (lf 7379517383576880857140) (lf 1417261) (lf 1417261)) (node (lf 113813212455107) (lf 1035937872975020104) (lf 113813212455107) (lf 113813212455107)) (node (lf 110620845065368920025317422) (lf 7010456383720266088468) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 7822230220957683957892) (lf 1035944471588290644) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12282388627) (lf 1053941275965521972) (lf 12282388627) (lf 12282388627)) (node (lf 53331750363153) (lf 126450683084886) (lf 53331750363153) (lf 53331750363153)) (node (lf 3293443) (lf 891797395594592282) (lf 3293443) (lf 3293443))) (node (node (lf 88521223348365) (lf 128650914381831) (lf 88521223348365) (lf 88521223348365)) (node (lf 12819325103) (lf 1026920777310273590) (lf 12819325103) (lf 12819325103)) (node (lf 12691900403601495457864) (lf 7453151213295266594824) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 3211591) (lf 936849888971980842) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1106053) (lf 3252619) (lf 909831590682116158) (lf 1106053)) (node (lf 10671579287) (lf 819740899860201500) (lf 10671579287) (lf 10671579287)) (node (lf 15235326147) (lf 8043681238323460374586) (lf 15235326147) (lf 15235326147)) (node (lf 53332690034775) (lf 6272613635771236352008) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 1400971) (lf 98965107114036) (lf 1400971) (lf 1400971)) (node (lf 15503581351) (lf 94566053576748) (lf 15503581351) (lf 15503581351)) (node (lf 1646665) (lf 125352379449408) (lf 1646665) (lf 1646665)) (node (lf 131407143526567) (lf 828747003226963980) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 14026940553) (lf 954873081225707592) (lf 14026940553) (lf 14026940553)) (node (lf 3288719399) (lf 1026919677798383668) (lf 3288719399) (lf 3288719399)) (node (lf 43985633099844) (lf 1026932871938179148) (lf 43985633099844) (lf 43985633099844)) (node (lf 974931) (lf 7969885233938512265236) (lf 974931) (lf 974931))) (node (node (lf 14563844233) (lf 7516897291) (lf 14563844233) (lf 14563844233)) (node (lf 531458844581576742) (lf 100061330014262) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 6107586627) (lf 8634103167064992415834) (lf 6107586627) (lf 6107586627)) (node (lf 3195157) (lf 936836690403262496) (lf 3195157) (lf 3195157)))) (node (node (node (lf 872488965) (lf 85770967367708) (lf 1071971072872398928) (lf 872488965)) (node (lf 1335331) (lf 900805695434719260) (lf 1335331) (lf 1335331)) (node (lf 55531042054213) (lf 1026922976333447226) (lf 55531042054213) (lf 55531042054213)) (node (lf 53332622901328) (lf 7010528434717234380808) (lf 53332622901328) (lf 53332622901328))) (node (node (lf 95118293049477) (lf 100064886964278) (lf 95118293049477) (lf 95118293049477)) (node (lf 101166211170440) (lf 954857685445673004) (lf 101166211170440) (lf 101166211170440)) (node (lf 57729259970569) (lf 8412670170690432434248) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129454243913) (lf 7674593209172499939340) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 12013756563) (lf 109960491827272) (lf 12013756563) (lf 12013756563)) (node (lf 12819226791) (lf 918833286473154612) (lf 12819226791) (lf 12819226791)) (node (lf 7449747535) (lf 1035944469373567060) (lf 7449747535) (lf 7449747535)) (node (lf 8121147447) (lf 855785094336987158) (lf 8121147447) (lf 8121147447))) (node (node (lf 85231410240267290920763402) (lf 125351037239303) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12416639157) (lf 900819989085880374) (lf 12416639157) (lf 12416639157)) (node (lf 119311307530437) (lf 8634112179761805312100) (lf 119311307530437) (lf 119311307530437)) (node (lf 3211553) (lf 972867686445547556) (lf 3211553) (lf 3211553)))) (node (node (node (lf 11074183301) (lf 900814488306286603) (lf 972885278631592004) (lf 11074183301)) (node (lf 55528894275619) (lf 85769960816668) (lf 55528894275619) (lf 55528894275619)) (node (lf 112713432342661) (lf 1053944575440011322) (lf 112713432342661) (lf 112713432342661)) (node (lf 15369789635) (lf 101164197412872) (lf 15369789635) (lf 15369789635))) (node (node (lf 1187979) (lf 102263910301754) (lf 1187979) (lf 1187979)) (node (lf 102815948431523) (lf 1035922479141093420) (lf 102815948431523) (lf 102815948431523)) (node (lf 972891882211819656) (lf 981894677446475848) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 129207851638955) (lf 7674701295563557027852) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 117108525670547) (lf 112159515148364) (lf 117108525670547) (lf 117108525670547)) (node (lf 3959857203) (lf 1026919677798563892) (lf 3959857203) (lf 3959857203)) (node (lf 16040845519) (lf 1026937271326900308) (lf 16040845519) (lf 16040845519)) (node (lf 1958079) (lf 6494019610548032061466) (lf 1958079) (lf 1958079))) (node (node (lf 1286173) (lf 125352379449351) (lf 1286173) (lf 1286173)) (node (lf 104466155454618) (lf 981884780365398070) (lf 104466155454618) (lf 104466155454618)) (node (lf 4353827965996922093590) (lf 7010393326728413020168) (lf 4353827965996922093590) (lf 4353827965996922093590)) (node (lf 3178801) (lf 7674755353052736733222) (lf 3178801) (lf 3178801)))) (node (node (node (lf 9740205138888510980100) (lf 94567329103916) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 15369281669) (lf 7379517379178834346028) (lf 15369281669) (lf 15369281669)) (node (lf 56629748359235) (lf 116555749425216) (lf 56629748359235) (lf 56629748359235)) (node (lf 57181383196708) (lf 7674755336560062316552) (lf 57181383196708) (lf 57181383196708))) (node (node (lf 1140957193) (lf 9328836672) (lf 1140957193) (lf 1140957193)) (node (lf 26941055082509) (lf 8043600170231632674868) (lf 26941055082509) (lf 26941055082509)) (node (lf 129206375243971) (lf 109959216758856) (lf 129206375243971) (lf 129206375243971)) (node (lf 131407411994831) (lf 6272613642368306118676) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 10256777031044682629126) (lf 116557561593940) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1482805) (lf 1026919678603984948) (lf 1482805) (lf 1482805)) (node (lf 114912858317001) (lf 1035953265466703958) (lf 114912858317001) (lf 114912858317001)) (node (lf 3211529) (lf 7305658338692754096160) (lf 3211529) (lf 3211529))) (node (node (lf 86321998758028) (lf 9060679792) (lf 86321998758028) (lf 86321998758028)) (node (lf 860289795624386718) (lf 100063611977782) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 52232909840411) (lf 828744803935240200) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162443) (lf 7674737340853250474026) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1597573) (lf 9060401163) (lf 972885284000301124) (lf 1597573)) (node (lf 14966579351) (lf 8486322014807327686684) (lf 14966579351) (lf 14966579351)) (node (lf 14161633475) (lf 8633977048683239768122) (lf 14161633475) (lf 14161633475)) (node (lf 53332690001951) (lf 6272631650169745866760) (lf 53332690001951) (lf 53332690001951))) (node (node (lf 42333143932933) (lf 98964099989515) (lf 42333143932933) (lf 42333143932933)) (node (lf 11879637157) (lf 900814489917128748) (lf 11879637157) (lf 11879637157)) (node (lf 40136939708425) (lf 8053981248) (lf 40136939708425) (lf 40136939708425)) (node (lf 131407143297191) (lf 693631315408535564) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1204243) (lf 981894678989979720) (lf 1204243) (lf 1204243)) (node (lf 4228243499) (lf 7527172400960118521908) (lf 4228243499) (lf 4228243499)) (node (lf 114912724082885) (lf 112158239883340) (lf 114912724082885) (lf 114912724082885)) (node (lf 679987) (lf 7305631311597431685142) (lf 679987) (lf 679987))) (node (node (lf 14564139169) (lf 8053768203) (lf 14564139169) (lf 14564139169)) (node (lf 105015777091751) (lf 1053942375476887606) (lf 105015777091751) (lf 105015777091751)) (node (lf 14295916691) (lf 1035947769116541018) (lf 14295916691) (lf 14295916691)) (node (lf 3162391) (lf 7453250307880231714852) (lf 3162391) (lf 3162391)))) (node (node (node (lf 2483134469) (lf 1026906486276390940) (lf 122058139566174) (lf 2483134469)) (node (lf 11208532131) (lf 954848890426392604) (lf 11208532131) (lf 11208532131)) (node (lf 55530505150469) (lf 8412697184591615311930) (lf 55530505150469) (lf 55530505150469)) (node (lf 53332220182560) (lf 8191120055436793167880) (lf 53332220182560) (lf 53332220182560))) (node (node (lf 6346382602072256233604) (lf 1026920779927552054) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 32438747504683) (lf 954857687056285740) (lf 32438747504683) (lf 32438747504683)) (node (lf 57730333745161) (lf 954873080219074632) (lf 57730333745161) (lf 57730333745161)) (node (lf 66527500738633) (lf 7453250294686092181516) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 29139004465171) (lf 109960491892808) (lf 29139004465171) (lf 29139004465171)) (node (lf 1450033) (lf 918833287546896436) (lf 1450033) (lf 1450033)) (node (lf 6375989319) (lf 981901273442500692) (lf 6375989319) (lf 6375989319)) (node (lf 2023655) (lf 972878684648833046) (lf 2023655) (lf 2023655))) (node (node (lf 102815008792731) (lf 126452897726560) (lf 102815008792731) (lf 102815008792731)) (node (lf 34638576115755) (lf 8412634131997808754742) (lf 34638576115755) (lf 34638576115755)) (node (lf 118761551708308) (lf 1053967665184194660) (lf 118761551708308) (lf 118761551708308)) (node (lf 3309861) (lf 8781442903887011250214) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1105927) (lf 954857688331354156) (lf 7969930297422576746566) (lf 1105927)) (node (lf 10773348923200854310916) (lf 1035913683719208988) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 125908377247941) (lf 109956934729792) (lf 125908377247941) (lf 125908377247941)) (node (lf 15504007331) (lf 7674701293364533772296) (lf 15504007331) (lf 15504007331))) (node (node (lf 1695889) (lf 1053944576715079738) (lf 1695889) (lf 1695889)) (node (lf 129204361715875) (lf 8486529189186280128556) (lf 129204361715875) (lf 129204361715875)) (node (lf 58829174317131) (lf 1053952271081799752) (lf 58829174317131) (lf 58829174317131)) (node (lf 129207784521898) (lf 7674755338759085572108) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 14295474325) (lf 116554675683335) (lf 14295474325) (lf 14295474325)) (node (lf 3691405347) (lf 98964100268084) (lf 3691405347) (lf 3691405347)) (node (lf 62127843434569) (lf 1053958869091172436) (lf 62127843434569) (lf 62127843434569)) (node (lf 16577716415) (lf 891813891624452122) (lf 16577716415) (lf 16577716415))) (node (node (lf 18143888187405) (lf 1053968765970890854) (lf 18143888187405) (lf 18143888187405)) (node (lf 1564735) (lf 1053942375477067830) (lf 1564735) (lf 1564735)) (node (lf 66526426882133) (lf 8190984947447971807240) (lf 66526426882133) (lf 66526426882133)) (node (lf 3162431) (lf 828759099868315690) (lf 3162431) (lf 3162431)))) (node (node (node (lf 13490004101) (lf 98965375156276) (lf 13490004101) (lf 13490004101)) (node (lf 125906229436549) (lf 8043600165833586163756) (lf 125906229436549) (lf 125906229436549)) (node (lf 56630687948871) (lf 7516897344) (lf 56630687948871) (lf 56630687948871)) (node (lf 125909249589412) (lf 972852293282758664) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 2214731785) (lf 125353654517824) (lf 2214731785) (lf 2214731785)) (node (lf 26391299260428) (lf 8633895980591412068404) (lf 26391299260428) (lf 26391299260428)) (node (lf 129207314800843) (lf 954875278705459276) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040911055) (lf 7453205263087864905748) (lf 16040911055) (lf 16040911055))) (node (node (lf 819742003734659206) (lf 116557561659476) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 29140413874196) (lf 1035926878395613236) (lf 29140413874196) (lf 29140413874196)) (node (lf 941365585509941392) (lf 1053968763756265558) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3178765) (lf 7305676353091263610912) (lf 3178765) (lf 3178765))) (node (node (lf 2214846487) (lf 8412490002516081475612) (lf 2214846487) (lf 2214846487)) (node (lf 35738289045536) (lf 8634112154473037873206) (lf 35738289045536) (lf 35738289045536)) (node (lf 51683154018330) (lf 7674521149379438624776) (lf 51683154018330) (lf 51683154018330)) (node (lf 3244369) (lf 909828291610361904) (lf 3244369) (lf 3244369)))))) (node (node (node (node (node (lf 286725) (lf 3244383) (lf 7674737344151785357360) (lf 286725)) (node (lf 6375596059) (lf 8043591149838238384156) (lf 6375596059) (lf 6375596059)) (node (lf 5033730115) (lf 100063612108854) (lf 5033730115) (lf 5033730115)) (node (lf 120410684874907) (lf 6272586614173472079880) (lf 120410684874907) (lf 120410684874907))) (node (node (lf 1138699) (lf 98965106901044) (lf 1138699) (lf 1138699)) (node (lf 56628540203047) (lf 819749697698054188) (lf 56628540203047) (lf 56628540203047)) (node (lf 127007083520195) (lf 119854821228608) (lf 127007083520195) (lf 127007083520195)) (node (lf 57731273252903) (lf 828743704692031500) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 5436219409) (lf 8053587975) (lf 5436219409) (lf 5436219409)) (node (lf 96768634470564) (lf 8486340042399976734772) (lf 96768634470564) (lf 96768634470564)) (node (lf 8634058123378647646346) (lf 1053954470104973388) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 62129856716849) (lf 8781442893991406600212) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 14563942551) (lf 125353386082390) (lf 14563942551) (lf 14563942551)) (node (lf 101167217918100) (lf 837769592691966006) (lf 101167217918100) (lf 101167217918100)) (node (lf 5839167571) (lf 8053981270) (lf 5839167571) (lf 5839167571)) (node (lf 3162383) (lf 972878685319921696) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1204363) (lf 774704907143184412) (lf 108864000032838) (lf 1204363)) (node (lf 53330676293661) (lf 837755300651417628) (lf 53330676293661) (lf 53330676293661)) (node (lf 55530236715075) (lf 954865381355978810) (lf 55530236715075) (lf 55530236715075)) (node (lf 14967070927) (lf 8781388844198808289288) (lf 14967070927) (lf 14967070927))) (node (node (lf 81000834017453136398098442) (lf 900819985864507399) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 12416508041) (lf 918828887755554860) (lf 12416508041) (lf 12416508041)) (node (lf 48933166964745) (lf 8412634141893413404744) (lf 48933166964745) (lf 48933166964745)) (node (lf 1108012517094375590) (lf 7305631306099873546252) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 5570224147) (lf 1026930675532202056) (lf 5570224147) (lf 5570224147)) (node (lf 11879702699) (lf 8486403092794760036404) (lf 11879702699) (lf 11879702699)) (node (lf 114362968260748) (lf 1035940071998275660) (lf 114362968260748) (lf 114362968260748)) (node (lf 1859795) (lf 7010510428015306260502) (lf 1859795) (lf 1859795))) (node (node (lf 972878684649324680) (lf 1035947770391609434) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 7010591510958326464662) (lf 900819986804178998) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 48933972369477) (lf 125351842578528) (lf 48933972369477) (lf 48933972369477)) (node (lf 3326231) (lf 7969786163542802956324) (lf 3326231) (lf 3326231)))) (node (node (node (lf 9463472261) (lf 85770967646236) (lf 7674737355146901635140) (lf 9463472261)) (node (lf 12013854883) (lf 85769960734748) (lf 12013854883) (lf 12013854883)) (node (lf 117111478853827) (lf 102262098362426) (lf 117111478853827) (lf 117111478853827)) (node (lf 7181492323) (lf 8781442887394336833544) (lf 7181492323) (lf 7181492323))) (node (node (lf 139275) (lf 100063611633675) (lf 139275) (lf 139275)) (node (lf 58827831894059) (lf 94565516886060) (lf 58827831894059) (lf 58827831894059)) (node (lf 110514274869385) (lf 1053952271081717832) (lf 110514274869385) (lf 110514274869385)) (node (lf 61030076604459) (lf 7969786150348663422988) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 10182836931262867980292) (lf 112159246516300) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 11215908654132681342992) (lf 8412670159695316156468) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14966989007) (lf 1035944469373648980) (lf 14966989007) (lf 14966989007)) (node (lf 8121139304) (lf 972859989864153110) (lf 8121139304) (lf 8121139304))) (node (node (lf 102815008776339) (lf 8053850119) (lf 102815008776339) (lf 102815008776339)) (node (lf 34088820228122) (lf 8043735279319965663286) (lf 34088820228122) (lf 34088820228122)) (node (lf 48934106488855) (lf 5534653800828964536328) (lf 48934106488855) (lf 48934106488855)) (node (lf 3309863) (lf 972878685722574886) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1122439) (lf 1026915279751708683) (lf 8191291228506517274698) (lf 1122439)) (node (lf 125905692565667) (lf 7379508371979579588652) (lf 125905692565667) (lf 125905692565667)) (node (lf 7822338331541218279556) (lf 109958679560256) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 57731139264581) (lf 882780300735184904) (lf 57731139264581) (lf 57731139264581))) (node (node (lf 1433735) (lf 102262634921995) (lf 1433735) (lf 1433735)) (node (lf 8633913991695816810634) (lf 94566053969964) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 58829979639883) (lf 1026930673720262728) (lf 58829979639883) (lf 58829979639883)) (node (lf 62129856929839) (lf 5903633724897170210836) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 117108525670533) (lf 1026937272333533268) (lf 117108525670533) (lf 117108525670533)) (node (lf 12148170899) (lf 981883682867068980) (lf 12148170899) (lf 12148170899)) (node (lf 53331750395921) (lf 119854284357718) (lf 53331750395921) (lf 53331750395921)) (node (lf 3195139) (lf 7674701303260138422298) (lf 3195139) (lf 3195139))) (node (node (lf 88521223397525) (lf 126451891093515) (lf 88521223397525) (lf 88521223397525)) (node (lf 35738356211743) (lf 8486484158687564480566) (lf 35738356211743) (lf 35738356211743)) (node (lf 66526963769429) (lf 6124985639985762959368) (lf 66526963769429) (lf 66526963769429)) (node (lf 3227973) (lf 792726999885283370) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 286739) (lf 3244399) (lf 936845486496284720) (lf 286739)) (node (lf 10805829783) (lf 6863008536317934354460) (lf 10805829783) (lf 10805829783)) (node (lf 13356277955) (lf 7527172404258653405242) (lf 13356277955) (lf 13356277955)) (node (lf 120410617757850) (lf 7305604282303086018568) (lf 120410617757850) (lf 120410617757850))) (node (node (lf 614411) (lf 1026919680415924276) (lf 614411) (lf 614411)) (node (lf 12282290339) (lf 837764096744439852) (lf 12282290339) (lf 12282290339)) (node (lf 1035937878814244998) (lf 8053850176) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 4353927054535982596166) (lf 8781316788803793485836) (lf 4353927054535982596166) (lf 4353927054535982596166))) (node (node (lf 14026940557) (lf 918844284206678088) (lf 14026940557) (lf 14026940557)) (node (lf 96768634421388) (lf 98961818386484) (lf 96768634421388) (lf 96768634421388)) (node (lf 44535388921869) (lf 8412697194487219961932) (lf 44535388921869) (lf 44535388921869)) (node (lf 62129789599792) (lf 7305793440084505690132) (lf 62129789599792) (lf 62129789599792))) (node (node (lf 10805747849) (lf 126453166162006) (lf 10805747849) (lf 10805747849)) (node (lf 1499191) (lf 900819985864589366) (lf 1499191) (lf 1499191)) (node (lf 6107619411) (lf 119854284406874) (lf 6107619411) (lf 6107619411)) (node (lf 3293455) (lf 7674737335355692335136) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1597587) (lf 900805696709787676) (lf 972891881070067792) (lf 1597587)) (node (lf 10805829789) (lf 900805693824106524) (lf 10805829789) (lf 10805829789)) (node (lf 46734412161093) (lf 954865383100809274) (lf 46734412161093) (lf 46734412161093)) (node (lf 53332690018337) (lf 747672311913824264) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 95118293082253) (lf 918834384642424843) (lf 95118293082253) (lf 95118293082253)) (node (lf 828759099600830600) (lf 918828889500385324) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 44535120437257) (lf 954873077937373256) (lf 44535120437257) (lf 44535120437257)) (node (lf 66527500755045) (lf 7674584201973245181964) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 14161191059) (lf 109958679560199) (lf 14161191059) (lf 14161191059)) (node (lf 11745452199) (lf 7822338320538517733428) (lf 11745452199) (lf 11745452199)) (node (lf 5436465227) (lf 981901273039814740) (lf 5436465227) (lf 5436465227)) (node (lf 2023543) (lf 7010555464011580047382) (lf 2023543) (lf 2023543))) (node (node (lf 50031738724379) (lf 119855828107354) (lf 50031738724379) (lf 50031738724379)) (node (lf 9076653869361651826838) (lf 8486403093894271664182) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 48384216547348) (lf 128650377511008) (lf 48384216547348) (lf 48384216547348)) (node (lf 3277083) (lf 7674737337554715590692) (lf 3277083) (lf 3277083)))) (node (node (node (lf 10000375941) (lf 819749693805658123) (lf 909834883848290372) (lf 10000375941)) (node (lf 8338730055520019054755) (lf 1026906483659112476) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 125908377182403) (lf 1026922977675739194) (lf 125908377182403) (lf 125908377182403)) (node (lf 7181459491) (lf 936849886690279432) (lf 7181459491) (lf 7181459491))) (node (node (lf 385055) (lf 954865384912748602) (lf 385055) (lf 385055)) (node (lf 96218878664867) (lf 8486484153190006341676) (lf 96218878664867) (lf 96218878664867)) (node (lf 7969930299079227113608) (lf 8412697192288196706376) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 58830449360938) (lf 936849886958714892) (lf 58830449360938) (lf 58830449360938))) (node (node (lf 12147925139) (lf 112158239719431) (lf 12147925139) (lf 12147925139)) (node (lf 97318457409680) (lf 954862085102796852) (lf 97318457409680) (lf 97318457409680)) (node (lf 16040714443) (lf 8486529211176512684116) (lf 16040714443) (lf 16040714443)) (node (lf 2023647) (lf 7305631313796454940698) (lf 2023647) (lf 2023647))) (node (node (lf 8043618172539944263818) (lf 1035953267949748324) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 105015911211163) (lf 8634031089679745056822) (lf 105015911211163) (lf 105015911211163)) (node (lf 4353854988144777773126) (lf 6272523563778688778248) (lf 4353854988144777773126) (lf 4353854988144777773126)) (node (lf 3244331) (lf 7674737338654227218470) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1122313) (lf 94567329038380) (lf 1122313) (lf 1122313)) (node (lf 15369347237) (lf 8486313016404165951532) (lf 15369347237) (lf 15369347237)) (node (lf 8412670172896167501956) (lf 116554004594752) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 57181383442500) (lf 8191246156226359771144) (lf 57181383442500) (lf 57181383442500))) (node (node (lf 1695919) (lf 116557561364544) (lf 1695919) (lf 1695919)) (node (lf 26941055131685) (lf 7527091336166825705524) (lf 26941055131685) (lf 26941055131685)) (node (lf 120410416455883) (lf 1035937873511891016) (lf 120410416455883) (lf 120410416455883)) (node (lf 13503521126143666798638) (lf 7305604288900155785236) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 1237015) (lf 1035944471856726100) (lf 1237015) (lf 1237015)) (node (lf 12550824099) (lf 98963563479092) (lf 12550824099) (lf 12550824099)) (node (lf 62127843385361) (lf 128649974775894) (lf 62127843385361) (lf 62127843385361)) (node (lf 3318163) (lf 972862188887408666) (lf 3318163) (lf 3318163))) (node (node (lf 720662262378037388) (lf 128651921129578) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12819325087) (lf 1035927976699232310) (lf 12819325087) (lf 12819325087)) (node (lf 14564368585) (lf 7674512142180183867400) (lf 14564368585) (lf 14564368585)) (node (lf 3227975) (lf 972878685991010346) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1138821) (lf 3187075) (lf 936853188446388286) (lf 1138821)) (node (lf 12819095707) (lf 8043600157037493141532) (lf 12819095707) (lf 12819095707)) (node (lf 13624729795) (lf 900822186498523194) (lf 13624729795) (lf 13624729795)) (node (lf 53332690034767) (lf 7305631303900850290696) (lf 53332690034767) (lf 53332690034767))) (node (node (lf 1663115) (lf 98965375549492) (lf 1663115) (lf 1663115)) (node (lf 15503646887) (lf 7822320301741961707564) (lf 15503646887) (lf 15503646887)) (node (lf 44535120453701) (lf 126451354222656) (lf 44535120453701) (lf 44535120453701)) (node (lf 127008828350631) (lf 7010456379322219577356) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 11879587985) (lf 954873077803057163) (lf 11879587985) (lf 11879587985)) (node (lf 4228259887) (lf 1035926877187342388) (lf 4228259887) (lf 4228259887)) (node (lf 43985633099788) (lf 1035940071327137868) (lf 43985633099788) (lf 43985633099788)) (node (lf 974899) (lf 891794097059708948) (lf 974899) (lf 974899))) (node (node (lf 14564139157) (lf 9329049686) (lf 14564139157) (lf 14564139157)) (node (lf 531458844581576726) (lf 981884780365217846) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 6107586579) (lf 1026940569324912730) (lf 6107586579) (lf 6107586579)) (node (lf 3227925) (lf 972865487422292000) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1409359877) (lf 85771235803164) (lf 999917876880851032) (lf 1409359877)) (node (lf 2617548835) (lf 918820093944234012) (lf 2617548835) (lf 2617548835)) (node (lf 55530236715013) (lf 1035930175722405946) (lf 55530236715013) (lf 55530236715013)) (node (lf 53332622901280) (lf 7305676339897124077576) (lf 53332622901280) (lf 53332622901280))) (node (node (lf 112710479093893) (lf 981884783653765174) (lf 112710479093893) (lf 112710479093893)) (node (lf 101166882275464) (lf 8412670155297269645356) (lf 101166882275464) (lf 101166882275464)) (node (lf 57730333810761) (lf 8486457146985404858440) (lf 57730333810761) (lf 57730333810761)) (node (lf 66527500755017) (lf 6494019602851450667020) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 14161240211) (lf 109959216431111) (lf 14161240211) (lf 14161240211)) (node (lf 16040452263) (lf 8412634130898297126964) (lf 16040452263) (lf 16040452263)) (node (lf 5302214727) (lf 1053958868151484500) (lf 5302214727) (lf 5302214727)) (node (lf 7986798679) (lf 891813891356016662) (lf 7986798679) (lf 7986798679))) (node (node (lf 85232590831888008332066826) (lf 125353386082400) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1515703) (lf 7822338321638029361206) (lf 1515703) (lf 1515703)) (node (lf 117112149942421) (lf 1035953266137808996) (lf 117112149942421) (lf 117112149942421)) (node (lf 3244321) (lf 828755801064947750) (lf 3244321) (lf 3244321)))) (node (node (node (lf 13221666949) (lf 900814492802809900) (lf 999906876395864132) (lf 13221666949)) (node (lf 29140078338053) (lf 8486529180390187106332) (lf 29140078338053) (lf 29140078338053)) (node (lf 125908377215173) (lf 102262635364410) (lf 125908377215173) (lf 125908377215173)) (node (lf 15369789603) (lf 1071957875511640072) (lf 15369789603) (lf 15369789603))) (node (node (lf 1187975) (lf 1026922976333217803) (lf 1187975) (lf 1187975)) (node (lf 129204227498147) (lf 1053936877919010860) (lf 129204227498147) (lf 129204227498147)) (node (lf 972891882211803272) (lf 981894677983346760) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 130857656139978) (lf 882782499758440460) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 117110136283283) (lf 116557292945492) (lf 117110136283283) (lf 117110136283283)) (node (lf 3557187619) (lf 1035926877187522612) (lf 3557187619) (lf 3557187619)) (node (lf 8781650092566125297862) (lf 8634112170965712289876) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1827007) (lf 7010555466210603302938) (lf 1827007) (lf 1827007))) (node (node (lf 18143888236565) (lf 125353386246244) (lf 18143888236565) (lf 18143888236565)) (node (lf 104466155389082) (lf 100062001283126) (lf 104466155389082) (lf 104466155389082)) (node (lf 1777753) (lf 7305541231908302716936) (lf 1777753) (lf 1777753)) (node (lf 3211569) (lf 8191291208715307974694) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1188989884648439812) (lf 819754091852234763) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 99517413499013) (lf 7527091331768779194412) (lf 99517413499013) (lf 99517413499013)) (node (lf 47834058006599) (lf 116556286296128) (lf 47834058006599) (lf 47834058006599)) (node (lf 125909316706469) (lf 7969930263337716285448) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 2214731789) (lf 119856096297024) (lf 2214731789) (lf 2214731789)) (node (lf 26391299309604) (lf 819754094670823476) (lf 26391299309604) (lf 26391299309604)) (node (lf 129207314784459) (lf 954875276960628812) (lf 129207314784459) (lf 129207314784459)) (node (lf 131407411994799) (lf 828750302298767380) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 10671546515) (lf 116556286296071) (lf 10671546515) (lf 10671546515)) (node (lf 29140413874196) (lf 1026919679140855860) (lf 29140413874196) (lf 29140413874196)) (node (lf 114912724066449) (lf 1053967664244621398) (lf 114912724066449) (lf 114912724066449)) (node (lf 3227913) (lf 7453232291282698944544) (lf 3227913) (lf 3227913))) (node (node (lf 87971467526284) (lf 8053981195) (lf 87971467526284) (lf 87971467526284)) (node (lf 35738356162593) (lf 8486529194683838267446) (lf 35738356162593) (lf 35738356162593)) (node (lf 50033349713947) (lf 7010438362724686807048) (lf 50033349713947) (lf 50033349713947)) (node (lf 3195211) (lf 891806191687614506) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 1138823) (lf 9060483083) (lf 107764488405060) (lf 1138823)) (node (lf 1318945) (lf 8633895967397272535068) (lf 1318945) (lf 1318945)) (node (lf 15235375299) (lf 900822187572265018) (lf 15235375299) (lf 15235375299)) (node (lf 52232909938767) (lf 6493992579054663139336) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 42334217805837) (lf 98965375615028) (lf 42334217805837) (lf 42334217805837)) (node (lf 12416508069) (lf 8412616112101741101100) (lf 12416508069) (lf 12416508069)) (node (lf 48933703852103) (lf 7822338331533634011208) (lf 48933703852103) (lf 48933703852103)) (node (lf 135805189808295) (lf 6272613637970259607564) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1543675923) (lf 981894679258415176) (lf 1543675923) (lf 1543675923)) (node (lf 7449468971) (lf 7822320306140008218676) (lf 7449468971) (lf 7449468971)) (node (lf 112713566560397) (lf 8486529206778466173004) (lf 112713566560397) (lf 112713566560397)) (node (lf 64877763379250) (lf 7674566193072293806102) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 14564139145) (lf 9329115222) (lf 14564139145) (lf 14564139145)) (node (lf 105015642841255) (lf 100063074844726) (lf 105015642841255) (lf 105015642841255)) (node (lf 14698569923) (lf 1053962167626055770) (lf 14698569923) (lf 14698569923)) (node (lf 3211543) (lf 7969759141945038684196) (lf 3211543) (lf 3211543)))) (node (node (node (lf 4630618117) (lf 1035913685531148316) (lf 130854232637544) (lf 4630618117)) (node (lf 11476967587) (lf 954848890963263516) (lf 11476967587) (lf 11476967587)) (node (lf 97926090784102505085681668) (lf 981886980865081402) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1859683) (lf 7010555456314998652936) (lf 1859683) (lf 1859683))) (node (node (lf 7526974222789667537028) (lf 1035927979182309430) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 58827026571307) (lf 981879282807259180) (lf 58827026571307) (lf 58827026571307)) (node (lf 3837319128084159971396) (lf 981894675970048072) (lf 3837319128084159971396) (lf 3837319128084159971396)) (node (lf 66528037642313) (lf 7969759128750899150860) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 46732801122323) (lf 954875280517398604) (lf 46732801122323) (lf 46732801122323)) (node (lf 62126769446959) (lf 918833288083767348) (lf 62126769446959) (lf 62126769446959)) (node (lf 7449731143) (lf 8412697198885266473044) (lf 7449731143) (lf 7449731143)) (node (lf 2023607) (lf 101165136936982) (lf 2023607) (lf 2023607))) (node (node (lf 120407194837147) (lf 126450683084811) (lf 120407194837147) (lf 120407194837147)) (node (lf 34638576050203) (lf 8486421108292781178934) (lf 34638576050203) (lf 34638576050203)) (node (lf 972894631594852500) (lf 125352379547748) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3162407) (lf 855785095410728998) (lf 3162407) (lf 3162407)))) (node (node (node (lf 73735) (lf 94567328825388) (lf 936857581124190278) (lf 73735)) (node (lf 11611185315) (lf 1035913684256079900) (lf 11611185315) (lf 11611185315)) (node (lf 117111747289221) (lf 981894675969933376) (lf 117111747289221) (lf 117111747289221)) (node (lf 15772442819) (lf 855758702970912776) (lf 15772442819) (lf 15772442819))) (node (node (lf 1302667) (lf 102262098051083) (lf 1302667) (lf 1302667)) (node (lf 129205167055019) (lf 1026915281094344748) (lf 129205167055019) (lf 129205167055019)) (node (lf 50032947060803) (lf 109958679756872) (lf 50032947060803) (lf 50032947060803)) (node (lf 1071985919098699946) (lf 8191291194421656813580) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 12147925125) (lf 116557293027412) (lf 12147925125) (lf 12147925125)) (node (lf 3691405331) (lf 981883681256456244) (lf 3691405331) (lf 3691405331)) (node (lf 62128917192783) (lf 116556286525524) (lf 62128917192783) (lf 62128917192783)) (node (lf 16040845503) (lf 936849887898239002) (lf 16040845503) (lf 16040845503))) (node (node (lf 17594132414484) (lf 126452897808486) (lf 17594132414484) (lf 17594132414484)) (node (lf 35738356244535) (lf 100063075024950) (lf 35738356244535) (lf 35738356244535)) (node (lf 53332287348809) (lf 630578721601978376) (lf 53332287348809) (lf 53332287348809)) (node (lf 3244351) (lf 7010555475006696325162) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1187977) (lf 900818890580885556) (lf 1187977) (lf 1187977)) (node (lf 8412526040113556504708) (lf 819749696624312364) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 98530627489893313900199942) (lf 8053768256) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 125909249589412) (lf 999873891047030792) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 3288473609) (lf 126453166161984) (lf 3288473609) (lf 3288473609)) (node (lf 97318390292645) (lf 819754095744565300) (lf 97318390292645) (lf 97318390292645)) (node (lf 129207314768067) (lf 954875279242330188) (lf 129207314768067) (lf 129207314768067)) (node (lf 16040911023) (lf 8781370836397368541204) (lf 16040911023) (lf 16040911023))) (node (node (lf 10134659209) (lf 119855827861590) (lf 10134659209) (lf 10134659209)) (node (lf 3557064724) (lf 1053941276368257076) (lf 3557064724) (lf 3557064724)) (node (lf 114912791199888) (lf 126451354222678) (lf 114912791199888) (lf 114912791199888)) (node (lf 3195149) (lf 7305703374689027883040) (lf 3195149) (lf 3195149))) (node (node (lf 4228128799) (lf 774704905331245084) (lf 4228128799) (lf 4228128799)) (node (lf 35738289045536) (lf 1035927977370370102) (lf 35738289045536) (lf 35738289045536)) (node (lf 50033282596890) (lf 7969669054559328321544) (lf 50033282596890) (lf 50033282596890)) (node (lf 3211609) (lf 936849889374634032) (lf 3211609) (lf 3211609)))))) (node (node (node (node (node (lf 548869) (lf 3318163) (lf 8781541988576371720240) (lf 548869)) (node (lf 4228112407) (lf 8486313007608072929308) (lf 4228112407) (lf 4228112407)) (node (lf 5033746499) (lf 1026922976333267002) (lf 5033746499) (lf 5033746499)) (node (lf 122060489244874) (lf 6493947543058389352456) (lf 122060489244874) (lf 122060489244874))) (node (node (lf 106507) (lf 981883684142137396) (lf 106507) (lf 106507)) (node (lf 10846928735012479320070) (lf 819749698234925100) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 127007486189767) (lf 125351037239360) (lf 127007486189767) (lf 127007486189767)) (node (lf 56631493189671) (lf 7010429357724455305228) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 9731940489) (lf 9060679744) (lf 9731940489) (lf 9731940489)) (node (lf 792728653582860428) (lf 837768494254080052) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 8634058124478159274122) (lf 112157702930508) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 62129454063665) (lf 891813891221798932) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 12416376969) (lf 125353654517846) (lf 12416376969) (lf 12416376969)) (node (lf 828761849185206420) (lf 8412553067204515938358) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 6107603027) (lf 1026940568519573594) (lf 6107603027) (lf 6107603027)) (node (lf 3211535) (lf 7305766425083811184672) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1335435) (lf 810733704162213916) (lf 936859785516154954) (lf 1335435)) (node (lf 53330676293649) (lf 85769960554524) (lf 53330676293649) (lf 53330676293649)) (node (lf 46734412128323) (lf 8043735281518988918842) (lf 46734412128323) (lf 46734412128323)) (node (lf 14967070879) (lf 7305658325498614562824) (lf 14967070879) (lf 14967070879))) (node (node (lf 86321394720901) (lf 900819990092513334) (lf 86321394720901) (lf 86321394720901)) (node (lf 12416589989) (lf 918828888426643500) (lf 12416589989) (lf 12416589989)) (node (lf 57729259986953) (lf 8486421118188385828936) (lf 57729259986953) (lf 57729259986953)) (node (lf 1108016365720617126) (lf 7453205258689818394636) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 10134659219) (lf 1035937874786959432) (lf 10134659219) (lf 10134659219)) (node (lf 11879702695) (lf 8633977045384704884788) (lf 11879702695) (lf 11879702695)) (node (lf 112713499443340) (lf 1035940072535146572) (lf 112713499443340) (lf 112713499443340)) (node (lf 1859763) (lf 7969741119849947774998) (lf 1859763) (lf 1859763))) (node (node (lf 972878685320429704) (lf 1053962168901124186) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 9076653869361651925158) (lf 8043681236124437119030) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 46734814781461) (lf 125352379449440) (lf 46734814781461) (lf 46734814781461)) (node (lf 3162395) (lf 8191147092427720228900) (lf 3162395) (lf 3162395)))) (node (node (node (lf 10000343173) (lf 85769960259595) (lf 7969885260326791331908) (lf 10000343173)) (node (lf 15235080355) (lf 981870487116922908) (lf 15235080355) (lf 15235080355)) (node (lf 125907571876035) (lf 102262635233338) (lf 125907571876035) (lf 125907571876035)) (node (lf 6913024067) (lf 882806691161735176) (lf 6913024067) (lf 6913024067))) (node (node (lf 253969) (lf 100064887242806) (lf 253969) (lf 253969)) (node (lf 58827831861283) (lf 94566053756972) (lf 58827831861283) (lf 58827831861283)) (node (lf 119311039013061) (lf 109958679674952) (lf 119311039013061) (lf 119311039013061)) (node (lf 60480320979018) (lf 792710507210866700) (lf 60480320979018) (lf 60480320979018))) (node (node (lf 10182981046450943836164) (lf 1026932874555457612) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 11216124826914795126800) (lf 8486457135990288580660) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 16040730831) (lf 1053958868151566420) (lf 16040730831) (lf 16040730831)) (node (lf 8121139288) (lf 6272613645666841002010) (lf 8121139288) (lf 8121139288))) (node (node (lf 120409073868947) (lf 9060679776) (lf 120409073868947) (lf 120409073868947)) (node (lf 32438948806682) (lf 954863183003811894) (lf 32438948806682) (lf 32438948806682)) (node (lf 52232641372183) (lf 5682227753418909384712) (lf 52232641372183) (lf 52232641372183)) (node (lf 3326247) (lf 101166210678822) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1237127) (lf 1026915282369413164) (lf 936859780147445834) (lf 1237127)) (node (lf 125906229436579) (lf 7822230229749414133804) (lf 125906229436579) (lf 125906229436579)) (node (lf 8412634141899923931268) (lf 109959216431168) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 57731139264549) (lf 7453376393276635529224) (lf 57731139264549) (lf 57731139264549))) (node (node (lf 1695879) (lf 102263910498362) (lf 1695879) (lf 1695879)) (node (lf 8633913990596238000266) (lf 6863008549512073887796) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 58829979607107) (lf 1026930674257133640) (lf 58829979607107) (lf 58829979607107)) (node (lf 62129856897103) (lf 6272586620770541846548) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 117110136348821) (lf 1026937269984591883) (lf 117110136348821) (lf 117110136348821)) (node (lf 12550856883) (lf 1026919677798645812) (lf 12550856883) (lf 12550856883)) (node (lf 62127843418129) (lf 119854821228630) (lf 62127843418129) (lf 62127843418129)) (node (lf 3227907) (lf 882790196339834906) (lf 3227907) (lf 3227907))) (node (node (lf 88521223397517) (lf 126453166309478) (lf 88521223397517) (lf 88521223397517)) (node (lf 11732412989545260630046) (lf 981884781841825846) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 66526426865737) (lf 7231790284410349322248) (lf 66526426865737) (lf 66526426865737)) (node (lf 3342661) (lf 8781442906086034505770) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 548899) (lf 3285391) (lf 8781623053369664536624) (lf 548899)) (node (lf 12819112095) (lf 7379517370382741323804) (lf 12819112095) (lf 12819112095)) (node (lf 13624713411) (lf 7822320309438543102010) (lf 13624713411) (lf 13624713411)) (node (lf 999919527894007962) (lf 7674539163777948139528) (lf 999919527894007962) (lf 999919527894007962))) (node (node (lf 1155211) (lf 1035926879670681652) (lf 1155211) (lf 1155211)) (node (lf 15503515811) (lf 94563771875372) (lf 15503515811) (lf 15503515811)) (node (lf 1035941177416278150) (lf 1035953265466703936) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 4353927054535982596134) (lf 6272586616372495335436) (lf 4353927054535982596134) (lf 4353927054535982596134))) (node (node (lf 10805715081) (lf 918844284475113544) (lf 10805715081) (lf 10805715081)) (node (lf 1433647) (lf 981883680853590068) (lf 1433647) (lf 1433647)) (node (lf 42336231399437) (lf 981896876469731404) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129386946608) (lf 882786897804951572) (lf 62129386946608) (lf 62129386946608))) (node (node (lf 14563942549) (lf 128652189450326) (lf 14563942549) (lf 14563942549)) (node (lf 30239992635415) (lf 918834384642506806) (lf 30239992635415) (lf 30239992635415)) (node (lf 5839151171) (lf 119854821277786) (lf 5839151171) (lf 5839151171)) (node (lf 3326223) (lf 7969885240535582031904) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1597603) (lf 918820095219302428) (lf 999913478834339920) (lf 1597603)) (node (lf 10805813393) (lf 8412616103305648078876) (lf 10805813393) (lf 10805813393)) (node (lf 55530505183301) (lf 954865383637680186) (lf 55530505183301) (lf 55530505183301)) (node (lf 53332689952801) (lf 6494019600652427411464) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 112710479126669) (lf 918834388870463542) (lf 112710479126669) (lf 112710479126669)) (node (lf 101166882275492) (lf 918828890037256236) (lf 101166882275492) (lf 101166882275492)) (node (lf 57730333745221) (lf 8043735289215570313288) (lf 57730333745221) (lf 57730333745221)) (node (lf 57731273498697) (lf 7969732107153134878732) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 10403111059) (lf 109960223391816) (lf 10403111059) (lf 10403111059)) (node (lf 12819226795) (lf 918833285802065972) (lf 12819226795) (lf 12819226795)) (node (lf 5436465223) (lf 116554675699796) (lf 5436465223) (lf 5436465223)) (node (lf 8121147495) (lf 7453277321781414592534) (lf 8121147495) (lf 8121147495))) (node (node (lf 50031738740763) (lf 119854821228555) (lf 50031738740763) (lf 50031738740763)) (node (lf 9076653868811560468630) (lf 8633977046484216512566) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 46734747664404) (lf 128650914381920) (lf 46734747664404) (lf 46734747664404)) (node (lf 3293467) (lf 891802893152731172) (lf 3293467) (lf 3293467)))) (node (node (node (lf 11074117765) (lf 819749699509993516) (lf 7969930296323065118788) (lf 11074117765)) (node (lf 1351717) (lf 1035913683048071196) (lf 1351717) (lf 1351717)) (node (lf 117111747322053) (lf 1035930176393625658) (lf 117111747322053) (lf 117111747322053)) (node (lf 15504023779) (lf 972878683709308936) (lf 15504023779) (lf 15504023779))) (node (node (lf 647215) (lf 102263910219834) (lf 647215) (lf 647215)) (node (lf 102816082665643) (lf 981879284820557868) (lf 102816082665643) (lf 102816082665643)) (node (lf 936859236700815496) (lf 8486484168583169130568) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 131407411962027) (lf 972878683977744396) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 14295408787) (lf 112159246712908) (lf 14295408787) (lf 14295408787)) (node (lf 1466419) (lf 981883680853770292) (lf 1466419) (lf 1466419)) (node (lf 14966972615) (lf 8634103163766457532500) (lf 14966972615) (lf 14966972615)) (node (lf 2023615) (lf 7453205266386399789082) (lf 2023615) (lf 2023615))) (node (node (lf 8043618171440365453450) (lf 125351842578443) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 102816351084699) (lf 954863184077553718) (lf 102816351084699) (lf 102816351084699)) (node (lf 3468384250458863616022) (lf 6493884492663606050824) (lf 3468384250458863616022) (lf 3468384250458863616022)) (node (lf 3260715) (lf 7969885243834116915238) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1188959098322862084) (lf 94567060668460) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 12148056197) (lf 810742498443296812) (lf 12148056197) (lf 12148056197)) (node (lf 1630279) (lf 116554675683392) (lf 1630279) (lf 1630279)) (node (lf 57181383442468) (lf 891787499989942280) (lf 57181383442468) (lf 57181383442468))) (node (node (lf 7600842271574581133446) (lf 9060401216) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 26941055131661) (lf 7822239241346715402292) (lf 26941055131661) (lf 26941055131661)) (node (lf 129206509478091) (lf 1053952271484534856) (lf 129206509478091) (lf 129206509478091)) (node (lf 13503521126143398363182) (lf 7453178241490100633620) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 47832446984211) (lf 1053958870366240852) (lf 47832446984211) (lf 47832446984211)) (node (lf 12550824083) (lf 98964100350004) (lf 12550824083) (lf 12550824083)) (node (lf 101553901283135817486237712) (lf 7516979286) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3326211) (lf 828752502127362080) (lf 3326211) (lf 3326211))) (node (node (lf 87971467575444) (lf 128650914381835) (lf 87971467575444) (lf 87971467575444)) (node (lf 12819292335) (lf 1053942375477149750) (lf 12819292335) (lf 12819292335)) (node (lf 14564360392) (lf 666607518621007880) (lf 14564360392) (lf 14564360392)) (node (lf 3293511) (lf 7453340383171314171946) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1204357) (lf 3219847) (lf 891820490707484740) (lf 1204357)) (node (lf 14966579355) (lf 819740900531290140) (lf 14966579355) (lf 14966579355)) (node (lf 14161600707) (lf 8412616119798322495546) (lf 14161600707) (lf 14161600707)) (node (lf 53332690034719) (lf 7674566185375712411656) (lf 53332690034719) (lf 53332690034719))) (node (node (lf 1155085) (lf 98964099989511) (lf 1155085) (lf 1155085)) (node (lf 127005875298467) (lf 900814489246040108) (lf 127005875298467) (lf 127005875298467)) (node (lf 48933166964805) (lf 126451891093568) (lf 48933166964805) (lf 48933166964805)) (node (lf 135805726941383) (lf 7305604284502109274124) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 14027071633) (lf 954873081494143048) (lf 14027071633) (lf 14027071633)) (node (lf 7449485359) (lf 98963563216948) (lf 7449485359) (lf 7449485359)) (node (lf 42336164282380) (lf 1053954470105055308) (lf 42336164282380) (lf 42336164282380)) (node (lf 811091) (lf 936830093333495828) (lf 811091) (lf 811091))) (node (node (lf 12416458889) (lf 8053768199) (lf 12416458889) (lf 12416458889)) (node (lf 531454995955236886) (lf 100062001102902) (lf 531454995955236886) (lf 531454995955236886)) (node (lf 14698586323) (lf 1026940569861783642) (lf 14698586323) (lf 14698586323)) (node (lf 3277077) (lf 828755800930730020) (lf 3277077) (lf 3277077)))) (node (node (node (lf 2483101701) (lf 981870490002604060) (lf 118759604682840) (lf 2483101701)) (node (lf 2885984291) (lf 954848888681562140) (lf 2885984291) (lf 2885984291)) (node (lf 55531042086981) (lf 102262098280506) (lf 55531042086981) (lf 55531042086981)) (node (lf 53332622835744) (lf 7453250292487068925960) (lf 53332622835744) (lf 53332622835744))) (node (node (lf 112711552835717) (lf 100064618610742) (lf 112711552835717) (lf 112711552835717)) (node (lf 101166882259080) (lf 8486457131592242069548) (lf 101166882259080) (lf 101166882259080)) (node (lf 48933703852041) (lf 8634031099575349706824) (lf 48933703852041) (lf 48933703852041)) (node (lf 66528037642341) (lf 828755799320117260) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 7748434236364146507923) (lf 109960223457352) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16040583343) (lf 8486421107193269551156) (lf 16040583343) (lf 16040583343)) (node (lf 6375989323) (lf 116555749441620) (lf 6375989323) (lf 6375989323)) (node (lf 7986798647) (lf 909828289865531414) (lf 7986798647) (lf 7986798647))) (node (node (lf 85232590957989897410068490) (lf 125351037239307) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1515701) (lf 918834385313693750) (lf 1515701) (lf 1515701)) (node (lf 119311307415701) (lf 1035953266674679908) (lf 119311307415701) (lf 119311307415701)) (node (lf 3195173) (lf 7453277330577507614758) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13221798021) (lf 954857684640038919) (lf 7674755370644922777670) (lf 13221798021)) (node (lf 55528894341157) (lf 1026906484464451612) (lf 55528894341157) (lf 55528894341157)) (node (lf 117111478853765) (lf 918844280247222336) (lf 117111478853765) (lf 117111478853765)) (node (lf 15772475619) (lf 7305766411889671651336) (lf 15772475619) (lf 15772475619))) (node (node (lf 1302673) (lf 1026922978950807610) (lf 1302673) (lf 1302673)) (node (lf 129205167038635) (lf 94565516967980) (lf 129205167038635) (lf 129205167038635)) (node (lf 1663051) (lf 1026930672914923592) (lf 1663051) (lf 1663051)) (node (lf 130857656139946) (lf 7674737324360576057356) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 10537312389) (lf 116557561380948) (lf 10537312389) (lf 10537312389)) (node (lf 3557187603) (lf 1053941275965440052) (lf 3557187603) (lf 3557187603)) (node (lf 1712209) (lf 1035944470044786772) (lf 1712209) (lf 1712209)) (node (lf 16577847519) (lf 7674638252865355120666) (lf 16577847519) (lf 16577847519))) (node (node (lf 18143888236557) (lf 125352379449355) (lf 18143888236557) (lf 18143888236557)) (node (lf 102816283967642) (lf 1026920777310191670) (lf 102816283967642) (lf 102816283967642)) (node (lf 53332287348821) (lf 7453115184498247565320) (lf 53332287348821) (lf 53332287348821)) (node (lf 3244337) (lf 936839988938145830) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1188989885118226438) (lf 837768496066019380) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 125906229502117) (lf 7822239236948668891180) (lf 125906229502117) (lf 125906229502117)) (node (lf 56630687899719) (lf 6443155520) (lf 56630687899719) (lf 56630687899719)) (node (lf 15369781444) (lf 8191291192222633558024) (lf 15369781444) (lf 15369781444))) (node (node (lf 3288473613) (lf 9328918592) (lf 3288473613) (lf 3288473613)) (node (lf 26391299309580) (lf 8412535051706494795828) (lf 26391299309580) (lf 26391299309580)) (node (lf 120410416439491) (lf 954875277631717452) (lf 120410416439491) (lf 120410416439491)) (node (lf 16040943823) (lf 7010483405318030360596) (lf 16040943823) (lf 16040943823))) (node (node (lf 12282159251) (lf 116557293224020) (lf 12282159251) (lf 12282159251)) (node (lf 3557179428) (lf 8634112153373526245428) (lf 3557179428) (lf 3557179428)) (node (lf 114912791199944) (lf 125351842578518) (lf 114912791199944) (lf 114912791199944)) (node (lf 3260681) (lf 7674593220167616217120) (lf 3260681) (lf 3260681))) (node (node (lf 1302559) (lf 9329115248) (lf 1302559) (lf 1302559)) (node (lf 4362584112) (lf 1026920778115612726) (lf 4362584112) (lf 4362584112)) (node (lf 51683154083914) (lf 7231799291609604079624) (lf 51683154083914) (lf 51683154083914)) (node (lf 3244363) (lf 972870984980430890) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1204359) (lf 9060614155) (lf 909835988728627270) (lf 1204359)) (node (lf 35736342749213) (lf 819740901605031964) (lf 35736342749213) (lf 35736342749213)) (node (lf 8338874188302428700867) (lf 900822188109135930) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 12913153249393756454942) (lf 7305649318299359805448) (lf 12913153249393756454942) (lf 12913153249393756454942))) (node (node (lf 80999653353768227677749252) (lf 837769590141796363) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11208532105) (lf 8486403088396713525292) (lf 11208532105) (lf 11208532105)) (node (lf 57729796874311) (lf 918844280918343752) (lf 57729796874311) (lf 57729796874311)) (node (lf 1108016365720846534) (lf 6493974566855176880140) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 1812111379) (lf 109957605818375) (lf 1812111379) (lf 1812111379)) (node (lf 4228243495) (lf 900818887292551220) (lf 4228243495) (lf 4228243495)) (node (lf 114912724033677) (lf 1026932872743518284) (lf 114912724033677) (lf 114912724033677)) (node (lf 2023651) (lf 720658410730946582) (lf 2023651) (lf 2023651))) (node (node (lf 828750302433935496) (lf 119856096346202) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 105015642841239) (lf 100063611715638) (lf 105015642841239) (lf 105015642841239)) (node (lf 14698569875) (lf 119854821408858) (lf 14698569875) (lf 14698569875)) (node (lf 3227927) (lf 765702103586127908) (lf 3227927) (lf 3227927)))) (node (node (node (lf 2483200005) (lf 1053928084040663068) (lf 7453376422963449479230) (lf 2483200005)) (node (lf 12013838499) (lf 85768350122012) (lf 12013838499) (lf 12013838499)) (node (lf 97926681079912863791333380) (lf 981886981401952314) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6913040483) (lf 7305703361494888349704) (lf 6913040483) (lf 6913040483))) (node (node (lf 7527046280383705464964) (lf 100063074762763) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 32438613270563) (lf 94564443144236) (lf 32438613270563) (lf 32438613270563)) (node (lf 3837319128084159971336) (lf 109957605933128) (lf 3837319128084159971336) (lf 3837319128084159971336)) (node (lf 13282196222757368004680) (lf 765688909446594572) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 29139004465157) (lf 112159246434380) (lf 29139004465157) (lf 29139004465157)) (node (lf 35737416605713) (lf 954862082821095476) (lf 35737416605713) (lf 35737416605713)) (node (lf 7449862223) (lf 981901274516242516) (lf 7449862223) (lf 7449862223)) (node (lf 16577781943) (lf 7674737329858134196246) (lf 16577781943) (lf 16577781943))) (node (node (lf 102814874558611) (lf 128651921014880) (lf 102814874558611) (lf 102814874558611)) (node (lf 32439015923739) (lf 918834387058524214) (lf 32439015923739) (lf 32439015923739)) (node (lf 117112082825364) (lf 1053968764695822438) (lf 117112082825364) (lf 117112082825364)) (node (lf 3211559) (lf 891813892429758502) (lf 3211559) (lf 3211559)))) (node (node (node (lf 188423) (lf 981879286095626284) (lf 8191327255104513048646) (lf 188423)) (node (lf 12148056227) (lf 1053928082765594652) (lf 12148056227) (lf 12148056227)) (node (lf 125907840311429) (lf 109957605818432) (lf 125907840311429) (lf 125907840311429)) (node (lf 15772442787) (lf 7305793433487435923464) (lf 15772442787) (lf 15772442787))) (node (node (lf 1433739) (lf 102263910432826) (lf 1433739) (lf 1433739)) (node (lf 129205167022243) (lf 1035922479812231212) (lf 129205167022243) (lf 129205167022243)) (node (lf 58829040083011) (lf 109959216627784) (lf 58829040083011) (lf 58829040083011)) (node (lf 1957999) (lf 936825695286984716) (lf 1957999) (lf 1957999))) (node (node (lf 14295408773) (lf 116554675683339) (lf 14295408773) (lf 14295408773)) (node (lf 12282405043) (lf 8412697181293080428596) (lf 12282405043) (lf 12282405043)) (node (lf 53331750395977) (lf 119853210615894) (lf 53331750395977) (lf 53331750395977)) (node (lf 135255903944894) (lf 101165405372442) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 17594132414476) (lf 126453166243942) (lf 17594132414476) (lf 17594132414476)) (node (lf 35738356244527) (lf 100063611895862) (lf 35738356244527) (lf 35738356244527)) (node (lf 66526963769431) (lf 8781280757807751200776) (lf 66526963769431) (lf 66526963769431)) (node (lf 3277119) (lf 7305703380186586021930) (lf 3277119) (lf 3277119)))) (node (node (node (lf 13490069641) (lf 900818890849321012) (lf 13490069641) (lf 13490069641)) (node (lf 1368103) (lf 8412535047308448284716) (lf 1368103) (lf 1368103)) (node (lf 98531217785703672605851654) (lf 119853210615872) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15369535652) (lf 1071931485487693832) (lf 15369535652) (lf 15369535652))) (node (node (lf 5435957257) (lf 128652189450304) (lf 5435957257) (lf 5435957257)) (node (lf 97318390292621) (lf 819754096281436212) (lf 97318390292621) (lf 97318390292621)) (node (lf 8043708269824413548682) (lf 112156629188684) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1076488969238724782) (lf 6494019607249497178132) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 14563860629) (lf 119856096297046) (lf 14563860629) (lf 14563860629)) (node (lf 101716973740181) (lf 1053941276905127988) (lf 101716973740181) (lf 101716973740181)) (node (lf 114912791167120) (lf 126451891093590) (lf 114912791167120) (lf 114912791167120)) (node (lf 3244301) (lf 882806692772347936) (lf 3244301) (lf 3244301))) (node (node (lf 6375612447) (lf 774704905868115996) (lf 6375612447) (lf 6375612447)) (node (lf 4362469408) (lf 1035927977907241014) (lf 4362469408) (lf 4362469408)) (node (lf 122610245066955) (lf 675614717875765256) (lf 122610245066955) (lf 122610245066955)) (node (lf 3227993) (lf 972878686393663536) (lf 3227993) (lf 3227993)))))) (node (node (node (node (node (lf 286731) (lf 3228009) (lf 8781560002974881234992) (lf 286731)) (node (lf 6375596055) (lf 810733702350274588) (lf 6375596055) (lf 6375596055)) (node (lf 5570650179) (lf 1035930175722225722) (lf 5570650179) (lf 5570650179)) (node (lf 122060489244826) (lf 828747002958528520) (lf 122060489244826) (lf 122060489244826))) (node (node (lf 221195) (lf 98965375418420) (lf 221195) (lf 221195)) (node (lf 10847144907794593103878) (lf 837764094462738476) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 927851487757353094) (lf 128649974775872) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 65428391780423) (lf 7305577262904345001996) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 10805715085) (lf 8053587979) (lf 10805715085) (lf 10805715085)) (node (lf 96768634470540) (lf 837768494790950964) (lf 96768634470540) (lf 96768634470540)) (node (lf 1679437) (lf 112158239801420) (lf 1679437) (lf 1679437)) (node (lf 62129789796432) (lf 936849887495585812) (lf 62129789796432) (lf 62129789796432))) (node (node (lf 14563860617) (lf 126452897726550) (lf 14563860617) (lf 14563860617)) (node (lf 99517749035156) (lf 837769593765707830) (lf 99517749035156) (lf 99517749035156)) (node (lf 5704933443) (lf 1035947767908532314) (lf 5704933443) (lf 5704933443)) (node (lf 3244303) (lf 7305793446681575456800) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1597579) (lf 85771235622940) (lf 972888582535184458) (lf 1597579)) (node (lf 10625612834976808796176) (lf 900805693153017884) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 55530505150531) (lf 954865382027067450) (lf 55530505150531) (lf 55530505150531)) (node (lf 122610177917086) (lf 7674593206973476683784) (lf 122610177917086) (lf 122610177917086))) (node (node (lf 95117487743109) (lf 900819985864507403) (lf 95117487743109) (lf 95117487743109)) (node (lf 11879620745) (lf 8412634126500250615852) (lf 11879620745) (lf 11879620745)) (node (lf 48933703852101) (lf 918844282663174216) (lf 48933703852101) (lf 48933703852101)) (node (lf 9076870067985174806694) (lf 7010501415318493364236) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 10403094675) (lf 1053952273028038728) (lf 10403094675) (lf 10403094675)) (node (lf 12819243183) (lf 900818889037381684) (lf 12819243183) (lf 12819243183)) (node (lf 114362968211596) (lf 1053954471044661324) (lf 114362968211596) (lf 114362968211596)) (node (lf 1728691) (lf 747680008495218710) (lf 1728691) (lf 1728691))) (node (node (lf 972878685320413320) (lf 119856096477274) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 9076653869361651925142) (lf 900819987475267638) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 48933972254741) (lf 126451354222688) (lf 48933972254741) (lf 48933972254741)) (node (lf 3195163) (lf 792723701350400036) (lf 3195163) (lf 3195163)))) (node (node (node (lf 11074084997) (lf 85771236081692) (lf 8191246189211708604484) (lf 11074084997)) (node (lf 12013887651) (lf 981870488190664732) (lf 12013887651) (lf 12013887651)) (node (lf 117111747289283) (lf 8486529196882861523002) (lf 117111747289283) (lf 117111747289283)) (node (lf 6913024035) (lf 891813890416492552) (lf 6913024035) (lf 6913024035))) (node (node (lf 385041) (lf 102263910039610) (lf 385041) (lf 385041)) (node (lf 90067113590792198824411146) (lf 981879283209945132) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 114912455598217) (lf 109959216545864) (lf 114912455598217) (lf 114912455598217)) (node (lf 60480320978986) (lf 8781442889593360089100) (lf 60480320978986) (lf 60480320978986))) (node (node (lf 10182981059645083369476) (lf 1053954472319729740) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 11879702701) (lf 8634031088580233429044) (lf 11879702701) (lf 11879702701)) (node (lf 13893198023) (lf 116555749523540) (lf 13893198023) (lf 13893198023)) (node (lf 8121024600) (lf 828750302701420570) (lf 8121024600) (lf 8121024600))) (node (node (lf 6862900449933387776138) (lf 8053850123) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 105015911276715) (lf 8412670160794827784246) (lf 105015911276715) (lf 105015911276715)) (node (lf 65427317907479) (lf 6051162634893771505672) (lf 65427317907479) (lf 65427317907479)) (node (lf 3162411) (lf 7305766428382346068006) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1368199) (lf 1035922481624170540) (lf 972891875701358672) (lf 1368199)) (node (lf 12148121765) (lf 810742496698466348) (lf 12148121765) (lf 12148121765)) (node (lf 8412670170696942895236) (lf 112156629106752) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 55531981545509) (lf 7674737322161552801800) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 1433759) (lf 109960491499584) (lf 1433759) (lf 1433759)) (node (lf 8633913991695749628042) (lf 819754092523339828) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 99739700883462732043010058) (lf 8634112164368642523208) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 62129856897071) (lf 828747003763834900) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 117110136283269) (lf 1026937272601968724) (lf 117110136283269) (lf 117110136283269)) (node (lf 12282388643) (lf 1035926877187604532) (lf 12282388643) (lf 12282388643)) (node (lf 62128917192777) (lf 125351037239382) (lf 62128917192777) (lf 62128917192777)) (node (lf 3260675) (lf 7674737332057157451802) (lf 3260675) (lf 3260675))) (node (node (lf 86322065875085) (lf 128652189499498) (lf 86322065875085) (lf 86322065875085)) (node (lf 12819325111) (lf 981884782378696758) (lf 12819325111) (lf 12819325111)) (node (lf 66526963769417) (lf 7305577260705321746440) (lf 66526963769417) (lf 66526963769417)) (node (lf 3162439) (lf 891813892698193962) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342703) (lf 891817192172601406) (lf 77978150488493595035746308)) (node (lf 14966595743) (lf 7822239228152575868956) (lf 14966595743) (lf 14966595743)) (node (lf 14161584323) (lf 900822185827434554) (lf 14161584323) (lf 14161584323)) (node (lf 1826911) (lf 6125039683181291503624) (lf 1826911) (lf 1826911))) (node (node (lf 1269899) (lf 1053941278180196404) (lf 1269899) (lf 1269899)) (node (lf 12282355879) (lf 94564442964012) (lf 12282355879) (lf 12282355879)) (node (lf 1035941177349128326) (lf 125351842578496) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 4353900032388126785574) (lf 6493947545257412608012) (lf 4353900032388126785574) (lf 4353900032388126785574))) (node (node (lf 11879456905) (lf 954873077803057159) (lf 11879456905) (lf 11879456905)) (node (lf 3288719403) (lf 98962489475124) (lf 3288719403) (lf 3288719403)) (node (lf 44535388872717) (lf 981896877006602316) (lf 44535388872717) (lf 44535388872717)) (node (lf 974947) (lf 7674737328758622568468) (lf 974947) (lf 974947))) (node (node (lf 12416360585) (lf 9060614230) (lf 12416360585) (lf 12416360585)) (node (lf 34638307581975) (lf 954863182198341686) (lf 34638307581975) (lf 34638307581975)) (node (lf 5839151123) (lf 8486529214475047567450) (lf 5839151123) (lf 5839151123)) (node (lf 3178773) (lf 891800694129475616) (lf 3178773) (lf 3178773)))) (node (node (node (lf 7158066364012550996100) (lf 954848892238331932) (lf 114361558171728) (lf 7158066364012550996100)) (node (lf 88521290514576) (lf 900805694897848348) (lf 88521290514576) (lf 88521290514576)) (node (lf 42336097181701) (lf 102261024538682) (lf 42336097181701) (lf 42336097181701)) (node (lf 53332287299617) (lf 828755799051681800) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 112711552868493) (lf 100064618528822) (lf 112711552868493) (lf 112711552868493)) (node (lf 96768164659336) (lf 954857684774584364) (lf 96768164659336) (lf 96768164659336)) (node (lf 48933166948361) (lf 954873078608461896) (lf 48933166948361) (lf 48933166948361)) (node (lf 66528037642343) (lf 738667311682322444) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 14161207443) (lf 109958679560203) (lf 14161207443) (lf 14161207443)) (node (lf 16040452267) (lf 8043699249423435006004) (lf 16040452267) (lf 16040452267)) (node (lf 6376005711) (lf 1026937269984608340) (lf 6376005711) (lf 6376005711)) (node (lf 8121147479) (lf 8781442895090918227990) (lf 8121147479) (lf 8121147479))) (node (node (lf 50031738707987) (lf 119856096542810) (lf 50031738707987) (lf 50031738707987)) (node (lf 12416639157) (lf 900819988549009462) (lf 12416639157) (lf 12416639157)) (node (lf 48384216432660) (lf 8053981280) (lf 48384216432660) (lf 48384216432660)) (node (lf 3178785) (lf 936838889426518052) (lf 3178785) (lf 3178785)))) (node (node (node (lf 13221601413) (lf 94567328645164) (lf 936856481612562500) (lf 13221601413)) (node (lf 29140078338083) (lf 85769423945756) (lf 29140078338083) (lf 29140078338083)) (node (lf 125907840344261) (lf 1035930176930496570) (lf 125907840344261) (lf 125907840344261)) (node (lf 15772459235) (lf 999900281473581064) (lf 15772459235) (lf 15772459235))) (node (node (lf 81605370723245044590002182) (lf 981886982677020730) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 129204361732267) (lf 1026915279752134700) (lf 129204361732267) (lf 129204361732267)) (node (lf 972888033719779464) (lf 8634058121173113978952) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 131407411765419) (lf 101164465848332) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 99516339626131) (lf 112158239719435) (lf 99516339626131) (lf 99516339626131)) (node (lf 3691421747) (lf 98962489655348) (lf 3691421747) (lf 3691421747)) (node (lf 16040714439) (lf 1026937270790029396) (lf 16040714439) (lf 16040714439)) (node (lf 1958111) (lf 7010510430214329516058) (lf 1958111) (lf 1958111))) (node (node (lf 8043618172539877081226) (lf 125353654616164) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 104466155454634) (lf 954863184614424630) (lf 104466155454634) (lf 104466155454634)) (node (lf 4353854988144777773078) (lf 828739306377019400) (lf 4353854988144777773078) (lf 4353854988144777773078)) (node (lf 3309867) (lf 891803992664358950) (lf 3309867) (lf 3309867)))) (node (node (node (lf 9740205138888510980100) (lf 94566053412875) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 15369412773) (lf 810742498980167724) (lf 15369412773) (lf 15369412773)) (node (lf 47833655337027) (lf 1026937269984591936) (lf 47833655337027) (lf 47833655337027)) (node (lf 55531914428452) (lf 8781541966586139164680) (lf 55531914428452) (lf 55531914428452))) (node (node (lf 1187857) (lf 5771886603) (lf 1187857) (lf 1187857)) (node (lf 24741897609229) (lf 819754093999734836) (lf 24741897609229) (lf 24741897609229)) (node (lf 120410282221763) (lf 1053952272021405768) (lf 120410282221763) (lf 120410282221763)) (node (lf 16040943847) (lf 8781343814799604269076) (lf 16040943847) (lf 16040943847))) (node (node (lf 10256632915856606773254) (lf 116557293158484) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 6863008549520194945170) (lf 8486529193584326639668) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 101553901350691461298454544) (lf 8053850198) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3178761) (lf 7305649331493499338784) (lf 3178761) (lf 3178761))) (node (node (lf 87971467575436) (lf 128652189565034) (lf 87971467575436) (lf 87971467575436)) (node (lf 12819292319) (lf 100063075106870) (lf 12819292319) (lf 12819292319)) (node (lf 1794139) (lf 5903633718300100444168) (lf 1794139) (lf 1794139)) (node (lf 3342663) (lf 7453376411968333201450) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1335429) (lf 85771235328007) (lf 936856486981271620) (lf 1335429)) (node (lf 12819095703) (lf 8412535038512355262492) (lf 12819095703) (lf 12819095703)) (node (lf 15235342531) (lf 8486403096093294919738) (lf 15235342531) (lf 15235342531)) (node (lf 53332690001999) (lf 720650714149552136) (lf 53332690001999) (lf 53332690001999))) (node (node (lf 42334217707533) (lf 98965107179572) (lf 42334217707533) (lf 42334217707533)) (node (lf 8486322024707295297670) (lf 8043681230626878980140) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729259987013) (lf 128650914381888) (lf 57729259987013) (lf 57729259987013)) (node (lf 135805726941351) (lf 7453178237092054122508) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 14027202705) (lf 109960223178824) (lf 14027202705) (lf 14027202705)) (node (lf 3154468903) (lf 98964100087860) (lf 3154468903) (lf 3154468903)) (node (lf 43985633050636) (lf 112157703012428) (lf 43985633050636) (lf 43985633050636)) (node (lf 811059) (lf 6125039690877872898070) (lf 811059) (lf 811059))) (node (node (lf 14563942537) (lf 9060679766) (lf 14563942537) (lf 14563942537)) (node (lf 105015777091763) (lf 1026920777310011446) (lf 105015777091763) (lf 105015777091763)) (node (lf 14295916739) (lf 1035947768579670106) (lf 14295916739) (lf 14295916739)) (node (lf 3293461) (lf 7010528450110397169700) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1409392645) (lf 85770967449628) (lf 1071975470918910040) (lf 1409392645)) (node (lf 2886000675) (lf 954848889352650780) (lf 2886000675) (lf 2886000675)) (node (lf 46734412128261) (lf 102262635151418) (lf 46734412128261) (lf 46734412128261)) (node (lf 436900846807679008) (lf 7674611221371986198536) (lf 436900846807679008) (lf 436900846807679008))) (node (node (lf 112711552966797) (lf 1026920777309929483) (lf 112711552966797) (lf 112711552966797)) (node (lf 1400875) (lf 954857686519414828) (lf 1400875) (lf 1400875)) (node (lf 57729796874249) (lf 954873079682203720) (lf 57729796874249) (lf 57729796874249)) (node (lf 62129454227529) (lf 7010528436916257636364) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1220629) (lf 109959216431115) (lf 1220629) (lf 1220629)) (node (lf 8781505959783715651750) (lf 8633995059783214399540) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 7449731147) (lf 116556286312532) (lf 7449731147) (lf 7449731147)) (node (lf 7986667575) (lf 936849887629803542) (lf 7986667575) (lf 7986667575))) (node (node (lf 87421711769747) (lf 125353654517856) (lf 87421711769747) (lf 87421711769747)) (node (lf 1531963) (lf 918834385984782390) (lf 1531963) (lf 1531963)) (node (lf 118761551708356) (lf 1053967664647323748) (lf 118761551708356) (lf 118761551708356)) (node (lf 3227941) (lf 7674638259462424887334) (lf 3227941) (lf 3227941)))) (node (node (node (lf 7231862348606289805445) (lf 954857684640038923) (lf 909835983359918150) (lf 7231862348606289805445)) (node (lf 55528894275589) (lf 1026906485001322524) (lf 55528894275589) (lf 55528894275589)) (node (lf 125907571875973) (lf 954873077803057216) (lf 125907571875973) (lf 125907571875973)) (node (lf 15504007363) (lf 7453340364479616499720) (lf 15504007363) (lf 15504007363))) (node (node (lf 1433745) (lf 1035930178205564986) (lf 1433745) (lf 1433745)) (node (lf 102816082649251) (lf 94566053838892) (lf 102816082649251) (lf 102816082649251)) (node (lf 50033081294923) (lf 1035937872303882312) (lf 50033081294923) (lf 50033081294923)) (node (lf 130857655943338) (lf 891789699013197836) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 12147990677) (lf 981901276328181844) (lf 12147990677) (lf 12147990677)) (node (lf 3959873587) (lf 98963563397172) (lf 3959873587) (lf 3959873587)) (node (lf 53331750412361) (lf 1035944470581657684) (lf 53331750412361) (lf 53331750412361)) (node (lf 16577847487) (lf 8781442897289941483546) (lf 16577847487) (lf 16577847487))) (node (node (lf 15944730714125) (lf 125353654681700) (lf 15944730714125) (lf 15944730714125)) (node (lf 855786745484361882) (lf 1035927976699150390) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 48934106603593) (lf 7674476113383164837896) (lf 48934106603593) (lf 48934106603593)) (node (lf 3309873) (lf 972868785957175334) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1122437) (lf 98960341893131) (lf 1122437) (lf 1122437)) (node (lf 125905692565637) (lf 819749695953223724) (lf 125905692565637) (lf 125905692565637)) (node (lf 56630687883331) (lf 125351037157440) (lf 56630687883331) (lf 56630687883331)) (node (lf 15369781412) (lf 936823496263729160) (lf 15369781412) (lf 15369781412))) (node (node (lf 5435957261) (lf 125351036977163) (lf 5435957261) (lf 5435957261)) (node (lf 24741830492172) (lf 8486322028001467220020) (lf 24741830492172) (lf 24741830492172)) (node (lf 129206509461699) (lf 8486457149184428113996) (lf 129206509461699) (lf 129206509461699)) (node (lf 16040943791) (lf 7305631310497920057364) (lf 16040943791) (lf 16040943791))) (node (node (lf 12282224791) (lf 116556286296075) (lf 12282224791) (lf 12282224791)) (node (lf 3557179412) (lf 1035926877858742324) (lf 3557179412) (lf 3557179412)) (node (lf 941365585509941392) (lf 125352379449430) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3293449) (lf 8191102054232423186464) (lf 3293449) (lf 3293449))) (node (node (lf 2214846491) (lf 6715389547731715719196) (lf 2214846491) (lf 2214846491)) (node (lf 4362584096) (lf 1026920778652483638) (lf 4362584096) (lf 4362584096)) (node (lf 51683154083866) (lf 7305586267904576503816) (lf 51683154083866) (lf 51683154083866)) (node (lf 3342667) (lf 891813893100847152) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 1335431) (lf 9329115143) (lf 936857586492899398) (lf 1335431)) (node (lf 53330676293663) (lf 819740902141902876) (lf 53330676293663) (lf 53330676293663)) (node (lf 1613893) (lf 918836586081779770) (lf 1613893) (lf 1613893)) (node (lf 12913153249393488019486) (lf 7674584199774221926408) (lf 12913153249393488019486) (lf 12913153249393488019486))) (node (node (lf 81000833945388945089052676) (lf 100059853537291) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12416589991) (lf 900814490990870572) (lf 12416589991) (lf 12416589991)) (node (lf 44535120453641) (lf 8043699260418551283784) (lf 44535120453641) (lf 44535120453641)) (node (lf 1108016365720846502) (lf 828750301761896460) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 5570207763) (lf 109960223260744) (lf 5570207763) (lf 5570207763)) (node (lf 7449468967) (lf 8043681235024925491252) (lf 7449468967) (lf 7449468967)) (node (lf 114362968260804) (lf 1026932873280389196) (lf 114362968260804) (lf 114362968260804)) (node (lf 2023635) (lf 8781370837496880168982) (lf 2023635) (lf 2023635))) (node (node (lf 972865490509791368) (lf 1026940568519524359) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 100617327796375) (lf 7527172402059630149686) (lf 100617327796375) (lf 100617327796375)) (node (lf 981901281160872082) (lf 1035953265466703968) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3277079) (lf 7010555471708161441828) (lf 3277079) (lf 3277079)))) (node (node (node (lf 4630683653) (lf 85771236016156) (lf 7674737351848366751806) (lf 4630683653)) (node (lf 15235063971) (lf 1026906483659030556) (lf 15235063971) (lf 15235063971)) (node (lf 97926681115941660810297348) (lf 1026922976333529146) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7181475939) (lf 7674638242969750470664) (lf 7181475939) (lf 7181475939))) (node (node (lf 7527046286980976582794) (lf 100064887177270) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 58826892337187) (lf 1026915279752052780) (lf 58826892337187) (lf 58826892337187)) (node (lf 114912455614661) (lf 1026930672914841672) (lf 114912455614661) (lf 114912455614661)) (node (lf 13282196226605860044872) (lf 7010555458514021908492) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 46732801187861) (lf 112159514869836) (lf 46732801187861) (lf 46732801187861)) (node (lf 62126769446957) (lf 8043735278220454035508) (lf 62126769446957) (lf 62126769446957)) (node (lf 14027448523) (lf 981901275053113428) (lf 14027448523) (lf 14027448523)) (node (lf 66528440295513) (lf 891795196571336726) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 120407060603027) (lf 9060614240) (lf 120407060603027) (lf 120407060603027)) (node (lf 34088820293674) (lf 918834387595395126) (lf 34088820293674) (lf 34088820293674)) (node (lf 118761551593620) (lf 126451891175526) (lf 118761551593620) (lf 118761551593620)) (node (lf 3227943) (lf 909828290939273254) (lf 3227943) (lf 3227943)))) (node (node (node (lf 319495) (lf 94564442800135) (lf 972886378143219782) (lf 319495)) (node (lf 15369281699) (lf 85769960947740) (lf 15369281699) (lf 15369281699)) (node (lf 125908377182341) (lf 1026930672914726976) (lf 125908377182341) (lf 125908377182341)) (node (lf 8634112179769926238370) (lf 7674728314962298044424) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 1695883) (lf 102262634921991) (lf 1695883) (lf 1695883)) (node (lf 6862972516324592599178) (lf 1035922480349102124) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 58829979623499) (lf 8486529204579442917448) (lf 58829979623499) (lf 58829979623499)) (node (lf 62129856929895) (lf 8781587004781436207116) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 14295670933) (lf 116557561462868) (lf 14295670933) (lf 14295670933)) (node (lf 12550840499) (lf 8486484157588052852788) (lf 12550840499) (lf 12550840499)) (node (lf 62127843418185) (lf 1026940568519524438) (lf 62127843418185) (lf 62127843418185)) (node (lf 3162371) (lf 7305766421785276301338) (lf 3162371) (lf 3162371))) (node (node (lf 15944663597068) (lf 126451891093511) (lf 15944663597068) (lf 15944663597068)) (node (lf 35738356244511) (lf 981884780768084022) (lf 35738356244511) (lf 35738356244511)) (node (lf 66526426882121) (lf 5534689829625983565832) (lf 66526426882121) (lf 66526426882121)) (node (lf 3350935) (lf 7453277332776530870314) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13490069641) (lf 918833289358835764) (lf 13490069641) (lf 13490069641)) (node (lf 30239724199971) (lf 8486322023603420708908) (lf 30239724199971) (lf 30239724199971)) (node (lf 98531217821735768226848774) (lf 1026940568519524416) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1892455) (lf 6272559594774731063308) (lf 1892455) (lf 1892455))) (node (node (lf 3288604689) (lf 7516717067) (lf 3288604689) (lf 3288604689)) (node (lf 95119232770189) (lf 837768492509249588) (lf 95119232770189) (lf 95119232770189)) (node (lf 8634004080183119200394) (lf 1026932871938097228) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 62129856913489) (lf 828759098391920660) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10805764233) (lf 9060483158) (lf 10805764233) (lf 10805764233)) (node (lf 99517816152213) (lf 98964100481076) (lf 99517816152213) (lf 99517816152213)) (node (lf 114912656949392) (lf 128650377510998) (lf 114912656949392) (lf 114912656949392)) (node (lf 3260685) (lf 891813892027105312) (lf 3260685) (lf 3260685))) (node (node (lf 2080595991) (lf 6715425576528734748700) (lf 2080595991) (lf 2080595991)) (node (lf 1597507) (lf 1053942375879884854) (lf 1597507) (lf 1597507)) (node (lf 122610245066907) (lf 6051225685288554807304) (lf 122610245066907) (lf 122610245066907)) (node (lf 3162463) (lf 7305766433879904206896) (lf 3162463) (lf 3162463)))))))
set_option maxRecDepth 524288 in
private def p38759 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb220d9c087036506d604381b488fb018423e409d810a027223dc06108f51206030848088ff018423f417180ba05c20b7c05d02dd139e04584e6813f021404f40a3810a028a403c5610a211d964088764900b204440347fd90221ff23dbc8110f6d1e4e40887928f07204c3c1475f90261d7a3f8c8130fe11f7e3ef880e8fcb1f7c40447b98fbe1f923dac8050f711d8e40a87628edb20543da400f8eda003a3b4c769001d1d9e3b3800e8ecb1d9400747638ec6003a3afc75f001d01b607c805b00d943fe02f90fea227048402e9112a197024486550c78122431a864c091219142a608a90a089fb024c27e40c1811a030205ec08d017913fe04984fe8a07024c281429780ce0a5a173c09105cd0b7e04882de85c3024417042e381220b8a849c09121250b9604882e4891301a4244417980ca05e205dc08d017502e604680b8817f023405f5089811e42220e4c08f0391071e04781c6839b023c0e6448b80d2122a246c069091941de20990a89f7f019c83b4335866a44d277cc7350e3501b68a6806c9d4b196c01747d381f61f4a3e6c7cd03aa074c74447cd9d4a075c77c448f80d2123a3d5c7cd0f553cd67df838f1e691fde3ef87f68f4b204c3d247c3801e45043e1516f823605ba8b6c08f042a458a8b5c3510e3545a60ba8134a12b024484a5167831e07b22f9c5f30e351e262a686a6850f017c14340cf8f12033a8b2c58b212d458e08b91558a8603b2406c00f22aa1df23b5c76b01411e5640687948fcf1f9c3b7516180b601b2144c289019d43fe18b90fe8d0b1a1438d47f3902a1fca8afc091064603b2280c0930a01447e067911f02e114160498504a2bb019c19280eca21b0e3c886515b8e6e1c6a8acc0310141455e3b987ca8f1b1e34067515590221d92892c05b02e10ef61de871a8f071e0c0675103a2060a1a88ec38f223900d602d803480eb016c03a4035806a01b288ec31d221b016c88e88050f860a1400580032219447602d87770f424492144d11d05111f7640687dca2a71e743d4510f801e033c88787628f9f20143e747e390221f8a8a8c23b060d1fbe3ef87ee8ed71dac06747858f0a033a8a7c03300b603e40e9806f0f22050a8a6d131044d452e02d80f1013a01bc8a4c7730ef90b1e1dd82c6a28f162c30885f69a37363c26f8d1aa28b022416351438ba6067a3e6c80d0f991e063e788050f0144be0468109060244ba8a0c8050ed11e2e3c580cea27f0d441bb513d87660e9289dc6ab0e851e463c888150ee144e61a883c0a26f161438d51358a8a03b23b0c1050ec144ce1a883748f8f204c3e347bf90221efa898c7b30ee720443b947d380be44c23e4c7c90fa60d12898c03300d91dee40a877aa25f013405c51298112017c11b912905921ef4896c8150f91447688e87bea233017c89447bb83ee0754067809f0ed71e0c40987788ec3023402180b8808b010c02281f080e31eec3e187610ed61dbc3f680708f0f1e1c0674071a23201c23f5c8110fd544ae3e188050fd944a611b8286a24f10142e28480a24b01b4000816e8fa720543e951238126448629f80eca237446c067479d90221e7288fc79d223b20443c3511b8f1242c40b747d78ed61f5a88cc00508f91e664098798a22f017401a80f921fb01b406790fd0edd445640687aaa22707fc0b7511190261eea3d3c8150f4d1f9e40987e6a21f20543c247c18f5e08a20e5c08f03951e7e3cf880d0f8144360b7806d0f32204c3b7510b844e050c3d89109902a1e42880c0912201441e3b587c2a20b18fc36251038f86033c3b5878aa2030cb417141cf811e073a87fc2370509073e09681ce8fa30d0c06787d121fb204c3c150fb811e073a87cc6bb0e8143de22685b6848b090c1228728a1eb159c3184373826e09341b950f3815a149a878c1ab03b543be09b819ea1db0ce41fa50eb8bba1d12874c5830b55439e39984750b9543961ae8382a1c742ac01750e1845a437e0ac81eca1bb162c2fb50db82d6067a86cc5dd157d435e11183f6a1ab0ed486850d381021342868c35f02be0e0a867c1310e5143361e883d306d60b82865c249065e0b82864c32d05bd431e19582e0a18b116428f457f89e6147a2bac57501b215fa861c5d72183160c2d450bf847a08ec1ea50bd87a20f54048823b065a0b8284ec413213942ee049854708261412691d0bb1a461aa435a8d249a4734a43558d22a177347c68e86af1a3542e685c8e73093a39a285cd0b31cee128473350b781aa42d606c86268fb3204c3ec50b38966126c736448780d2121a858c80d0f3d42be1af8380a15b037c072802ea15708f411f8728a15301a42a38486a14f04ac2cf50a5841e189a3ffc8130ffd428e06980e1045d42862a1857ca13f044c1a5509d8126151c27e509b84de19f284cc27904ca00ba84bc4df0be9425619782e2a127090416f46c989be1b22848c7270e3e0ecc14983a8a11f1c9c38f821104260e9a846c4df0bf5422e095813303d9422609981c8a10f421c6a385d91ad9421e2ee85e31a6942163988744a107165c2cc802ea1031d1483fc71306e941f62f58b26a0f70cfc386507986ae0f6c1df507784820cac14b50758c22162c2fa5073a0e617742ef8c5ca0e731642f38c74a0e341c45d185e717a541c62ee85df174d41be63d8c8b0bb63192836c33f05e541ae2af85671a31) (ReplayFast.packedGroup 6 0x4c1e0d585f6a60b026c0f053038e5a1d028b7c4cf22de134a980c71706f14bfe21892fd8c7e19aa97dc3b121c94be621686b90cd54bde35a92f58cda4bce3878742a5e3083493252ef8e2a169433752ed89e61492975c64d0ce94ba635692e78c7a19aa972c64f059e1b52915d22b06ed4b8e1b18153070d4b8636f86430d894b7e05b8306a5bb111422b802ea5b70ed404081a2a5b3013c0605199812602448cc52d7849a19b296ac08d012209d418452d384ce0e22968c6af0e854b3e22984cea59b183c31a52cb81020ad2964c25505e54b1e39a86430e353ad61788eb4a58b157c38352c38126023c30452c18ac218c295fc13724914af63918676a57710d433552b9886a16a2773c4df20e93a0e7798ee703aa3a0a95bc13725594ad63988742a56709ac18252b1869e0dda957c13703e13e7e12a91329de3135c26d910e9dcb0bbc1758ebe9d4f3a9c1768f9e9d3718fc3364e7f81223b9473f81d503ae3bc273fcee5011a024473f81d31d354ab62f191faa557137c36252a98126023c7a252a5826e0dda7a4c63f0582137c3654f458b2a182a772c08d0122023c7468f4503b23b9277ac3db11593a861ab92a49d27099c1844e859d263a1477a81d71d413a4e7498f48a54f08dc3af52a583560f02951c57d0a454a86018806f2292204294fc9570bc6267294ec3db07ed4a6e01180db02f14a662f19084a52f178c774c5850b553a4e77481d91d253a160e981d51d094a5602780bca5270b041df4247848e0924394529186d64a3e394824907a91e2e044830f0f154a3608b857aa517017c119875ea513056c1c4528782120bf405e528584260f2c0e3528382264a0610780eca4ff153c246527d86460bec93dc23b05bd49a61069268a4f33b3c01b8f08a4ef1ae435a8ce8a4eb1abc35986ab19c549ce2c285f6a4e31ad4338526f8c7e19ba936cfbf055d3c0e93280ed011e0f52780c33f07e93bf67808f030d863bf2935c7f7001d1e06176809d0f024512934c32707e1499e2c2909681fb03f4295911ea4cb024419680eca1771b5485d526381f64582930c7630ee1447e02e911ea2a707fc0d8915302e1455e8ab9144a4bf0bb492ec2372289496e02a802ea4b3195c92bc73d0e514956187823505d60b22340c53b0d0211f2929c211025a05e2244c5470911494610983cb065a0fc2927c3cb2191493604d8516a49702dc0f952498b0617542d552478c7a1c6a922c63d0cd9490e0ab8382a483099c1c0523f824e071a91ec44f0ce948ee20f85a8a4731c8c33a52378b2a43da91ac5950b6d1226209848888d7095417b446188c200642355233867e159c918c6b70e1948be392867aa45b16542dc522b8e2e19aa914c35f07a9489e2ca85bca44b021404491e4a44702dc910c1c103e1487e2f18744a43b09bc15a521b88a616fa90cc081034d485e39186770cea01542078462a42b0d741c2521388b219ea908c2d507a9483e35a8742a41b17642d5520b8c9e1b4a904c4f30c09481e20f85b6a40b0704303520388a619d2900c34d06ed47fe329802ea3fb020426951fb8b561c443a251f98e1e19aa4f1c1630b7926ee3298651005d26264f189890e5e43ac4dd51f78a4e47d610d85550c7147ce2ca8604a3e3176484251ef8e5e1d128f6c5d30e8947ae0b28386a3d3174c8f3c1590b71479619f82f4a3c704fc0ef51e187b20fda8efc2d50da947760c981eca3b7193c33b51d985aa0f3a8ebc3510789475611d82e0a3a7022c04291cca3a3022c04491c6a39f1cac3a251cd8ac2144a8e5c75907a14726043808503bb088c0ee51c78c7e1b2a8e2c5850bf51fae02f87ed0fd6441c003c787000e0a1a8e1c08b0a6e1e0a8e0c08d020e03b2260c40b0982121a8dfc04f01754556107811522a946f601b805d01e646f440a87990ef146f60ec809ca377195436947e788fa1f9c03751b9808602ea8dbc3290a8a1bf28dac211025a071a8d9c5ff21111ba637f86810dd101b61f981fb00d946c61d98178a35f08141c7816ea35b071c0e581330c0946ae3e182869d4b197475251a98bde189a8d3c48f0999105e20b84150e5143fe3da8768a0230e3c08d90ff0f3e05ba79acf35202146962c285f4a3470d741c051a182120d2a8cfc065042e03b28cec64f0ce9466e31e866ea31703c48c5430182120c041a547b7846a0b243db8258a333195436c5197824a05e219ac21700ca0cd23d8c229013e1dec3d851958a9a12328c9c64f0db1464604e8143231f1e4c3be5131a26208a28bed17d028546362a09184a31700c48b05189a1621d9a8c3c351077d46162058486a30700b4232518186ae0f028bfc17122fb1e643c747c18f061f028bdc7950ecd45e6205848ea2ef42ac13d51758a9e102c2445173880211f28b8c7510dad45be2a0848e8f930c3c3e482c8a2b302743be914f8ee645828a6d15722c11046208840f0e51452e1a783748f6f1edc3e55141822a15da895c55f0a210eae2c2842b0b510e8e1d18721075544a6895847c8ed702143b5510380be440a144c05f05111eee07987ba80e30184038511783f2445a163c089058d449e29a9126a24b04748a750b3810a452a837d07320dd20560fc916e902707e48924811810a4562407c3172251202625a90b280e7016c039406f80b601ba0d8c08703610a1602f82848143021405042c98112)) (q (ReplayFast.packedGroup 6 0x18c6f08e451c8d3786375935b00d2018c6f081931bcd37ae17682ef1c7a0a9470e4de9893a463a6f0c5ff0dd637849ad4de59bea125c6fe4de19bc2018c24b81931bc9378603181931bd91f9e89891608dd7378425887e70dd64ce40348f128dd717fc3754de385e202823efc7df2085378603485ff0fce40549ad81931e15377e03490488dd701a437547e78bfe01a4375935b0bfe126425281931e1917fe9ad849101ca034c01080111e1e17fc23185b50fce127c25285771e291f9e03184910042004423185b501ca034c3f385771bd517fe4ed935b03264d242ff8f0f13b612449ad8ddf094a039406993429bbf018c283853901c2019c0328059003a37ac6ef8de30a3214746f484051bda1a0c89387e90fe6139c2f785f11bc207249b1c19903e54d267878063093e12746f64f0f80d2018c9a293631e1e4d246f3536393b64ce60c9935a9cb70b0483c49dba68a018c4ed93391cb6392a99cc9db093e4ce24edc06300d2391c4ed901ea6c3088c31c535f8bb6177c4e2535d894212b472e535ba68a4d4a9a3d347208a12e48245347895e4d1a9aac499094a128c828535380d2018c9aa880926b64d4c733535b8942128c73b5355a6b64d549a9535b80d2018c85c8e78a6b309541bd535789464d56252849f20cd446618b9118a6a701a49a54f5980ce3d629a7ce6d092a398a9a6ce691cc2125c73c532b80ce018c998531d83824c62764c73b2655396e252902e93b712dc81147df896e4122352d131006917fe98e86a50fbe276c03185ff0326391672884971c8917fe24885fe93b71244034819313b51f7e35287df093e129476447df8fbe271424880e501a601a4031897f0bbe39e42be90b88d4b1f7c4e2806900c61a9472d895b0bca4d047349045268f12c482f4e5ba68e4c7472d86a500d2064c3755347a63a396c03480630326391a72dc6a501ca0384034934720ba396c2db46a58fbe271498e8069269a1a949a98555138a01a4031895b0bca4d049a746a58fbe2714248935512b617942f684910d494d563ef931d138a4d3403493538b6a11644d986b9268e417a9a8c71306ed4d1e3ef934713894d3624880e501a601a40318021002215dc23185b526a24d349a58e66a6a3124407280d30aee008400884630b6a01a4031934fa69639a29a6c06900c620229a5d34b096a12dc82f534ba0b212e482d531d80d2018c98e8de7268a3c3c9a4c4b71e254d1e2ef897ea68b1244830531d89220394069931d093e12949a1c57d1e294c76031849120c21f9c6f5506181ca034c2be47df8fbe41828c7c4971cbd41862b48630a03b193433b4f5980c60aba782c843044624123ddc0870f753b2624880e501a6128c2be90668d4b039406980690afa4162350c6a50e3a1a824edc5ed0b6a1bae37584b10932408a375d015094a406a2b4c49100d2018c4ed86eb1c8e12d483090210ad23c142ffc5b50bd915a6375806913b6018c72384b5204241840328f3300ce3ef42ab855d0ad2159c24880e1026e00cc08d918f0ede1dc43bb87990ef644243eb91af201e4c747648f59033a17fc0e88ff7828a16842f64f5980ca01a47998063026e019c7de80d300b200447fb8311068a0ba405e80b90a364074045878303fe06740f28f58a63b018c0348e470066038400f809f102207440ec81d705d23dfc7ac924f0bfe3f9c1768ff6a31f018c0348e47006645827a5c1d9231d1bae3758567096e12d498e4e959d2a3d2c0eb8ea29d2b07640e98e94a63b1d1c4f84e7d8c7619aa40ec4f30da51bae37587df8bce176c4cb46eb8ace15744ed806300d239ac40e80671c4a01946fb85570ad2124407280e100b2008473481930332379c709811b03f24c742f686270bde16542de8e7d22361e1c3c2878d071e1fcc3ef8e550eb639bc37586ed0d820a04873858d0eca139c01b8e651ba6146c27f4e7d80ce01a40318e7d1c494c76031806900ca37dc0fc811b00ce389488f8e7d863e0c74737875b1ca939ee05b85269cb716543134e2b84664c724edc567093a126c24f85570ad2018c73d8e511cf24cdc0c98ded0236018c24e8067093e38ac99b849b1cf220740348199131e385c23a81f913b639f439c86a5063a1d6c72d4e7d80c6019c715805922361e341c787df1cb61bb43ad8e7ca68312442f6533f880a139a99ec5850b5121b6436889704aa274a8c7c09f231e051240cc819223d4cee930806ea67301a40318e47093a39423f3c06900c637b424e8de68007003400187e6a66f01a403280631bfa12746fb4e1780d2018c70b849d1c25418624f84ab202939ee03480631cf6418425b8e6a9cf7127c24e8e7aa66b4cd42ea85e1122d4cd648f85d712fd4cce0e081eca6630ce4157532f869e160c8ad47918f224582996c4df0a254cae033806507ce0d941d6532984ea48be9178380a64f019c032835d07514c9603480672647193435153218e66491a98fc58321cd4c76188910280e301c4143531b8e461c9c125531986ca0f4298bca3f0bba292a98ac2330fc70c7c143443b8a561424273843b0fc61fd2989c6550db54c4637886550d391e0628d877f881a13f22ffc113045d0b1e2ff90fa80030eec17682c7036200040058780858f1eb488a87cf0efe0b1c001809c836b17c40da4781861e1e02987c41b0e514c360978178a617117c984c0510cf5) (q (ReplayFast.packedGroup 6 0x1c9ad89db033203dc70b81f90f421ec23cdc007036a018c3cd47df80c602143cdcdd7093a376a3c5c5190aed1bae0fc80ff223d11c63cd84710f0914be8a287cf0f1514ae031801d03a2074c9428e0c88e7046c3c1878f1fed11c62398170871b001c9a286ea806b038c069834a800f4d140da85ff00664d6c4ed81990fbe03e401a800722c2127c24c80671f9200cc08d849101ca03843b787710f321fc48848207102614bc7e9846f08e6141c28d86271fa217bc2734007800e03e4252849f093200cc08d849100b2413c7d7916104661dbc3b8852b0f32146c409906508de022c3b1400780b2001c24f84a5054a402a003c1f901f2046c3e983110ede1dcc3cc9111102611d42398006806b127c25280351dba129424f80671faa093407c8033071900d607c84a5093e00cc08d806700b200d47ea84711f5d00d607c849f00ce3ac475580350ede1e648888207102646bc76d84751da24c543ad8ede871b45840ec8033023601643b787710f32442440a8143071a0dd2238c08508e11f7e24f84a51f2111c61198471006a11bc93044718466021407880350ede1e64888928b02e211c406582868faf167c394416f806e021408d81f90f4e03cc3be87790f3a1d943c1827f02dd15de07280d30aed1e5e07280d30a3a15da295c0d30042004423280bd0a5e1984174879706871ed412c4207840e17140b841b5836a01a41a1849101ca034c81184b70afa407a1a1c3430a5606d2297c0d30042004405d846303a214ba3e3c33f07f91dde3ef84ab0962416a2abc2a50ced14ae0348491033241849a54343836a17fc034852b1efe0d0c7bd85570eee3e3c034849101ca034c25b85771f151dde034881b1f1d155e03480651e32046c0338f710066124402c802100223a8c04280f10eee155c3be809f0a0e0a947b7803504661dc43b19109084205147c385a108c5155e0348ea301e2155a3bbc0691d4603c40328f1900ce3dc401981d11d2a1ddc7c2820522391dde00e80e1038e0edc03492851ef21ddc17782a51edd1dde03380691ee208dc18b80f1229a45121a1c5ff00d201942958f190236019c7b881b501c200743e983110ede1f1c3cc91af1f0a1f9c0e883431d463a5494281c71ef20edc92f43438bfe06d429580690fce07440328f190236019c7b887d30ede1e648d787770fae0c4407d80d3002202e417483f70685206e25b84b11f1614747c347e780d2019478c811b00ce3dc43e9877122121dec07d8033092205142d087e71f16206c7c384b11f1d206e03480210022118c283851d013e3a8a3f3c069096e3e3a297c5a1028914ae29787a1036a12dc29585ff01f200cc3f3806900ca3cfa297c52b268a06d42ff806500d23cf408d80f9006612449a991610ee244247fb452ba68a06d42ff80f901c2034c034806700ca007400881d103b2074c2958fcb1e7a3b547b381f90172071c17483b70a5e44bc17e8fab1fe200d4119831722ad14be00e80e1038e0edc03280691e7a019c7e590031c7a1f4c886876f207e1f1c942925d1fe114ae0da806900ca12dc79f81b5096e01a40338fcf0bfe07440da84b71c2607640348ed701c200740e481b50bfe034c00880bb0172206c89782fd096e12ac034852b0a5e146c7128fad1fe6022c6e9452f896e12ac6ef452b80d214bc2958e250a3618048234e2580d2415a40dc1f9003a03840e384b701f201a471e881b1c8a38942959056903738f406980110176038400e81c9095601a428d8601208e18b4297881b1c493916044808b1fde0f2c886903c9c7b01a400e8311063a0c5c7ff92851fb938960fc80f90066016487e4e1383a601a47b44dd3862e445a3f3c1f90fcd20de39785ca8f671e8441b45c780ca018c0ce45578066453a0dac06300d201946fb85ff1c8e171c0da8e1303f2046c0b8879d0f6612448308e6702021e8411481d103b2155c6e947a18c5a15a22abc10100c601a40328df703f2046c0b887a10fae42c40338e2501a6016400880b905d2155c7198e4505fa159c2ac8e3d10360c4406745578202018c03480651bee07e408d81710f3a1ecc3cd912d00ce3894070801d01120c5c11b911f228a155c1db8229038e074c7054e4581a6004405c82e900ce01a40318e2505fa38f418880ff06891e9e0ec87a69bd7022411b876292f700dc3d3c0f3013d06d60348063036a066473441b589224cd4031806900ca174c09b80e1003a39146f58dd3036a382c0e481e5033d06d6031806900ca37dc09b8e451bd6374c2e9811b01ca07fc0b8879b0f4e3c2c786883112a625ec2df81ab0f0239940da90a51cd53c3603180650ba643ba785c06300d201946fb811b03fe05c43cd91090f4e37ac6e980e503a205140d9803f1cba1e0473285f11cd6039407086269bd7018c03480651bee046c6f58e0b03fe45fc70e4deb806e018c03480651bee046c0338e2501c200740e490fb03a205143c787930f321df48d781711caa03141e5809d1bd638ca722c5d3245a254a70ec03703ae05123d8c1d90f6137d639c93249bdb03cc7a545c7892241842e34de78e4616f26f0c459247216f22e3c06300d2399c72380651bee4d7c73481991c26379c31685c71bc227126f3d35f0ad227143978de1a1f226fa375c06900c637843758e5c9bc337a473184931ced1bae73384a91cd917fe37585ff00d2) (ReplayFast.packedGroup 6 0x34d29a0c5e30bca336299cc5d91ad54c0e3579302a66f178c2f28cdaa66b113c97552e98b524a1620f8674a4ef0e9c931c211025a072292fc7190b55497608a857ca373184431951b3881a19d28c7c5e322ff1ad43a35159a6a21d0a8abc1a91e95454e31e81b4a29f113c7c7514d827e078611181e0a26318f4354866aa24f04fc2c285aca23f18f488ec34f1df11e9e2ee85e719551e8e3d187a6a21b088c31950158b064052877c5832419206640c81a4a197007c07182e6a18f1cbc87550b988ea1a2a859c23b0cf542c621890c2a14b04fc924509381c600ba830c5d51fe5415e09f92ac9e2304fc23a8f10a08f113c33d503f847619da81ec5d923dd405609f920ca0230154293500b8ae6400e22885269fef04fc9584ff3827e16aa7f8c45d1fdf09dc33d4fdd8e2e0dda7eac7150b513f4e52f813f1ab53f3e22e85269f9709341bd4fc9827e0dda7d7c63d1e793eb62ea8d809f5704fc1bd4f9184d619ea43dc00710f53e3e135867c9f1728c435a8a2e9f0f17842f18ce49ef709ac33b4f798e2a1b2a264c1a109920672414c00710513dbe00389109ed3088c7b3c5670c713d2e11181da9e83159c3864f3f8bce18e279ec58303690906120832b05cd3c761118c989e2b17842f185d5198d3c4e09f85ae9e1f08241174f0d86920c2a785c5ab1dbf1c641bb4edd8bc617545ac4edb8bc2178c59440018626000210cc21902f13b5e355827e8877100c21d4ea79dca3a9a76ac42d25d11ba629d86e89d63081480847df8aaa1f7a70ec11d1c39378e01c8de29bd7017c6f54de9894a37a2755d355268d3a8e35592769ceb04848a94e71806242ca237c10908dd39663549244902303c44084e4586be0f3a099c215026538fe0ab92fa9c7b08548d94e378d9a432a70fc32b2125218670f808501120bdc4304ded9bda385c05e4e27809a09ea712c6a11311140628084ff0b2a10342de4e1f90c209544da4e17802e006417080eb09fd385638a85fa9c2707043044dfd838237ee303872707a937e6043808923ad37b606b80d905c200b427f4de5865e03b26efc323055d376e2a684c09ba716546e1c1590b7934863978740988f07043cb49db86ca0e924bdc73d0752250e39286a2927b1c9c1d4406d806601b240dc35f07a120668cb81a6902b042c05f40718a960cbc36786fc8007000c038481380a205a2404c34704f51fce35a86af188d1fc621a926e8fcf4914336863f1a411f8e35b86b10d7636d23efc49f0eed1ece39e87b18c9a1a723d1c7a321711e9e3d18e77101239e23d1d35726951e866ab84351a4915a635486b70d6a33aa18ecce524ea337a163c0310ad104ce09982c6850b08cc18e82848f3704148dc47978b2a181a3c5c215247d1bae39484110bff196401745c98bc61d022bbc241218d15a607891588aaf196c27886d28a5700cc931447384720a5a238c2d5060511be17e804f01710e36043812103fe443a13fc72d0e85081e103895b0bba254a103c5e30bb225fa0dac34f0e3505be34487e2800f01940da800702de081c25184a51e85081e03280631bf612846fe416f80ca018c00389db036a05bc10381991bdd081e252806503323c720b7c065000e06d4248816f093e12948308f4082df17fc003806500c605bc6e181d9043604dc24880e501a607cc3d9857d1bf105be031800700ca06d40b7806300ca12443cb8de482df4cdc6fc40cd83ca02ea063c7bd050d001e0da85ff13b64d6c003838d02de031c0cc8e170bfe06d44ed935b000e0e340b780c70f4225fc2e481b50bfe276c9ad8007071a05bc063849d0ba61e843a089c4818f12440cc811b00c601640108011040e119c23285a10a0e033413f93451ce23854045840508de031c07f8e3f054a39dc70f8683007a08cc8d5446f83f21014299808b0236018c2378e3f054a39dc70f8683007a08cc94591030f1e0c7418b81451cb214ac71b446f83f21014299808b01ca0384031805906221bac23885c50fe611bc73a427f80ce018c71387971b91033600884910042119428384670b42046c0338063006e03346f68e0e819b0044248802108ca141c07280d300c60164066857d1c29081e0cc811b0922019c0318059004200441038085006e155c7388e271c2a14cc20281f903b203cc066850708c616840a284730f1e1e643af827f1029155e248857708b24d02066c037010a046c0fc80f3019a1e9a103d345040d11be8d484e6840f12440cc811b00ce018c7388e271c2a375c299840503f2081c71f846f02e21e8c3f784810d0639da237c19900c638540fc80671c4e00442e28e750ea617b472c8459250e404471b420783f2018c73885330116019c713811b00b203fc18886eb223617141c78e750ea639620b7c38d000e4d6c4ed81990bfe046c0da813709220394069806700c60084008878b02de118c27e85a108de389c70a81f90aae38fc103831101fe375c05d81ed0c0239d429c85c51031155e0b7801109220e34010846501ca13fc327855713b511be0da846f128624f42e2856888df15742af89be840f00dc2f7811b1c2a07e40ec81450f1e1e643d28207036639d43008e0c82df12449ad838d0f16001c4ed81990bfe046c0da806700c60164283851b0fbe1e6c3d88e271c2a07e40ec80f312f603363be877b0f3a11c40b880cd08de05ba3d8c5ff006e)))) (q (q (ReplayFast.packedGroup 6 0x544ea588bef14f63c045ca54e39b5e2b5c7808c8aa523538c900c5952552311c0e085bd0c46182c09b815102c61d2c27f802d24025192849c72f0e622f4a3a5c1c109de1d2c3a9929121264332a71d4e328bd541e1b283e70e7651b41d654e3aa0e5434a89949529c5544639383cf2a220f42a89c7270e46484c3a990bd079e544610a90b32a1f03ac313550d8e4e1c7c1f383cf0aee0eb44ed818928fd541ea83945eaa170d949aa83e70e7654261e78e370e51541ea3f9505281a174ca71d393210a538aa82c72726aa0f9ca80c3cf065e5402a81cbdf211a2edaa71cbdf17de2edc53d94e31729540639390b3079d53fe66c941d1ad5519e393871f07ce0e9aa06d2390b7a519ca068524a9fb37049608d26a9f71164a7cc40d09fd53de1b586530e5153d66d78d1919ba53ce26f912aa9e31aec3a354ef8ac2157466854ed8bb618caa75c5dd0bce3272a74c1590bd616faa73c73d0526193434f54e58ba616faa67c5810e32533aa0ec72f283950360f3940ca7e71cf49f954e3867e517c1fa85810e4e0f6484694e183520f42a6fc3d329bb06a484654db9df619e2a06c675281a19f2a6cc1a9056e3852a12d42506e93f2e09b8fcaa9af0a54a6ac6a30d3e534e2a78486a9a312cc28854cfa54a16f2a66c1a90bf5532e22c92eaa9930cfca0a52af869e4aba9add35b01d94abe1bc92af05ed531e04a81f0a98b095483652af812a4abaa61c34f29830ddc1fe94bf826e52f610d81eca9770d941f383d0a9730adca5bc36507ce0f3aa5ac6bb0e1952ce19f9412a963452ca57c24d0cf152b6357827ea9571584a54c09b0a25529e19f870aa94b1cb43988bf8a9470934a50c64d0cf11bae39c86eaa93f00bc1b586eaa93b15849b0549b85e20deaa4cc40d0a05525e8a58c009b6f36dc35a86bb19c136de6db86b919d952562e9947ea8cf19d422c85bd26ae1c94329841b28ca141409380e90a7e519c0e454938aee44f297bc25525ed524612a9270a91f174c3a3548d8e5e1d0aa45c1e30391522602580b8a90f116433a548595a63684a41d3e917d9520639b9152a8ff05642df547d8bba179c661547b95c24fa460054799dce2d62a3bd3e917cd512612a9448a8eb2f9c9f48acca8e71cf432c8728a8e341d46bb546f8d561d02a36c577079d51ae059946988b6149aa33c09313c600bc206852703ce16f2a32c3d507a20cb41705463a10a2ba2a30c55d0c61517e2db85bd0ba604dc9a8545d896612b42509042a8b71c941e754598bbe359aa24c379289219baa2bc41f0b79515620f92fca8a716f4a28c1372561513e329825f0ced4d469a88744a89b194c1318676a8970ecc9f25449883e04dc2de5447a7b20fd2a22c5eb0b71510e1a785d306ee04dc9165441a562421409b943f8ba616e2a1ec05500a216f2a1dc5dd1a6542ce85982e0a86b50d46a15439a0ea34daa1bc36507ad50d62ee8d30a7ef0ce49fb54338b1634daa18c42d0cd550be2c2942d8b063592859c653216550ae331871aa853015423353e585264f92a13c255210150961a683cea847095474d54218e421c9434e541f8e320de2a0ec5df0e89506e3968af6a833178c5b3541587fa505417c51ff8cfa19dc22e91fea82f0f64876541583b20dea9b5d36b1a81504e11183fca8234f9c8a5540f89d607046fe86070e461c9c85e83d10cf60cb428d82e103de4d6c00f92f0a81b1c9485e540b8e7a0ea2a04c24d0ced501e2ec85e519794f4e326873d27a5180e3018728a80b025417c540397e24fa456b5401a10a27fa9adc0ad26b54ffe12a8faaa7fb15dc4ed525fa4be0de29fdd2491aed4fe69588be8a7ef086c1fe53f58bb22d3a9f9c29322794fc635c92fca7df09541ba513b8e6a44ea8cdc25523354fb62ec8bd4a7d7013406053e984aa452a987c419261d4f9e126901ca7cb1cf44ed53e3826e47ea9f0c09b05ed4f7e04d8514a7bb177451a53db869e3bea9ecc33906054f5e3968744a7ab4ac45f853d385261a8a9e8c22307aa0f3c0d483d903ba0fe404a8339060d4f3e21a93cd827e3b7a9e5c33907f14f261ec83f49df709341ba4eef856a1e6c1854e8b9dde3bec0ea8e8aa78f16740e28606a78b13548e353c3812a0c2a9e0c24d0ce14efe04082ae9dbf3b7c2d653bd886a16ba9b4d3691b494eee8528d76a77304fc8fd53b784464ed62ae8638a767160c95c53b186ca49629d7c4130a8e13fa9d6c0b102aa07c29d5c26b06053e462068f90a7530d3c2c5871aa74f41d45e053a58bb228f29d1d08515e14e861e7821303914e7e003891ea73b02540ee539b8a3214fc2db85970b2a14129ccc53f0af94e5e11191b8a72b1ad435c8b26a72742145f653918d6a1ae4517538f8a0a14fc293538d8d6a1adc67749e388b6278a903c5d3240d4e2e2f385df1ad54e262ee9084a70f179c8425385800e24d29c1c007124d4e062f590f6a6ff41d459e537d805200ac17380eb0a094dee09b913ea6f300a487d53778bb2178c6b35375869e0de29b9c57301d94dc62aa870ca6af00849ab536f84360fda9b6c33907f94dae2ee8d2ea6d317546bb536795ea4a645b25365845603b29afc2930d414d6e11681eea6af0394282535587ce4d2a9a9c1bd029207c29a5c73b0eb94d260d591d6a68f04fc89f4e159c2a1b2a9a2c7390d4d46ce20d91b28493092481f53438bbe) (q (ReplayFast.packedGroup 6 0xb5e07e82d70892113c22e892d164b023404980d101be4a8a496cb7b125a09245924b7b8f4e001c48b91ef12692c96707892d079e1d347b847a796f63c543d38b249ee734f48a38d349ee300a42cf94f69ba7383c1e74b7b96f6501c6e94f1b84923dc44964b7b9a5a35242ef8cae965f023c0129464924f178c9454919822a43ca16bc0fd12324cd448582d71d922cbc0328063003e242c9c79335124e45bc2e98199032607b40d48b311356451c4cb4b31a3de4214457492796f60794598491981fa249c48c4dd399ba175c6b7492781a6249a48cc90b05af4e3c48c808d01661c843a682d7079d2dee0ce81e7166319d43929464965f27144df94ad137124669c78919011a02cca7b892c964b34dc2ed8cb8924f03949ab857d0a3d0b5e85980e305ae24b248cc7230e4e167c33d81bd2179242e328867481fb374c78d845f08a6112c22c80fd06be059430e838704ca24b4003890b124e247c48c84df20ea245a07ecdd308b2114c78d80fd083e2cc49fe90e103522cbc5928b7d28f22d8a592cb7b281a3dcc7da8b250e813dce0ac841f06ca06040f980950a2d2cc65ad8b3116d22daca798b20964b2c9435d8f72a81b15842b38b18a1c30564870929503e12cdea32824907a92cbe5978b2d0b162cda9fed3fd0bce176c5ac53fd96524e7e2ee8b1ca7072d8c2ee8b4c96f72d5c59c8b611dce2dea948caf915e23b9c5774dd39ba60d7c0b2920184de0e1a6e9cdd3281a543407e9495207e4804a8680fd25173ed43a2520196fa2d8ca3c8b3aa16b190c36f86c6a07f54a45b64fb58e621cbc5774f778e621d027bac61116b13dce58c8b1d1dce2c7a7b8c0e305c13cb65ad8b31211a2da259bcb37165e451c8468b2c9e471aec5914b2596f61aec5924f1f96421aec5b540fda40203f478dc595188e070431194fb0c153c661e883d30122383a78bcf1706ed1bae047809107a503f607e920108b2117c229844b083e05648378f190dd6320c64b8c990a0631a2375c61d2a2e3b241b283e70dd624b278ccc8718fa319c64494f318b93c5e38c834f2a3124b6707802f037a519207ed20108b2114c0ac80fd0c1e24b478b821b045a4a540f881a91e32174c2dc85811e3e0ff478d85f7067e367278fd4eb28fa17742f3909719753c66900815901fa116478b821b125a183c3194f1783e607b494a81b9216924b607e81590c3a480422c845f08a6112c9cf8e0f2a4206e40de8627005e036494a81f30302524c375c249079d08a6a7a8d8c83030f9c39d9507079e06049fe40fd82b21874900844b08b2114c22f841f01fa1a943758e0f2a4206a40dc81bd24a600bc11485b91f4a160438f929503e6086c49683f707b20f3c3ae82b705ae1b7407686f91e2e546c1fe4f17a8fa41c42ee85e729fe4b1c660492d8ca6544c1ec903f079d1bae9c180071232242c496850389be201a114cf17240216c42e9845908a615d407e86a502b21874225850308be007c014836b29ee1bac1e883cf0e56122c0d481b924a60adc2bb82d71e3208a478f822d01da154c36e87450d8e1c54321951d1b313c7e0f980950e8a3c6c17a83f3067e18cc6ce86111b053c6e566914715893c662e9822926de05642d081d103e64a54077874507ea0fdca8f821f0e2a1c6436586c706ee0dd404584070a6e0c5408f803d028a1e3c3c1928b00ba3c8a114c74504513c5e2e9920108b2114c352815908be112c1ec8f170c3a3c64116929503e206f4017945f27093c6630e81f303da4a540de80d3005d3c5e90085b10e9a53da114d4fd1b3618446c040fd82b21874900845908be114c225939f25221a94a498e0f07a20f3c0d481b9037a494c15b802f05ae03f42dc8fa50b021c7c07695030eba0d3c36e86f904524b1c6d48d690bbe335a114c6c70e1e08a207ec1590c3a4e7c70785d30b62538ca9580fd2561383e1b5836d005d1876047808d03e103f6948952b273e140c2ba83d1079e023c0dc81bd24a60adc2bb802f0dd6091c16b823b09161cac07e822d01da154c36e86c70453190c3a28da881fb0f841f18575083e07440f992950212041406c80ef0dfa08a430e80fd1eed18761c7861d1e363c646f7849f19ad03f67ba8e0f1ee23c5c7b985c50236022c07e461d871e3c643448f1e84530fcc30e82291e5a0e3c7da552baa522fc2a71d4e32a53424c3a25493a40211640ac83d907d6538c84987450ba616e42cc81791f4a4a549b781f29f4b08b40f98105033d1ffe329824a8d4b0d9430fc3e70e76524c1e7461d87e607ec7d286a51c8108a629a81fd04521ebc3ff861f0c3a53d426f941d194153fe38b86c6a52353fc6d65201a4024a42a93c7452a4b1cc43978b90aa27547ca2fd0852a254a46a0692392a1a4a442de813706ee1c641a7945f2a31548e2b3907aaa2f4214a8b552182b207c4a3290e1002e02f2a8fc3f52a37546ca8e8d9d067e2b32a8ed08d228e341aa8dcdc1067e2b82a8ccbe717ba2efc6008611212d545e5c98b8d17223b9c5cc55138e8a0fd43978bdb067e29da9c7d38f0a495446085857caa1b0d941f3873b29760f3c0dc951105c25434123551187ce0d941e780eb065e189c9aa52919ba64a446e1550186460b82948d2912a220f64a8687232a254a4694895010b7a04dca8593d4aa2b09c433c55018e3e1c9ca8a95010eb95456a82872307b2) (ReplayFast.packedGroup 6 0x52ec2e088570bc621544904937826e07b2490c5e32a4d215e0e088570bba421c5e08c6b123a2aba2e0c203038252ec07e90930b821d142ec908718ea2f4c55e891d869e0cfca6045c184060704a5d80fd05ae2474951895b124217043a981551e32111448549218382181c3938b36923b1e9c42b8855210a2e345c88b8b115710ac861485790aa42145c7485583824d4409b94eb03da005c10d946507ee1c9c1ec860b1c2e0f4a3f0d08517991706a7581f1009a013c33d4203840617045b180fd167e40f45a645c181fa080c2e08b4b05ae2cec5b6858516fa3dd484b45c185ae080c2e080fd0fc2215c42a84df0bc647140d494bb210a4a42454d08515f5229e2aa860f0c61228e20f933c90ab178c842885515d5215e59584df26fd1f8607e8b470bc6421442a8af88c2b45ec0a145c181fa0eae5a08229a07a2d3a101c0fd05ae08a41018d3f1b1a0eac07e82031b3634fc3528be7285a0d3c2d492c7083e228c6cc43ab8baa3592101c3ab0b0a080c30a85c10baa1f8468384df212e18a428885a71e2d1f86a5d81a92a39170607e83ab040618542c281d1076e34644e389c315ae43cc84b81a929762fc48a5834f04a6093c1bb8d6f0b82108230acfad1b59080e1d58585267a16ac09d814110ae080c42a8615155a137c83a8ac48c2b161420f88a703a20edc45492c70fc242342129097010e18540d887a925d6277c49047e18fc23492454c5852a31229e1a6834f29e653745df4203883e161407e81d1076e34644e389c315ae43cc21290970352080ca7981b1069a0dd448e87a890af0eac2c2933d083e2154600834f229652bc31d864d0e361cd46de43ab81fa35246ac8cfb09be50e2114c229075510f611a87650f9645121d5c3ab087a178c3528803a10a1d143978bd08fc31934a6d443d81fa0eac3528bc3210a177469543ab81fa34e481e8d5c84530b5c11483ab1006178c2c2849110aa421499e841f0b5604ec0a0843d0fc206a495194f3069a536a3f0c5e30b0a42343a290812946529221ec41f0bc61984539843d03524a8ca579080887b22a445585e3238a100c21e87e10ebe093c8404855a97606a499e841f24e6183ca82950a900721542c28803211a06a4a5d903d21262af481e8585211a021c0e883b71cea2f4c1a7871b06ea0ddc1ca864b04a6017c21048038b0a200c55294bb296e06a415b85f71a2e183c633906d2a16093495e48559a2a215499c939290ab2b4c2c294bb296e06a415b91c50bee36ac3078c87067e4d5417a86dd0a161c2a401cbb7210a161e2ec8cfc875703f40e883ab0b0e200c45384df076e24dc42b885514ea0d3c398914b06ee00f45e587150b22164c3658145046a45ea5e5d14b007a0d3c0da864b084124de26f893729f6137c9d34937a0ea42145e048a7979650ec8424803875603f4a5d94b703520adc8a3947d1a65161e1d580fd0b0e2ecc84285898bba33ca2c3c0fd297606a48a38cf2875703f424881d10cc20edc4ae89591562351467a84df07562f141a7873106ee0dd4129824f08421c542c885930d961d7c17787e1087e1452210d0970e3642341018649023a53da1d5d4bb296e06a415b949284530b5c11480fd1db6108459d8b2916960eac5b1442184520b5c07e8f1b1db610849d1842f0756518a217d08515d5108611480fd1e363b6c8428aec84533c6c16b83b703a203f42108229085e229c6698be71b3626a44d68acd1a1e1784215855d0b5216bc86186390c6214442c38589028207f426c86211242200a453c0fd03a2229c3d38585076e16ac99e813b028210ac2128bb1126e24cc5508cef212e423430a81b10f5224863b2824f2295229e2c28d2719522efc2f0834f267a4b1c20f8d2511471934a58442f8bc610bc45190850bc62e942159478914710bc2c285e3076e4cf484284370856109445388a3175a29c42d5908d212e04ec30a81b10f52420448ec24f0ec910be2f1908514e62e7c5de85670d7641ec5c64229885e346466e8dad085608a2217d4f50bca4d043a58ca119922a6448e892109be0d3c3988585238a0ddc1ba90970e3604740a0824f04061924a7b442181fa32bca5a8bcf1a7e32e46ac8973157225dc67d834f0aba137c2888513085e10841bb8375049e0bbc70a811d22f63872a5ad4d1296a2f0c9c38caca96b52d42f38ba1152632d4a7dc34f06ea09347bc841f0cf93de626f85110a2a18a41778f790be952d68428ba114ea15745e68b8f067e52d2a68cbb3270e326a657ccf51a922f146578d391a8a1cc426f874529a21d0aa7bc1b1222a1d9aa7ad085176e2e9c1d58bdea9a312b4a6854f3a54642f433d50f39a3243cc6c6908d1b5953ae0f681f1020e02f2a6cd4d9296d485e00b802d08c53c6e16b80fd296e15dc39d8365165e485c124872905c219441918f1b04e219f4a71c049055d524e67a8d391a8a51f626f8e14a8f31d1438885a8a8bf137c28852578c9a495aa07c2710cf95036224867aa80f1cc43968bc89f9f02cc7e75357803202cc22e938ea6132fc42f08bb0a5471c943299464925b24b463650f39b1a16146a44edb9db62ca45b685e116953b6e8798edb0bce2c6a879cb210bca2d02496c5e718ad1d2e5e285e5174d0b5e16b81c1125a1d4c1e883d30e4e1c941b680910c161d2c059845d261207c2859c54309d6147a496d40f1c25))) (q (ReplayFast.packedGroup 6 0x42329c1c5d304aa0dec9379331826e1f82540d08515014abe7bc8759284e187c951d1ef210a29da7bcc759168e4a8c2ee8a6716aa1d649518a69168e4abc596c63f0bba4ff4a4a8f1b083e2cb47bc866ea55f1d649518b4724654a8e3528759168e24da530d08514c148ce2ee8edd167943ae2ee85e31a552abe2ee85e3155d433604083b305612f46a5b815903020adc0f9809508d529a63528a6904521d645a38d2f15672acc5e890eb15752f469d185dd27d22f42534c2290eb22d1c6978a691f5b4e0c9d14f7584aa215e1bd8375026e1c5c7d685bc8eb31a943ac47e1883e16fa3acc759168e377c3f081a91ee91f862f78857219a0954562858b0fc1215e38a863f10ae3602866c5ef229650e27bacb470eb2377c1ea82b7219a18fc7ba8255150a37b456250cd95c24abc6004f759bbe18fc74d86c71eea452c5424f7585e61c04a3d4ddf84522df45378b1716b218442c5909716763c6c5bf923316511d6635287589a9b0f9c39d93928eb32d1c6a68759038251b23acc2290eb251d26a6c22916c634be0e0875987a2165462387591ee92ace397873117a1259620f94e892c30974136802e89c71cf4149865709061a8a19ec4d50be908a611480fd09c60cf46a0903d1acd164e397873117a9138e19e80fd0452138c2f1859312c240f46b949618bc625841f3873b297652dc0d482b7207a1d143878711292e357a4b0c5e309c9164e0e094bb09cb42148f78bd489c731bc2728d3b171a2d0c2718bc7297606a495144e39a9a2acc4b3896512c21cc41a7914b210a0934129824f0bce32c40408d2f07b20f841f18ddf0352138c1fe833f1a9d138e112862b0bee17e42c9859109c5377e6ef90cc9a5f0e441fa827d266113960e094bb1a5e4e245e3433d845203f46a880fd15b652945b98db91b4a0cf46ca84e52976387670e8d7689cb2b6c6dc833d1b2a32444ea89d117ee0d3c8a5837704a6093c09b813b1b760cfc78083fd07c20f8c10d822503da06a427291c489c7138c88754b199220f647808dba867b32444ea89d1038252ec6bb8bf70baa160c9249341026e050409d86490c9607b43b2821b07ee18cc1fe83e107c6185c19e8786a94b03f46d294a51b2a35dc1af9249228e04dc0d490bd070d52961af81c1217a35dc95f8386a92f17dc7b986c6a927178c840933d0cd21d1a9d1d427274551ee5bf93e9180551b6a3a8b62a74f1c3c336535b9d361c241758f3c9ee7183c297c6dd0eb90c3e187852e924f0adc36e86c690af1f8431f91471b351f869a093a684532e343f08857124e08a4352903d157a4fa45e94229971a1f8442b8229124d34ce8428af2924f36b46b78b6d124e1a945f849278b0618fc9a048579a9234b4397920f1a8d1f863f088570bc6249c8408255207a45fc5614927971a1f8442b86a5124d2be68428af8926f3ed43a086b51151215e3f08b8d10ae24dc69985d51b022b1412a926f0b4e0dea699c9370d4a51d4699933d0c7e199ca4b4d33a8ea16142d581371a66452c9a08255158934ce5ee94390c222cbe0d494bd0c6524de5ac8b631dba184431992732492086c490c1a9126d215e3f08b8d038252ec42b947b171a1f8442b81c1297618fc4908255158a4cbc5424921838252ec3f087f122962efc46288c1165e1c9c9ad860a90af0704a5d8afd16b23b745be87370b0618fc2d4871b086a0d345978b3a8fc32e34a3688570fc252ec0d489210bba421c6998b3c924345fc7b947e192421f842ee90871a6734cc55786b52845215e0e094bb171a51b44908857165e524c3f0d17f0fc1524e0e087270c16024c103935a965f0704597546d9a6e2ae45a5825528da06a40e091471a7d51b6a5d914b179d50e65ee93a7a28e2f9a9bfc4350862329a56ad37f15a93dc60e08595165e182c4f18f7097970d3c1bb858b0e6e2f2a9c9c36528da276a9bfcbef27d22daa9b9c0b303e54d6e0e084ef1e8a383a957c255255d4d061a7915aa57b095472c52a3a28e34ba948c6110b954a3e2ea93b2a3bb158431c517b87b23c02879c09523c93eb620f866e9bbf0f4c2bb8dde9eeb4a3ca324f7189de383a7a2c155016607c2272c4e309ca443a79ec63f0d8d3c6e22694e8965f3c6c597946507aa0f4400f832d07d64d6a78dc62309d6182278bc5490c4d39d62ea90c08ae315c49b94e1d8352451a70bc1c11e89385631485109bdb0d3c2c5915a9a7310d497e4caf88ea417a07ecb8d01f9321e13783b5215d319e36e94a6971b0d7c5a3c3b524852cfe1378678966f4a1499e4b2b835249ca576d4eb15d7013c0f84a738ac21c2a4efd2dd0ce9256e32187351e79247636f85c1867e1c22217c19923b90eae0168f7085af0d3477d4203a81241b207ec0fd05ae080c2e083ab16762d2c5b68b7f0ac23b7457543ab81fa080c0e082d70b820eaca5d89210bc622a448e842e92432bb49c48b3c875703f42e083aa923b158457545c181fa0b5c10181c12546170449094bb12b6277c48e8c6918f615842ea8aea923b0b5c10181c1254603f42e089212976256c4ef8a730ac22bac2ea8ac5123a2f72575c1c10c7218c410d860f03de37ec6f6860894e72ab448e8bbe93bf300c6c185d50b0616a420f94b092b72ae46398d5b123a2f3a490c5c10406070456b8c8b1b5e0cfca5d94c317e121562a484fe8b83080c0e082d701fa) (q (ReplayFast.packedGroup 6 0x54c604680930a494d36755934caa5f0e9c14d83acaa5b05d41d4552b87b60fd2a94c73d05265352a90c1050179547e328844b0ce954760cb81f2800303d4000551b8cfa19dc3288462aa3319dca8bc7250e3a0e9aa89c28b049554360cc81970561542e34b8728aa0f0ecc15a53798e7a1a8a951ce0f26f11d2e3a592a2a5c7117c97154e18b2a166487d54b182b218729bcd083296200ba7f0c12b03e13f661b490fa9f4700bc0de8f189f434a4c6c04f9b86ba49627ccc2eb07e93e5e22585970b793e56047809107a93aa67548fa105da3e6275acfd91d6a3e5275bd37905bd3a9e7538fdb1d6e0bc47cb4ec38126538275dc1bd029e07c2756cead1fc23b0c1778fa29d5b3ab417582f11d753ab675682ed1f35377e0df8ddeaa0b0c8c19486d4aa070c8c16f54ff80aa19d2a7ec23b05c953ee1af8382a9ef0b0417954f5842643eaa79c2c123ad5386206802ea907520c60985e5184d520e2f194828f77142c3dd54db823605c2a3ad47514dd525e20c84fc8e971d2c2f3949683130e940c483ac836f06dc0f6820b02695346277851ea98316740df94c12987215430554c18c0a181c27f81bf215950b6114942d1a7d52d60dd8606a9634d940a894a5837a04d40c181eca92f2e845d385e31761525639e93fd0e5152162059432843308640ce54838bce3032a3dc3a9025e1ca2a3acb0705822df2a36c49d096e391aa24c6770e4a0e02a1cc14f005d2a4e54c85e3152550ce1b08363005d4b8e22592e2a7fb0d9c9fe540395422b5c2f08ab8a7fb0da401752e382ca4b8a9d4c60f0c094b8e971838706c200ba9d1c1e5025a06729c1c1650711092612482e6a6cb420c01781510b714d8e0f981f1045643ea9adc0b70a454c260ab8388a54b1c9c1d252a3a6122f3a62ec92d18ca31cc2f08c8a925b24b42f285e318b904a6094812b0e5147a69b185b8a2b70da41d250f3845a4d9285cc215041e07b27d6c1ef031a07c27c8c64f1ef53dd62af870c9bf715747ba4ddf8b3a181a695c64f05aa1b5469581c11bf61d6c1e94d2b9bbe34aa64fc56729de327a7bac42b0bc241326efc2d5016e34ce13583089a5f1d5c3944d2b85aa193c36c86d50a963e4427e4bd997b217942ec8cba97b334ac2ef8cac97a31aac35a8b7697971ad454f4b2d856e2cb2597c1c10c152cb626a86ca95f32b7c12a8b7895ab102c2454ad396fe1adc59446ad8d5a36fa560d3a70e812ace39e869e950325841c046a5886a1a92533c63f22b5298636f90b8936b2b8c12a8b7e936336049d98d2690bf0fac0dc83d08d4b10c46544421886a108230fce59192910862188c9e836b18fc0da42298b0a50ca0c0c6a90dbe4d6a07ec85f0ba61a9407e861f1b4a0604393834d06be2d941bb813726ee16e46a041818d4a187c07e82291a5e361442f8da1159e36941db8ac116ca10845f494b7030205646d18c85056e43cc0f94421936a26c40e88731069e51041bb83750b02093c1298d670842177c6888f1b19a9217e35280fd0c3e36948f78d668c3f1a9407e861f1b72217c430c5dd1ae5217e30f86a501fa35cc07e86a50c3e47bc6dc47598c861b1a30fc61f045203f4352875906ca0d7c3938861218e51045ea461f8c3e29843ac80fd0d4a217c1148a67218e2f54272834f0ba6179c1bb8cbf026e3c6c2dc9521274633fa533cd5f0bba1392530c61f0eb21a9407e8bd910c32bd484285dd16a1217e114859515a91d6607e86a51aee2184393822901fa1a943ac8b7310be0d341bb81370b72174c6ca89378c222cbc8a348618d4a03f456d875910be36546bb91472962538242fc0fd0d4a2dcc1148595038234bc902860b069a2f423acc35f17b11a963ac86a506be217c5b48ad306ca520a42fc6a50e4e08a48f48a611bbe24dc114863f0eb21a941b2834d0e4e03f41db8861289229ec563885f15792986352835f0eb224dc1b28d32926f1d64352835f16da1c9c1148ad7069a2f2a3acc6a50e4e08a48f486a50eb224dc5308365069a0dd412a8a8094c324dc3ac8ae104521a943938f74926f1d64352835f16fa0d9457c47598452377c3ac863f0d4a0d941af834d0e4e24dc55994492546174c2ee85e727f924de3ac86a506ca0d7c49b8a670bba298249bc2291bbe1d64352836506be3eb459689369ee3174c8424ddf8d4a08a43938ad583824814311860b02b22b525e5c63f28911d663ac863f0d4a0d945e58a85158a1cdc6ef93a91599377e114834d0e4e311c0e0860b17a3188c9528ad497971d64114863f0d4a0d34393944895ab16f40f8851b0a011d6611486a506be1c9c44d88971bbe2d8c62381c10c16188c7b881590a011a96352875915aa2b4c11480fd17a2521256ad3830d4a1d6407e8861045234bc1db8ad5157a2b1c42f861f14f5217e42f81d11796421455285df1e362a6256ac6a5270608a41b8875917a2424c3a186b515a917fe32b85fea7071d6435294030d4a1d641148bd115ad40fe12a866c9ef351cc0174f2d83820f42352c6a51ef21d641148b471a5e2d3c5ad858b0bbe2c8478d952103523cb2352c2290eb22b04352903ea55f111c2de4f798eb22db45ecc22915830594534c3b507051d665348759255e17747bc822915824fa45e88bd894d31d6495785e70bba174c7bc8a6904524e0c9feca9529d2056478d90e10b722a8c9d1c1a90b02) (ReplayFast.packedGroup 6 0x14748df559982260c2aacbc13f14615656528813f1a913e1e6a88f871b4956462f29590ab2733547c38cb0ab23179c6a0558f9aa256366ad958b8d52355aac4c24d2265352e35786b51a95561e6a786ab1aa9561608481f2ab0733649c58dacab03195436a4fbd8dbe3ef4970557f8caa1bbc36a557d87b641e41fa82b727b155ee36e8f3caaf30ce47905577858241b2abac2932ae71bbc32a87390d3d55c61f393e4aadf182c3c58604aadb095497a556b85a20f52ab4c6ef0d39460e00b9182aacf012c060556588b216da6fbc4f31c2529863588a6096eb016c6fb4b0386a60dda535ca6b16060b045ba4df780ba01846fb401f805a009400f80171ba5548635a8a528087010ca90500f8bc64cf27a3c0530b6d180e30183d49d23403c7a38e908257049c0958606a3470ebc8d1556381220cbca9d500f83b23a427ddd00f0d063eeaab0c4ef08394a9638f92a4aabf0cbc173448d8a82123277bc29305593bae35a92fc9d0f3bac7434875919604fc43a4eeb9dee07547754e919d3e074c7484f4783ae3d1a0b8c12102e1557612382dea35b084c1e591ac9c9f17c47274e6b9cd617c4732555b8bde0722aacc2472191000e3418002aaaf467c0d25555897e4632aa9c7310e5e2e8aaa7c53f29f155360e393a5802a4e92a6dc215038d2aa602a802f08962aa218bc317018d4e960158464a4c300b4015836f0821472e0ea8039013d462689782fd04951fae6cf8d4b0bc636d2006c5470826123a004c7eb08fa00240069102a243103442a45318a7a14c43184deb80ba017c1ca40c79bd6031a7e6c3951f9a01748c4479d8f3a1d942c694daa22f13cc3054aa582be0e22551caad154a47bc5514aa595462ab42ee8aa49553015413d4aa7955a2aa45558aa6a14750cc017814b07052aae137901c95532aa43578aaa954f2a9c35a8aaaa08309bc1c04ac18d6a2b0220dc7230c0e182c20d88549f9b0e441ca820502e13f1e0b2922c9f7b14243834f8d85261cf432a869e9f0b420c2db4f7f856e461a799c4fb0c093cc69d28a369e4318fcaa7866c9dc701547614ea9856e0bbc7544def80ca3c64096802e96570b6c16680fc8fef0824047811522411e3610481c6814710142998061011607fc3c687850fee44b43bd84e7228a06ac051432b81220cac07649bd823a07dc0d949b38dde55324d5c64f0da91a1630885d18ac218d22e7c27b055d11e61ee83f488ef093415842838caa477a140d0c70041081e0e080e38e4e0f4203ac2072146008403a80e30bba174c03280631106067c4de81372562261c39e88ae840f01d4071871f0ba6479c10340e3912e01d42e9806500c6038c851819f026e1cec0b6d2b11181038e03a871f132e174c8f387c280eb473c03a889701c6174438f872b0042241439c89e10e764e14460834f0d0a25d42c1847708f2208402c86331e0a087c11282830b9e05b414042838e76230439587212aa20e4447083d912fe0f4459589aa85030a0c140910f0b5201048a5497f8e421c7c0e091cb24091a1601085eb23ce3c1431945d1a39e4e1438f8f33239e01d4071872b136625d2071d1cf132d01d68e78997239e008439d8897120a1ce44f086111356185c30c860f0e561c7c34285d10b8a11dc4bf88c1069e4e1401085eb0332064c4ba8395270a1244460882100ca018c02c8281050601d46f78ee302760504930807280eb230441080e301c2019403180591e0a0894902878311c20fc43b783db00ea37ca2e8d1cf112e24149c2872b0e3e3ccc4ba8f210b063cc42e84f21a70a3ccc4ba88c10042038c070806900ce3f340cc81931e42481447083f107b63f1a798c71f239e4e1479988c1071e0a0c7984f33804201a42f591e71e0a428c7c64f31a39e225c38f802101c60384034801d002225d4798904107e2481485181691e413cc6410802101c6038403480630332064c790920511c20fc47c28e55222e44ca790c0691e0a210c09f8ef68d0b23049c280210c2226ac30780e301c201a403380652aa617ac4ba86851e663ef41c78f3107e2481478290a31efd1a162c1834f00ce01942e286851e41554e03480652042171479c48eda18e23b2798c06900ca3cc42e2900ea253040c1fe50f78a7608cc8944f2589aa1b4a6fac6cf09fd27160d59146937f0564a2249bd800e245c03480630ba6081c2678007122e114c76b8982937317ac91649b38b06172a4bfc9e100ce019479286831e8525ee24c904e923f15ec2684021804225fa45ac24d1cb1008601089b9123e25ec45a491f80ce00844dc8069138a1a8448f89b30e721bbc4df86a3137a1ad487b9084923f00846fa89b8804327143978743138a1acc48f86ab136619fc01091eeaa9317acaa4402180c600842e9820708a645ba4bdc06900ce01941d9897aaaa30d5c1ed8390aa9f3cf412682b70605553603480670d41552e6f3867aa1ef001c48f872301ca034c03480630ba6081c87b857b25fa107c265554988a648d2aa3c45325d51f0e10389750baa2712142c2330f860a12aa2c0b70a49378e07a8de29de3022c778511b80ba446a894c689225205baa4dd49b07f9550e135901caa8319d4a2792dcaa7f014c231553d82f20d8c1c1553b822a44d2a9cc2cd07a554de19f83f8aa6b13ac302551586d20d9c39e93250c9a138c96e951527f954ce027805303d5))))) (q (q (q (ReplayFast.packedGroup 6 0x41d44cd401b891e006c049808d0b9612fc292448f8126023429140318126023c2e78031091e39bc4bc8093011a1a64290841f139239d44cd4699939215544cd85d50be7184431845cb81be03442be448f93de25444e480df01a2024c04789f50af61584737809309be418c308899a8063006c06f8027091e25e400d85cb0c1e27244fa8031266a266c4a885d52581172e4eb85f30e72183c4e48979003611b406f80db0126023c4cd86270baa160c2e588c505261a7c391860a8b971cdc2e545f38e72173c4f789790036037c06d8091011e1a643ad899b0c4e381c2c1863f0126023c2f9913d0e4e182a2f9c8c50e6e0d5c38d45cfab5a275c4fa86a9233227921c6c2c11e790af691d953080d7099c1a5403b827e3a22018c0df004e121a00dc03113ca56e401d801b057a0ebc035826f1b8e0ad215ec01b1baa2394484803101ba009414b801b1baa036c04783f1057a23141ab83db0fda0ed4462873501ba036c00d8dd507e200c40128297253600ec0358093011e0ac479a826f13ae18f42f989af0e36160430542bd8062279215cc09301224c4a018c03b00d6006c2e78dd5011a0244749929b118a239402d80dd01a2024c0468091011e21c46ff890907b627d41a5833f1ea63f6c7ff8ebf20023cac15e82b90a66101407880310719173e6ea88e5075e0d74149924126f20acc15888710caa0ce412694f713dd006e00d8908857f190c36f82c10d8d006e00d803b00b601ac06f80dd01a2024c0468091011e27d440f887106960cfc2e789e50d52275cad689ef0dfa1b7c80390051fca3d5c7638e010a66101416082bb057e03c4018838d11ca3cbc1d094368b9f004c012873d05264c8c2e7481f93ea006c69989d70d522794149873d1286207c1ec913c903f006c6ec88e51136023404883f522660ce4163c24d0609006e163890913ea226c462808d0122207c00d83f5067e21c49ed83048037006c0138013011e0f6478c481f92120ce49e486ea858f24244fa88c501ba036c47283f107b60b1c87683db1136023c40f89a51ea5207e0468091067e207c43842c78076242446288e507b6037406d83f113ea226c06f80d1011a02444238dd11bba0cfc3828871058e3b4496f857a9bbb02340488fdb22963afc77282c69ba324241ed90ec934b226c0d589af25523fdc4bc481fab120c123f6cf5f0d063d3a3bbc4a50eed0a8e592844f2a61028e46782c1134900ee01d8df31c06374405195ad012227bc4f2887105461fb447282c1076637723f6cdd901450a8e01d8df31c0621c4ad689ef0146376447282c10546207c14d87ec8547023404882a31bc537ce6e3803a9bbb3ecc3418fe69ba3028c9e9803a814700ec6e380a29a6702340488d329b8f02340488d33032b0374068834a8147028c6e38dd11bfe37746ea80dd004a0a5c462889b10e24f6c0468091011e4efc15689390336063c0ca8ead03d612844238e951d0d37760468091060d37460518dc71bfe375406e8025052e0abc1268e051189371e01d80a30c9a1ce43a8869c903f02340488e190d471a8c6e382eb1b991a8e17682ef1c35028e01d95ad012602340418091011e1a8c40f88c513de2424375929b11ca37741ed8e091c62374472b8e3b1be60b0c16082c501ea14cc20281ff0242028c067910f09be445404c81b29bbb02440478e331caa382a154c2a90ced1a8e06e80250d460a5c14e901c8d4723146ee89e50c9a1ce43514ddd921202440478ddd07b6381e1e988e49c0b452c44d4e03811a02449594e019f721a0c8024ddd811a02447dd82a91bb937fe06e80db07e137761828ea710e1250e39089428077377401d4de3853a3ad26eec9d713ea1adc04089389bb3024404783e7286d00ee01d95ba8fdb0244717403b8cfe399439c95690fda275c4f789f50d6e37646ee89d712121bac01d4ddd85261a8c39283a49bb355a44f789d70cfe242437583b3007723940308093011a020c048808f118a4a6c1ed8dd11cae38246f98e310a66101409082c508fa1fa43b1803b007249ba3f6d5690fda27bc04980911c5e39246ec86c31ca537663f680931c92023c703875b2586393c4d74dd58122023c9144dc590d6279c16088dc8fdb55a473289d713de18fc6ea86dd13ea1adc362956913de37543ad92c3135e19fc0468533080a11f43f487ed0ef6441c6ee911909be37142f88dd91c520a6c14f8e211bc639026e2c08d011e38046e2829b053e37fc6f18e049bbb024c048808f1c0638e42f88e6e9bab023404886a105360a7c18288711baa37743618e199b9638641788e2c9bbb377472182f11c453756049808d012237547548e34aad31ce4735c6552ad13996add8e6b0e721d3c7324e5587763952735c08f1c16024c7354e6f8c1226ba732c0911c66024c7328e6f0d3a1b0c32a89eeab772794adcc9d70d5227d2735c6091cd626baadbc2672611379e22c8de72425432e184830b2196457aadac02b0b36536e30594db0c0951a6057830906160b4408b9469005d56cead882d11ba556c601781c51e3156be22384ef0a4956b6048809323253fbe22f8feeab570b5423895a98612042405d55a78ca6098c90955a5879a1ca2ad1c267060556861aa813906ed4526150819c90234524408559bab362d2aacfc4ed0da556765e88b6f0d5e2dc2acdc435167546fe38b83748a3b) (ReplayFast.packedGroup 6 0x193494243d780361aec69983d70d5e0374068834b0fda0cfc2e788a1058253dc83c824d104620e445648238cfa4074227892487af006c35786bb07ae219a3f6c8e911f64cd447345cf8036020c2e7893b207a24fa2e7c01b012e1fb41fe821b0d5e1aec041808d011e07bcad680df01ba024c0118013012205a42e786fd12d620ec09f8efc8b9f19342e793350cea245420f91268fdb1fb443f45cf90564cd441643d795464cd442942278036279c35789d88107089c1eb808310ca56b404b88e9109e23f447384df0bd6114ca7491fd104e1554a5443d78106006c35d89008107020c43295ad012e006c06f80d1012602342e7813702b2089c1eb84910d7615e4449894913ce21ac41f84df01364d442598ed8844f219406f80d1044e20ba1ebc5cf02b204dc04188652b5a025c06e80d101260234048834b07ae224c4a489e710d620fc26f809b1d823ae4175837a87af006c04b86af07ae2124429886706f6114ca5143d790ca56b419f86990122023c1bb837b227e3c041a6824d07b20f5c46489cb11ad1a66049808d111e21fc41284df01363b022e7c08d011e1f3441785cf0d3207ac10d88230f8e24c2411c82300351a663e6882f00361a6441f86bb105520be00d882f12621abcaa18924905f006c35986bb2a86277234cc0970f9a006c43295ad0b9e1a64411c6bb283a264a34cc931067e1a623e6c5eb24351a66486892907fa137c10d87cc8b9f219400d80df01a221ac35d8853044f0204113408390ca56b404b85ef01ba036c0688093011e375496a815f10720d2c1f8929b0b9e1a6430e882f01062a9c426882309be0f6c0d58f60905f23cc42746999baa006c46e86bb1141173ead6801b13ce1aec4464083812602441608083129222fc26f83db1fd9025e4178096857b055c30e40a38762485204bc2bd0146006c06e80d1012e1a644d392d50d76246c1da826f01020d2c15a40979baa006c06e80db01a2173cad692d5069620e41f8929b110a1aec44688a1012e020c4438852812f221c47340838582024c04680830122023c19f80971dea3f6a450cdd5110e2322446d5ad1252221e04083b52439025e1608fdf1ea23ca47598fdb09b207fc090809707ba0f6c88d48859202237445f89e71cb621aa41cc3b106ba41023d7c2c123c9173e4d085cf00361ebc2f18093011e1824305860f0b0218c42d48561086a273a15ec093011e20e4442860b0b020a8c15e89a0910b028c34c826f110920e642c801a8f5f20e400d40a3811a008c009808f01461ebc41781ef02d1205e40b801a910b006c34c89a7203a1abc4d1487d8766216e14982b0905f4aa4417801a8f5f028c00d802300261ebc0b492a9105f1a644d386bb0d5e246caa389a28f5f028c10d81370036024c048808f02b21ebc30585810e4e0f54417887d0546216a43ed13f0a41216e00d8859043621d442d90c7241a257a417c01b10b2224c3f6887f110e158443e47afa53e47ec4ab40a3814620bc3d7487d8c72221a417c01b105e21d64e090c7132520be00d92a910b220bc10d91ef10b726048ee893e90b321642ec85e3130121664aa85dd12bd20f600d86b90d76273a41ac01b12621ad4491482fa552006c049808f0c1616044179531089e268441a82bc9073270435a89b6906b421c35a9376905f023c0498609011a42a429147af8f5e028a40fc24d21011ebe10d801b01be034434c89a70d761abc48d89a301024cd44a08227133a4a7c8ee42278bd6114c2bd84d28147006c046808f03d6089c44288351cfe1a644d395ad0d761abc48d89a30c9a3dec42e80a30f5e376445947afa56204fc90189568ee717644c64227a552023404781eb0036089c4d087730d6a222c41c813f136e49244c24773811a023c0f588930ee620fa113d2a9011a023c0f58227112620fc4b88773827e27049248992844f56b4954808d011e07ac00d80df01ba1abc11386fd107627644b5888d1cfe1f34361813f1d15089e954801b011a023c0f582270ee61ebc43c88c711d604fc9588dd911411ebe00d808d011e07ac35d864d044e1dcc06e80d11ef60d2c3d787ed10fa212443f8081067e026c74e8dcd1d1e449474047af80364aa43d7881790b240f442d47af80361abc9548f0107b21bac43a881e8ee74aa44a2882e844f193400d86bb2b5a4aa4046808f03d6024c04180911b8e20f44128817105e20ac1a88f7b01024cd4411882d05824a4c8eb820106ee050409d81b30f5244543d287730f5e01cc7088e351b961364079850b019e089c19094a69b8f193473f8dc706a239fcad692a91ef637441608fc912d937469548fc910b1371ead6888f1ef60b0442449cb88a6528246ac86b1b8a23544a449a5811a023c0f5883f1b8a39fa4d0c01b12e21ad44b3448f8036123c4e786af1395123e247801a928b40f441948f3904e23f447988e9118e23e616088d491b302340488e9291ab024c0468091011e026c75c8e8d09be06ac46c47cd8126023404787cd11aa3d340ec8e9691ab024c046808f0f9a3bb2432c4592a61207e1bb835106f6235c9f385208fdb006c44986b50d761abc445887d266a223234cc01b134e1ad44d045cf8036252435a89448b97006c47c86b51201148600d88d50d6a2372247c6ab0d6a2772018c01b10d61ad4432401b939200c495489af003625442e789ef09be)) (q (ReplayFast.packedGroup 6 0x4c543e287ef0f7e0c7c29d852d20320314202902710fa3b3481a80f70006127400440c5a1ee127481a40038d02406400d880b03ea032c062850b2056045c2b680c908fa1014813853f0a3245742bc8fc3098e000c72640c9822e07d400d8007094a1adc72682a1054e3f0c7d4823300724c543de876d04b20bbc7f583232246458c8139033080a03240fe8f3902fe3e0a2b6c0cb0dd9142e06280cb10161fe437f849d0dd215b42b7847d08fe1b04283850b0c320ffc813885520651a0624b868089471c7c49e449991e61264251849b092a397a479c8f31c3212bc2538e669c33410c25a8e5c91e723cc82247e38e3a1c943f14e118e861c3c389866b06ee107c09b85ba96fb1d0438792f896ab2d545be4e0b8c6217d4704c55509aa147a703c33b0dce1c22702c33926e1380e20f90c296d317746904b5596d2431c5aa4e0189a645e42684df38b2a26fa6f1d30d232e16e26eec4430b6d374614782930df937361d3926307a1372e39d94bb06ca0f9c93b4dc787d20f4a6e2c34725bd20d691a883523e5357607d90fc9a670f6c780880faaa2203c83c48f391e64162686c3311f7e0f3a67cc13f03b5327e2a2857c98d7026c17c4aa78dde46ea1bcc35106f10cc61988296862f08dc18b49e78c7a4aea4eec1d30c6527662b0870c87f70fec4e7c3d90eb918be386862f07f9270636e8703259a1d724dbd1bf0cd9222e45c8723222d1a5e445869e8d230a4c34b8691048a0dba4d3d37f196e10b467c49a38bb617ca4d0c59509e655bc2de48ad8c9e22e443592ed0476013417f88ac8fd3113c33e453980d25212240c029005a485c8ff8466829f05840a785fe88f7041c05f40c98a721714240406f8fd21dc423d80c900dd085e10b833107e1267629f84fc932707bc02581ec9303014402681f081b7034406d822e92e30d747cd8f7892db049c0e44209824e08240e4495f809602ea3f1c41709151e0664f94ef1a191ab636c83090a961e0218ec31d0fc61ab435c86b31b651ab63f18dbb0cc21f8c3564957805a0b7c172832f0aad255632e88b892930ed4984494785aa0c224a2c5610e0d09ce0b082729283165ca94493baa82513c4dd92dd281d24c6a1983869253116c2de43b186ba0ec40ad8384924b1cbc6ae492386920aba48ac267234509ce1398878921b2b8c56b85611559240604985492501221e4438ec51d5e0bac75e48fd842a3c5a47dc3651fb123ce24c84ab1cd123ae26f85f891d31aa4383423980ce08e2473c6df11bb1ac438348d7889a16fa46ac0fd11970d3c77d91da91930b7496e919c918f17649d948bf883e4f0245dc2d50db122e627986d8916709cc0b38386915b02e406b810b0afe0b82450c02f21064aba449c0d3123204547718522911f147c292810b017122361048eb729f6049ca45488b8e4a1c741d24887910e3f8c1778fa6910f0bc41768f9c8ad30ca41a5431d863a3a8c2b48cf0910b02340598fa290ff13b48dd487d8a364a5243cc35f070d08e611c883e90eb17742f18c6a868b0ba41a2452d8a5a124c8b9486b8c9e19ea429c11710a51a6e3aa87288d271a4c34d87288d231a44a8548678a0e4272429c3292269213e12382e6909b085c0bc484980ce0e7c3948411025e420c2cf478781120c643c3483f8822496a41ec683050d20ee0bb83a6906b1464aa7482f815607ca416c5b923ce48fa24cc4991cc2127c826449989261264739482b80f2134a413cc850bc631ba412ce911d0511ce23982b4904731cc512813f162d205e74288171d223bca40bc3f31d223bfa340c4010d01173e3d08db483d307a42e7469981e24a822e7c04b02d1172e029816882e705cc09a452187aa084c1e7448f8e520f1c36c41c78262071a231c49f0926398a1ebc4a920b1089e12f91da8077190c9554031852e0aba011c1650c39006e00d8023091e20f441a803b0d6a02040188dd5076a14842e5806b04fa0a4c45c87312aa101ae06e80d1056201ac15940318046172c011801b00761ad4445883d106a020424780dd01a2004c0128227006209ec1a5833f055e09f414988b9069e1cc484283fd06ee174c10d813721b60e52113c023107a20d400d803b0d6a0204247808d0122089c126830506720fd41ec86eb0a420f6c43e88b8844f008c048808f226614841ba834d07a9025e332871a8107069c8d8819e807721d400d4023812e03740688093011a0244ad680831a660f5c283822713ce21ac26f802311aa371441f8eb908c6224c01d82f106963f7a231ce3f110900ee69982272b5a020c1eb809713ce137c011913311b9008e43589710126023401180131baa03f44498169107e026c01d422787ae34cc04180dd01a2089c2e7834b1bb2025cad685071baa03f434c801b09be1abc411864d102e118a411c96b11763fdc41d446389be141c01380130e721a7c36e86c50e2e0dd41268679277e118a34cc84910f20cfc34c48178126407433a829b083e3fe438285108fdb3bec80e477385260aca2e7c01b010634cc1eb82270b9e0374068834b0ee60b0440b4773812e137c04980910d921c047ef45cf919640f44664227ab5a089c04b808312da006c975841f0ee64cf21ebd5ad00360f5c4f38947044e1aec99a892887af56b404b85ef011a009c1eb89490b9e24c4227938e8b9f020c4b8809700361acc2f289dd267a) (q (ReplayFast.packedGroup 6 0x3cdca7d80f91ff649f414c8fe91f8203ec758901281f7083419383f106ba1cec1d440f99e0e3b2c01b80851e6e53ec1b880f501f208ec70f927b21920cbc7e080e7061a404c8188205071e03ec7ad81d7023645f488940fb9e0e3cdc08d805b29f6072c88d85370a7a03ea07ccecb1e0e03c402d94fb06e23fa407c81d71eb61e34098838281f740b4300902481f30bb407a8f07006e3cdc08d919081df016c02680ef017103c67838f371f02016ca7d837107120e0c393872101e23b2c02680ef04ce02e2078c1f9023600dc0ec80f30286442c07887930efa02741748e2907e903c60fd811b0286442c3c783f30f323fec8d782991f8103be02d81071f023c1c0828e4b006604247fd80ef29f60dc40788f37236a3d6c08e81d303ee050c885879507e61dd480987d3042e3f02078c107020a05ac0ce40c3838e0e5c0708533286501ce22094d080b70e0c1b1838903a23c1c1b8826704da01cc3c780c300b6018c086817f053a38b405e8f37011a046c4b080f1202e00fc0a140f1a05e3f0479b81970a721104815901f128612842e186831981030e039876f0712099c1c183630e4e4394a7d8f071f02030c7258063053a38b47e0808d008625844ab81ed1fd2494c79b8eb1202653d427787530c09030e01980f922c101ce87281d11e0e0dc40398f810186392c01980f922c21dc488481430236047479b92531eb5030e888838904da099c1c1836329f6018c14e82a71c5a3f048178ffb011a010c188896112ae3fa411b883d203e14e4209851e80e744441c4826d04ce0e0c1b194fb1e0e016c031817f053a0a9c7168f371f8240bc7fd808d0086079402e811b062225844ab8f5b07fe3fa404382370ebe20f401f8e2480b70e0c1b1838903a253ec78383711c96016c01980fb1e6e046c0a1878f0f2a1dd48b080730a56030c07880071ff63b2c93e8299011a3fa47e08e2f12c103ee872925321ca53ec94d80651e0e3d6c08e80870066016c1c18363071208f40e8837102861e3c3c880f101f63b2c7fd804d053249f40178fc11fd238be1ff92a68f233c1c1b8803303a23d6c08e8791028538b676594fb1e0e0dc40e8838907061c9c3908e2d1e6e05fc0f94e2d854e3fec714c11b01ea00dc0a1878f0f261e643be809d05da3fa470f95591f8246bc8094e25a03e14e480b4003a06e3ea4815902100063f0a3eac7d5289a4b72711c2d51355388639385970b3225848f5478b82661e2c2dc4e1b8e421c9434f4e19816e4e3a41ac5eb10693846ac4901c9bcb152c3bf4d1585a61974a894d038d52491c9738cd9883e533a64fd5650e46484a620c5db0b1618448734c298bd6235a5c0c6dd10392df62f5923696b744fc5114ae587b2435a473c56711cd2b4e0d586e88c5716140d592730b5618ac8784a0ba5622e22163c095058d277e8bf85d31c2126f6227919c927b135455348fd8d722df2479c63b11e523ee9ce830491e7107c33d487d883e52ba405c44f10d5200e2a584fc8ff3135436b47ef8f360c123eac7d50ce91e7e008801d00c61e7a3f2c9250e851f564dd82770cf91f165728a0b027e2e023cfc16903451e0612d8269005d1db662186af18811bb661586af18511ba61ed91808d7f4e5456946898e4a0da44ef468189e6148a2b7c223253915b69d294da8a9f36bc78e8a5e89774e4452a4005a3020efc002879f22310e6e39287210e4e091c120955f0d3d0e5e09881cc84871c9439085eb09160e5c12194d4872f0e5c03485eb090e037c1ce90770a9a122ca6985d30e421c9c236875d0a9e24a48dd85bd083e117c027839b0976337466a8cd91dd6336a25dc4bb1b5a34646d28daf0c7e1adca1844bb897615b46d18d670d7634822b6c56f0abe4fc46d544bb9a224fc468a439b8ba60e6c2b684bb0e5e15e62c59290897712ec6828d0319fe1aec97e44bb8aba15bc6ba86bb097515be35c84ba8adb15b46838c7b276a15749b0821b03e6290a2b6c61128c243d4694439b873633bc6638ee719510e6e2e987250e421a7c1cd90c7210a2e8a1cbc0690bd6121c06f839d0a9a534c39087270eba153c49485eb20ee121c2a691f301d20364075872700d216f42a7841f08be0e5a2a7c0e901d6037c70793fd07e10e760a6815d005d0e5e2f585b508ca0154024804f0a9e23ec1cb839d1f5a08bc0ce454f8ba60fc41af83c707920c247d6854f0f02200c5248acd249a343a2a7cd851b1a2d6c6c59491158d118e24e84628a6713bcada452d81e6472a239c02908e5000610080008a3b14cc99f43a1822e327a10bc3a1042d146608b85688a170ed4adb432b83a626f2104c0670655078e0f18208839f08440e7447f8216147223ec36928f511ce00a94c0868b049c9d1431f82b247a20ffc36728e507d6054900a82e3102c20a85bc82df41dc8c6852282071b4c36c854f1bc9033623982b28197041c06640c98c0223f2062c05121c500160ff8170800708cc0b787c50fca1fbc344853b000a3b34001849108fe40d437f91ef0d7d0016064823302de1f143f787bf0d120c7c29d80f72206142c81a4003846605bc3e287ef0d1214b480c87bf0faa1ef43b6831f049a09f406590270a360024330810302120314001800505d20962081cffd0556040c38183450085032e20280c481931a2436e827d08da3892004c04f081a146c23240038d12) (ReplayFast.packedGroup 6 0x2246a8291a08eb71d6c1e591168eb713cc3ad86d6911348246fb872309e622e48d686088d4b32e43528ce49107001c11b8f33005d22061f3944a90f71ca4436c0071d49210e5d18b1d144e3fdc6554831ab2e32e2410c14b10350a0e37782829037001c54047df800e09744b0865b04791f0e666879f8dde55a483b91ba8f23303c2ec8c0c8b8f0b4405b85c7081e106429245c7800e3e8c01783cb1fc111de0038dfd240a0b4411b43a3888e16da140c00702c250e20b6c295156505a63218a6081cb09d4a2440d384ea0c2a034c16500b247aa033c16523d61c9c2dc406582ca16f2031c5ef09f9016639385bc806b09bc8ed402187b63e6483c401d82ca16fa003c0590766001a008c6df16a9001e0038011050224d2008c011049a00840b68059076a00740b68021002200d402c83b5049a01a403185eb099e107c032914b112d01968a5889124e2222201ac059076a093400e806900c611da00ed14b11010046010816d00b2019c0328063003a004406983a301ca0ed415780351f1e114c4ba81692286421223bc5eb259d03961d1802102da11dc4b7896312ea1ad4072447780b20ed403280630bd6067c09b85c7256a11da2e3c13700d2018c26785b30b8e2244a2089f08b8f4ac444b86b511110e8e10d88ed00ce018c9b682ae81cb4ad44ba40d381a64cac010897500ca018c2f58159033e086c1fe88ec81a700840b680e501a601a403185c707461cc44b787430d6a1abc4b1954312d1171e01a8f58874717ac78d891e83d327044a24075816e0c2a010c059076a0e8c2c1816d0e6e07a42d0805900421f0c03a87910326066414089f1112e0d3c2e389e10f3e253494792c713a627ac91d919c8f3f225c1a7924b258e27ac4de89d310da3962140c28107451e462d087c30b0601a4031923b099d171e034806713664c8c4f581b513a511de95888968747265c0b68731131e11dc1d1898688ef05b439892d087471ce43a186b5264a260a0f4c16d03d220c402c83b51fee220a0f4c1e923e205b20f4c16d108601641da8ff7112d05b64578021218e2302070d42b0b51016602c816d00420384863895281c3171c07080d300ca018c2f58791034a0564117416d80b2171c4ba85eb0f2204dc0af889702da057c44b81371d9244fc470405991da07a402c889707460194031847702ae4dbc0ce4477804223b40f48059112e0e8c78283f68747019c03283d9074623041ed88e129f6206c09b81570352210c7a5802083d300843ef85e300b207a4993872b243d07a68f7888280b30194031837103d204dc03a81a30ba60164598806700ca018c1d4834d08ed016647681e900ca018c09b819d0436019c43d88ed03d2018c0328137004206740d185d3043618cc4cb879f0c32185c0a08059118111de23b837480b3208402c83f707fa0f846ae47df8fbe487a3cfc06900ca018c6f885c51c8d07a60f492ad004107a647685c7114a0dc42d0849100ca018c00e8997034a068c3cf821b03d207443e18e4d1d9a526c73848a58ba647ec4cb9249004121ee8f083a28b8f171c9c2800700ca018c0d285d323de245a414c1650b7a1c9c1c145c796f64e1400385c7114a21ec7b887908b8f171c20f806700ca128c07080d31221171e47689050b8e019403383a307b2086c1fb88ec8b8f4e1403280630b8e069455e8f6f0b6a05640108f7d044620a255ec5d327c5241655e8007114a019403181a310f64e1439889050e8921ee09b815f256221ea55ec007270a3dc445249119b8608ba482c9050bca177c4a94905922e176448848ed804223b44824aaf8dbe1c1a54cc453233925ee32a86ef2689229e16e83d490cf014c575484985aa48441e98725107b1d448ef48138b2a42223efc72f0e6222ba3e9ccdd0d6e36ba3d2c9c51b291e662ae89a28f2b188c3cb446388c639dc4bd905a8f23018c03281a28f1f2af42ef8a988f1b1b4c36c832f2ab91e0e26a841c8eeb135483a44638fbe118c73647718ee2302c2b08c1a8ee315742b38c1e8c2b09343f445fd825216cc06245cb955e2af42ec8ab08b871bfc382900c8a7b314c35b8c1c892f36dc6dc938d1b810f5e24b83d68a77414482f849320cd14ae6408c890c2231e21cfc39f047a2122042c08501163a5a250c5fd0a92525a1f8c3cf21f50e3e84185bc862710d428b431189065082186c39d0b7508f639482378b3a166c0174217980632641ed8c52841b204c2e5867a840b176498142019176152c8ef41f9a10e36bc6c185d51ab507de6318a2f0446336a0e3c65d05a61b520bfc2d5060d050e70f91010749046e2a58df4820f167409a410584260f240e340fb81aa03a42be40f98cb619741ce40f58afe229c90440f18bca178c54c40ef80ba017c793405ba0d21c0480440019e0e016ca7d80f1236a3d6c032837121ca0e241c1929b06c600047fd912f24fa0a647658fe91f8200dc0eb823700be03bc1ff896081df0474043861480030e24133838301e2000480987210e4e0e24783805b29f646d47ad811d06e203bcaac8ecb1fd200dc0eb80f505da4642000c3891e0e016ca7d80f1236a3d6c08e808706e20c4c10092d301de3b2c01b81d701ea00047f48e1f24f63f04197805f2062050c3c787930f4a1e0c8e1877d036614ec812809f0bde219c80f40f181e20e2413380ee81e30e241338f0701e2)))) (q (q (ReplayFast.packedGroup 6 0x2ca441e80fd19de02dc75d827325fa107c2d58137134d09ce0038273016e0d7c18e82670e7217fc18485c70e5126ce2d485ab083e04dc4d38aa1132f095419f93e905e652e45d8483d86be20f4550833f0b5604dc3e3838704360934a0281f2907b02dc13982d51d763914436883c930f45fc66247af9e022a82210d0c719850ee683b86a687270e4c67242c3827e43a20a7c421029e25d4161898719e232e46328cdd0772183c3d38cc70c6618c488692492182086c2aa8a31026e107c0f9857f2496025467787af15410ee665c8cdd132e2ec43d3873b13662a8466390c107721ccc67589cf22f61d724e7c33f0dba1bbc2e08cef0cd253da1dcc73b1e0243042c183d90eba1b742e080e10cd20ee483649b3932e2ec46638cb92492430409b841f134e20c497d8b28934f492c8fa8e7a932f0d5c374907903520adc303888b198e16045338cee930f261c4cb872f1989265e4c38cb7243e336a4c3c7a7130d263e36e89ce930f45fc4ba42c392ea244c1618cb6922725d44898cf1134e4cdca3c4913922632a466e928f198d260e66a8ce5218e32fa4bac3bd1961254e21a91f90b9124d6a418c1c925b2ca47cf8aa0921f4cf420f8e0a91c302dcaa281f109aa53323c8c1a9056e475a2e6c255136d12ee1ed8f008873305435a8c1a87872714663414f829e0efe65b8cb1058732e435a87430e5e32aa0a7c3bf029e332c6688cd3199e1ad495a8ba508723a6c58f824d06ba0e1c95b8cc8829f10841df82c30b0a0ef43c88497063a17e431f814f19e20f0c5d8829309762a8419f82c129ee1b1c126866904aa1b742d68b291c3604dc1d7838489770a4c39c8585122a1afc25d8e1b0d4211b466e83b30752331c3d3816b0c22173225dc00700361be437d91330cd216b409b883121e6492a1e1c35707b624b4949824d1542452c1338b28829f001c18e87390cfe18fc00d86b5000a2ebc14988e10d7e0d741d78915074a2a7c1ec82c107861b1c0d586dd029e12ea470d49319b51e4616183bf08420ef44878cef1d360934632892d17624bf420f879123462ca447085a706ed23862c288e10b5524b61ab83db20f21ba494982b703562a84518891f816e0c2248bd5790e11243e48783bd12271e9c8bf4439887224168fc8742887345642d3917e877b33941de8393a3de32fa002c35707b61cc4aa8903d000a0e4a210c43918290efe1618421077e334466986b5120a463c492490597b21d021dfc2c3084210e41df831d2ad255cc32a8aa70dde42ec14982b70bf241e4476cbaf0d6a2ec22fccc630d6a31921dfc5850586108421c85f90e7623b44828ceb0caa2a9c37786d509aa0adc2fa860f0eba0f641df871725ae1e42482c905121f4cdc3a34905920a45fc76d91590e86169c8fc4905a2fe178c66b8e3f122e06ac51548ed887217e42c29245049a3b5c3c892470e66331a470c24d026e028c594825510622a8473d954500ea045c9cc479186a2468c59445f98b0a17e43c888e118ca1cc4496874091c341e415b92b52afe33aa3c8cbab17621ce432a8aa70dde1b5426a82b70bea183c3ae874b07b21d0438983be8bf3161431e85f906ae3be22fccbb10e5a1d042ec8ba28873306c60e879122fd10866658c1508422ea421c8cdf077a001c55384ed09aa1bbc32a86d50e76161448b85f50b564cf40d481ab0c1e04dc20f8a2d0eba0fbc932891903d910e6672927511c1108667283bd2109053e97d814f0d3d0ef667285d9197d0b0e1618ca9194e326c65186b511da1cbc64e42c388420ef46568c0d122632d465b890f196232e426f890519661ce462b86b509be3bac8e39105084e10e416282c30dba1b8448f8935211a17e438c860f139e0f0249ac1ad035e443a48fc56506821c32482d2e1196d0ef62108905123e24d46688ced19e218fc26f8585086a16a497e908d238e1cfc1de49358842241448f8435126a334c7758cce926b1084482891f086a254c24b84df126a44124a9c43525fa25d467749358dfe144248fcce119ca338c66584df0b0a42340d481ab145a33542f1929723ba473409b821b012a07aa482cc19182a306c60e86b51a71231e8988ce71dd633aa210c6c1120a19fc463891f084232a46538c55126a2e7a210c91f120a231c33f86c1084232dc65c8c57174224d63988d32923f30342108c0a918f1bbc32a873905261a9c84e86d288431084482891f126a334c4638cba926b06a448b491f8352332c48bc6ef0caa3c948e24905863a247c18e8917063a254c482893492eb4bcc95d4935886a24d2482c435226233346758585120a16a24b7d56912d3427455349058bb23302210c421213a24146548ca71936328c35a88ed0e5a1cc46528b9f0caa1bbc1499344920b108484e95691209258e3d38740920b108418e8917063a24146748ce3134e4b9a482c4d5120a10d4403913119ad254e18e8ce504fe337a4a6c583264124d69738ce888432a9c18e8421123f32a464d8ca50e5a23b62e48ca088432a9c4768ccb195a33446668421226123b6553831d08c2241455388ed122f32e413f8cb291db10d4476874f0da618ec95d4905863a24146584911886a44c2482cce519be238639688e091db414c82585f11ec9238665f8ce50bb21d02460c2d528b622ea457c45f261616f2452c0c125b201344354207840e2cba44bc727165d) (q (ReplayFast.packedGroup 6 0x53c0b280090c1e16e42e9817119e233749608ca9030f278c9578c0d168d05c60a78165291e16e2037cb29163a1ebc690400980de1cec0a78009063a0a4cab984971282260c0ac91e7076616f420f926f049a0ab4158810f030e383c1d4831f02e2250a084c4471b850026450814f0012065c084815923ce48b42df8599080208c412288bf8f5e55b43c785dd15291ebe9cf8b208803053c2cb85990801042645081970012053c0ac91e7245a16fc2cc85970212053c200c1590665065e6728cd5066200fe2ee8cbe801301bc450814f0ba605641988009007e16542cc810984621d1c0848b28807f2284037873b0ba6053c0ac83310012278c9578bd91a6500262e980091aba00fc3a3810999c226da01fc14f0b2e16642ca815926c602c44d38197029e165c245803e8013053c6e1841f0012181426a874719e232a44038cdc8013053c6e1841f02b20424004874725fa33ba004c73b0caa2a9c394800906d24d8a198c74719c904263a3897519e101be0a7815902121c7c2ca859926c6165c391806f063a10e4a6a828d134e02cc02780b112de16fc24b85d3125a17e447683db210a1ebc678406f829e0564084871f0b2a16649b185970e4e1c8c03783310b7e002402789a708ca08c455384010b8a1a46146931a8b8b4254880875c880308e4a6a43a1834e068c11581788663053c084833100de02cc4d385970e461c7c6f843318ba60cc43a38c1d18ca33c45d884bb15410cc6450814f021216542e98d5d00de165c2cc815926c602c44d38197a6c602c42e98781051a4c6c15b9287066207b4217819705550cc60d4874723ae3072037c14f114237f408485970b3216540ac806f0b7e0cc4199c465009e4d8a037c5990b2a05640378331953a08c605b936280df165c2458a9d007f16c42cc859502b24d8c05889a704620cc40f6842f1eba065c0c1903920463c2480d8087023a394479d8b750802171401f876300dd0cc62cb85990b2a1c8c38f94e129ea039c074875d09fa1bf416986d8821322840848333029e05642de873924c2107c8f385d3074210e41c985f90d7e1a4423288ed117e45dc1988e1f2afe2a6c24b48bf816e3eb40d486e88d231ce49308015009e015402481f306620ad434892690eb90e864508109029e479c2e98dfd0742231c39c8159249608b411588bf00ea247c9348a810df21d7245fc8bf0b790e860a788a11bfa04240ac85bd0e7249848c18465002a0e82199c14f02b216f439c9261083e479c2e98199066607cc0048aa7118e10e424b892d0d7e2a6e9378ce104aa2f2a496cc5f1752396c54d48c79bfa1d1c122c92d1839066e670913282132284084814f0e3a066c8f3831d1bfa05642de8ad520462a74122824d118e00b41ff8c171f7e0a5c1a38302982f3f1487b87492075231e18f8fbf123e460c2328297009e0d1c182431faa1a0ac4925807708c9066e8f3831d1bfa05642de841f0332066c122824d153a492c0f68333063e460c015840d23e643ec0738297055e0bf436c8c17118e33c260bced725fa339a54ec24519c23b5c60b8ce918c22eac25d8a9c99c333845944333a3ce06640ac85bd24960c7c0278464848b36dc89992f5183904260a788a102b216f48f39261048a0424199833087430dbc699433185620ab4a86807b00ee0cc2199d261215601546fb827b08ca065c15980b724d220243ae8c1f0742152c2914109a4c206640cd8df703e60abc0278109066311949258e0e848b091414b833106661d72707c34b064e0ca43ae4dfd99ca4ad45d44df7a156015413d924b08c937d64d38df1851a5352450c14f198622826e9ccd70bba3302450c14f02ca16f45a3836106c6142c0b2894904da32d44508dd323e6035405e9362887310e460e4dd382ca228460c90e123e643ea6dbcb291dae2c8a6aec7471651250639189409a6716f4394841f1cf9338612a8aa09997335465f91471995337e518917f145d333e08480be873f52ec5d44007800e0e7a2fec0070bf90e3e003838e847b001c11e4237800e08da186c007061903e600380f8818b001c0624cc3800e38823c0c0070f010e76003839c8fab001c3ea4103800e040a344c0070d11232600388c89263001c4984901800e2402240c007090117fe00385fe92e3001c4b84885800e221241fc007107d32d60038ee290a7001c42948a1800e2282658c0072b6532ae0039494994f001cad849bb800e26ea652c00728d12aa60038aa89947001c7c24ca1800e558a64ec0071ba5326e003953a8fef001c3fb4c57800e428a49dc007127531560038fa2983f001c8794c1b800e4a8a60cc0071d8530560039364981b001ca194c0b800e4b8a5ecc00727f915c6003857092c3001c4b04b7b800e383a598c0071e312cbe003949e95d7001c8ff4abd800e4b72559c00725e12a06003915e94c3001c94149f1800e3c0a4f5c00723812786003915493a7001c8b649cf800e458a4d9c007213103b600380ec805f001c01749a7800e420a1dfd2b11761053e0a783be87f71b7438183fa930f0d7c1da924092eb44c46754913a2964ac441ec24d026e20c603a93f724950ef6126927084e721b48ef414f8f4e25d441e82730f4e053c2c1903d0b5604dc4188b29076a53ea139c7a7077a09cc41ec987198d09ce2c18913029e2c941de87a7207a33c46328cdd1366) (ReplayFast.packedGroup 6 0xc9e39e832706521a5a35fc3692a5918be35f862f1b461abc6cf8e3f16ca277c4764a2787ce4c724efc2930766020444082b12b1230fa083c1bf020d1afe35f88bf0d7e47bc6ba49978df61be4076493385a2315235fc62f1c7e1abc34286bf126618ba4a1c151071d24ce35d800905260ecc04082b1049a24cc4a18c0492670ecc35d800901021dcc19c93c9126525d68638b5092670ecc14986bb0012020415884e312821cf400d915b227a4a943c083671c36031471386fb125b307c0f946bf87661afa491c07f12451afe31795710d5e0f9c1b2931d07a2363c0d491471ae118be31786bf1b4623b43578d9f07663214149873d09c60d949f283a907b2006c040817505621e047808ace8d7f18bc35f88811b661cb43a288bf8bba35d2381c73b07ce24b46e546f38bfe08f235fc6af0d0a0eccab8862f8c5e22fc525462f8c5e1afc6d186af1b3d1afe35f862f8de618bc6d146f38d760024149873d09c61c0c61f86f316ca0d741d7893307511c0e38183af0e7a0a4c1ae83a507b2435c8638c768e071c0c1d9801b12ea260e4a084e305261cf403c807f17b20e941d483ed233d25d6149877305620ce41269413128744cc5884941890a1be49af4933803602041d8892b125f05d4017492b8516097415843b184da0ec2476ccd50d76368a45fd0c7147d1c0e8638c308de744cc12690cc8d7f18bc3578685a18e35c2317d0c71ae918a620f85612499125e0118cc287870a8418143b9816e07ba1d6ccc30b7108c611880b707250cc637886f301d90c7e37893110a8e46ea130c3b92375091693183ac83ef137c2c581ab0bf5053e59090c7163901be66b90c7198100fe20f813729c9002618f833100de2c9c0048a2f19e2338c495892f007e09840a78245063a49d444088ed27d21cc41a78a9f050633b41bb81b5026e04e409e914b245a07dc66d825119a20fdc863859107c246ac7e642458e864ad43968baf110233a2037c3311306091401f83b704c2053c037831d0d6a1afc440893317624fa48a592b11542094409b8283245a125c66987d30446435c1fe83e306821c1438086351e7a184c187406f80de0f9c39d87030786337459482230c5e26dc19c89c1049a338423888be87873b5c3a1872f11023302037c629136e093412a83c312722ec466e8aa12562088c09b83fd06720c0c185806f0b7e0b4402789a68c532ca495a8ae88787554c3a14331807e43540a74245801228c44a08a2c807f0c7c0048261029e00fc60e8cf119ba28c4a098685067e2a8448a8b2906a20ddc09b922d0786334a01fc03f04c200240a78331048a1ad48bf87430e1e1c44395872f0cd6303c65e841f2826088c86b923507b232ec4e093070c521c1a198ca2b218e289a01fc00919c6339466a803f066125067c5948d144d0cc6516833108023352496c7df27251c0e8bf87028803088c9b0870507f909862e9840104c1231e31d823c8803053c00485d31306337c2008cf10e073374663822323ba18cc9b094131952183c308870306720cfc3828cd31542165490488bf9e4233ba200c9830802523a43cc929005d1a166328cdd14620ef486b45f9868e0d2407643bd983a31941ed8bb0873f1ce4377875c872748b42dc859926c50cce3ab86da846348b42dc85bf0b32165c1994171851a4d12004c009029e08c407e839302e20e7c6718cf1198a336c66885dd0e5e162c308946f0bea24f4674439f863e08c4004814f072603f40b88159073e0ef466e8aa1198e334c2c586110bea13544cb8aa7165233ac45a8878877b053c0ac917f0ba617e42df8879083e0ef21cfcce519aa32fc66585dd035242141cf4393887208c40a781590c3a0e4c2e991e7245a16fc38f87270b32165c8c190e1107e11940d48387009e332c0f9821b0bf232a466e8cc70d0a334a450c6110c6917e635a88be8727053c0048159072645fc6548cdd198e4774960821b0c224ccc6694231846210e61228cf0863f41bc130cc5f18ca17e46908c588463053c00481590c3a08c405b922303e206a40de8ccb04c2174c8f385bf0b2e116c2e38781123d0986925821b22fe337466991b9198d08c60a7800902b2187411882610ba6479c2df871f0e4e16642cb841f2306119418f883f009e06a44a38ccb08721e566548cdd19a6331c7738cee88733bac210c4212b0509861308ca919ba334c66383bf8c224b02130d17f130508c60e08e170f2a2124280419b84c2269a0b8c4f31c2d03267028e7a80df16e44ef8137077d00260a794b1029e0024307806f130605642008cf10fa603246548561258218d42e9821b23ce16fc2cb81332a661192064c00902e201bc21c89830d7e053c0ac8401019216542cc8231033503260a78159063a479c2de8ddb0192107cab48ce10f5f49bc24b44018d6a091666d90c7198901be0b880090c1e053c4c18159048a16042ca85990266100466985f509aa01bc2e985bf083e4b9c97e8ceb154e33ba037ccdd00de30741a88cf125820dd4654823119c110060a7859502b216642cb87470ba616fc45f8231063f219c232424582b2183c8f385bd0ba6107c3a38cf119ba4b0465480c919c219c2064d24b016e42a47d680c926b5065e2798aa682e300240a7816502e20c7466192fb0b7216f46ed8b47076a25241b1894328420a4414e86f9183e08620b8c14f1986))) (q (ReplayFast.packedGroup 6 0x35d20e5c42b1a3904ae8428bf4810717fc34f40078036020c39d80070256193c8ce951f08be2f64394944f134d04ae003873b0106006c0958453121617ac33e82932a2a09c412f89708257020c003801b0256547c138825f134e1cec6ae8bd9099104ae00d8007010619f4225845f17b22a0456a845907661ceca27867719aa0e746688175051e545c2ba83ef07ce09240e58c5901da04aca4c87510ea6154a095c3b318b205d46fb812b045e45220e5c0830cee0ecc0038cd502ea545c1f3867d08be006ca2789a708962f641ce813503520fbc1ec8a811c0a0f040e58c150ba62c9c9eb87450e5e44e461943c18106001c5408e05076619dc66a81752a2e1cec668828f07ce092433e844b0036513c1ce845f134e2f6409a81a907b211642ba8b27071637dc5d480c10ba6318437683f726a20f043b68f371fd23b2c17591bc8ddb346c4ef90c7191113261ce81750e5254bc09a867307de0f9c9138dc3039511f63398cde800f020c00d80070c9e476c8ce8f7b289e09c4327873b08fa0da411e8729025200ac1d981750d7e0e9c14e94672192068c4d591930dea13f422785ec88fb193c6cb40078106381400343998e5e1cb45a9412b8fde0e62003c3b308fa1cec041812b0102001c126826b09920da40ba83a707ce1dc420f867302521ca40d185810ba642045aa85a90dda29945a4957716111dc626483690e760ecc0ba83a707ce0fbc35f828f0056020c23e812b000e09ac126808122de174c33a87230c76318c5358135033a42045aa8b3508e61dc259acf0f18be04548d34a6b810611f41d9812b000e09ac39d808109920da435f828f02ea0e9c1f7867518c618ec015916f0ba60f9c09b812726a22d5420d87718ee21b2c53586af166a29b2631c01b1b6d13260418e2d0255001e041812b0fd21cec003872308fa020467383b305620a3c14586511c5a376c0ba951707ce213c7148c6318b238c400a84c9026a032c1844e31829238be4af830898c7107c0408c63213e174c264813726a216bc5a286af169138a67c78e289c5b006c49d4e298696036408b91a6800f02041d982b10516376c1478ce700363dec33c872908ae001c2088237214e427c264412b88fa1e9c095824d18c3420459347e3889219d2095c47d010617b433b86510fc604ac2ba8c6098c70ad484f81a498c30ecc041867d2a3654fc02481a7056a1e8c10d833907fa31843578c6299a30ecc00d86bf056201dc4dd412b810611f42f686770e4a1c8c1d9867d197e107c0ba951719a237dc3a986070256338a62cc34900f60ad241dc3ef1075277e62c86bb18f111f64ef80830e760a4c991864d00360ecc23e8d5d081619d24efc0830e760a4ca508c070766277a713c9ab23261bd427e4e25825e0e9a028c04d00a207ca710c0b703e1301e32693230816535259ac2c116091dc65aa8db30d5e2cd426f8b5e87830fd43a287130e5a0f046034399856a0e64157476d87b20f9c89c87710ed9346e35786bb18c12dde2258d1a964f2c9c3578f22964f2c9c3598b769c37093433e4de1a3da332a062cde10cfa0544062490b88a602042f5890b22dd38161d8801b04de028c33b814b137536de2b88db69bfb17646b44df78292041a6f8c2370c09376e00d872506d22af433c4db7899a003428f4db396722d5426f8b609b2f357465a883f081e0d943c64cd199a21abc35d8cd7199a403c6594cd19b2e334466d900f196d365e3598da71aaa365c2f3933c9b63006c80e8d5da89e09c40174d338ca2194c0a94d2181ae03ac2bd4a818c9a1cf400d94a108be112ca6b8a809a37193422f8a8099db005422f8cd5018b547c00d86750e461c740624ce982a216f2673c0812a0d161e2f1858699cb114ca744c7588a617ac1864c239846177461344c389860a74991487590ea31d42ec8c6c99c706840d1807b1e1d33863d3874499bf16c4394430daa3e006c33a87230ca60c3266ac01b0cfa19dc22f89ba9997116491c9564997f006c575c67d08922baa65ec01b1977547c22c8de10cea194c1ce4c5f81b203a41174c17a5b2010c2694c059a3636c25e5c5dd0bc634c2194c5eb245a0ca491a4ba9a45a22cc91a840d07392dd62218c14962317ac8694a9f8f2e152445944c58b7213142de4a9da44e55343cb48b38b2a55ba0cdc8b303352a6e2ca8728952b06ac8464a81934e32aa0c1c19903060ea20b3c3ed01d9054e0b38152945f18bc2dc85b7088e0e72317c597134e0e7422d85be864f3d1c2dc40c5818a16f2180c05529c5073609381cc810718bc35586b5010635ec8638da6810718bc35c800906021cf400d829309c60ecc04086bf0ee60ac419389610f02427c1a580d5022e28bc2f5808323fa16cc0624a2f8c5e1ad45178d6d16d640546a34a2f8c5e1ad45178d3520ae2d5a517c62f0d6a07e48f740e18b060382516cb6b218e2d5a510c58b1b15277e149801b1307260c15843018c5e1ad4180873d05260ecc35f801b09c602041588961140e0934440913314410c0639e829307661afc00d84e301020ac43c08773064e0c0484f89df02b207ca4efc62f0e7a0a4c27189de945732248638c7893bf1ad40fc83b30d7e006c04082b10f0225848f78ac3284e2d5a4b8c0810766006c35f82b1107e00bc20b84ce82a7054c01746978e7a0a4c1d986bf076225c2194c4430739) (q (ReplayFast.packedGroup 6 0x22a630a855515ce22a43578b67140a4d8458948a9800e22a23b6c63116d51856002800f000e33dc6f486150d5e1ad43f587e9049a1db230ac005000e38a430a8cda9bd3001499a8cda99ef003c5738bd3800a001c5e986af0d6a42143b6861517e52f4e00280070bfa38a484286ab049a1fa45fa4ae7800a003c99a8de8956b0cfc63544c7800e4a2a0cfc09b2659003e007819f087f48cc13ecdfd1681067e00780072802003c00390850aaa2bcc9b08ae6801f2d24037843f17a6003c9ee8a3682d750ec6a2400f800e00142aa86af1c660d3c39f86b509224ac48a58137007a04e41268deb02d6350c4c48ab51aa633dc12794ab249a1374007416b800e0014719873f0ba61ce466d864d294212fc26393230d3a09f42a283950af605ac08a819e9c672f146d5c5dd17812f4e21f800717a642145074bd38aaa001c84287b9978a4d845c7443f800e10fc2f18f310bb2178c09f92b117a510fe5a493b91bd21abc00390850dda2862007c00f0f7210fa5a4c0071b562d2457d4dab800e36ac718d087210938b60038bf50d562fea3b6d14b14322f24109876c9c5338a451c8a4f25322872714d14b17de2f342f1876c9c370d3c70d83749bfb178c9fa4ddd827e132487785e317a51326264813f0eda107c877824d29422f5a5a4cb4925322daa6d5cbef1bba2f32676d0850ba633b268ec8bf025533b6a2888d696e32f445b8468597de17745ed44a599b6376a037c0050d0a453c037868519da1ad400280071b56174c46b8137262e1abc00d8d1d094a4fe45b24daba5164d446b6c13718511a1603780051b2e15546b68dab0d5e1a126d5cb9b1a37346c35588be9adb01bc0028007003635b435a84010ba6155498b84a516ca359c5f48d111b420d3c1bb8137245a37f46c244a58ba617745a88c7717aa088c1a783fd07ee0ddc19c83db026e30c41ba824d0b7e510434884430949100635a8007080135b60378ced8aaa00140038b9b0e7e131645f84c516af2dac2ee8b56898b174c2628bef1b5635b495881b5026e162c9168d8a898b17745ed8d7f256206d409b8581098922fe45f8da29737001c3a2873117362fbc9b08a1c80df0014037914f08ff336c6f4406f800a001c27295431f1e3dec135841f08fe33b48db83390e3a001c94685430eba0f6403783f510e937f62c584df211a075c2894bc7a7da2f1a6fbcd4f0bb235d26facb6b0bc62d226f4c0071bd21ad4200c7450e622fa45cb8401142d37a600387450e62337c57d8bef1bbb415c50e44e5800e336c6ed86b509c9376e0038db78e8a36c6397873117b5365e2298f8e9a3b346c342c6b50d0a367a68dcd7b0bba369a676c3051f7e4efa092c1a7024a0692674c34f170d1a46168869099bf001c5e686b5178d336e84386b5182d20ae22a85eb105533564d38cd18bd616e42f58ddd073932de398872d17e532ce2f1943a98c717645e94bad975a1d125e5cbcb1bfa350a5d6c7110e621cb4a038bad177531863f78744982f4ddc9b54baf8e62506a5d6d2b917e51fbe39687ee97571c8c67489ba9497292c6a08be91fee2d925a2d4191689084e5f585e3179104160828213247e0e0a1d6c16507592ea60b2882907060a0622a8443181905860b0826d04ba0a025d0cb7b1e5905861c0838902c23032140c281181a0e0a593c3b5164d2cd643a8744964f02040af85eb034e068c105822e96370d7c85791d5079d26e60af89b890c321846d04a6b97d229968638bd492e317ac91a4815902a305a49ac7450fdf1cbc3988bd680df1d14a3c9406800b1fbc002877700de1abc4b847ef8d661aec002800717f61cc43a285df1af5031622c80c48eef001c5d586af175d1dc665986af196d17f68428bfa829f001c8428bf2800b0014aa18776800b17f400280090fde053c1378a64829f17f400380050fde00243269553029e1d142e99071288205642cb85bf08be1dc23f7c9350fdd099613289a6926b17f455580088fdf17f400280070012532c3f78bad14e22ebc5068b9f126a2e9a532c01b181652824d9c599136525c666d90850bba33123f7c5fd0fde407400447ef849a1fba49ac09b0ac2473492684d509be107c5d292270b2a182c09b81a903bd210e459922c8fdf452c0a747778bfa00223b8c01b0e3e37d22fec7712a861aec3f786bb000e210c3b880050c9a521c35d80070bfa03f449a45fd8ee200143269487003617f44b8826f1816426a2fec6bb0ee200143269487000e006c3bb87392a3e407433a8ced289e36c42fe8aed134e433a4efc26f129125c635d8007126b42145cd8bbd276e2872476d0c717b5210e8428bee8fdf177c2f38d6c8eef42145ff8a8315f628745de8b8729e651840d481ab0c1e1e5c5f247718d7223b435d8007270e2fd2252c30b073a11fc2df42498eee37a472e84a91ccd070ea368e4b094a407a0b9c1c302e50016124954304922aac00287ef000e2e8458d93db0ee11fbe00286bb000e2f349a19084800b0014124826f0ee3407412440058fde09244b88771000e19fc3a58c5d01fa001449a47ef92e2001c3f794628ee3001c3b885d9108525c64b880070d76179445449718bca1fbe12486ed8dda42023b8d4630ee21bb612686ec8ee34214506876d827e507c7f946ed87825282264c5a90b5e160c09f8aee8783107ca3c424980121aec35c8d4f207a) (ReplayFast.packedGroup 6 0x174c272414f82be0ed42f580810346067c1058b2701b6044c08a8773056620ac0a78b11261a14e434945658e861c3c39787310cd62f52272c0050e8d1316002874280b7170c02d44a5851a0ab4158824b064601fc1a54287989a1aac62440cd851a0a1a007c41f11c100162b280cd0d5e003c0038005042624d2002c0070aca003c25280050bfa1312002c00509ca12922b2c4a518ea0012262c0070e8a47bc7da86ed1781129600380cd0d6a003c535416b8c1e4b02007c7310e8a129400284c5001e53a422a801b137e269c391871f083e05ac78d8df3019a1abc35a86151b3e0a3434f86dd0ac918562ee8d7319fe140c6af456596ca36846888d8522961b2412682b7263513163988745094a00140af8c29137205ac2f580cd0d6a006c1da92db033e2ea4969820b045e4c5c08a84c51b42359c6888d8521aa162c84681ab187d1296842816b19b5100632b84830882166cab0419f876a48620b5c16b000a551c0cf430d8e7208f20b5c19f2a86159400780fd210a172c2008c23061a05aa200d03d0bc603f42e58d6b185e0c3672d8874833f00140cf84531ee20c320cfc0cd0d5e2f2c84240c78e72031a066c00704ca067c20080cd0e62001471889bf0b0228b41a79085117e1c6c3328374833f1004066800500360ed45d4819e880300140668ce51c6103360028007001e033420085eb02be02041da8b2725b6069c06a8113022a4c340bc82b321a60d8c34940cd801e00140038081076a12942f5815f164e069c06b81130199129630a84a52532561a314cc570052206a30ac01b000a09e40074565800a139600d827984de13941da838084cb23b45f7406982ca01a42de827904c91396392836106c62af459f44c9991e1aac64944c79aea1aac6bd4125834a0494426447f876a2084a7d4401a10e376a037c06f0d5e5482143c2d1049509f634889a6818f1bec34f400f800a003c13e8401050e09f406386b5001e00145b2814f16222d4422693af0bba2ccc960860f0c2247cc5ae428784fa003c00282870803114c0a74287850e09f406386b50d5e003c00280071b3e2fcc67690852562348c2e98137029e48b420f8c05100d0a1e14380052a8e09f2143c007000a09f406386b51152031c35a8287262e0a1c2e98007000a09f406386b5001e11fc20084c58bba174c8fe8b130c5233fa23fcbe91a2236849588137245a36148fe84df1ace107c2c5851503ae17ea200c2870ba6001c06386b50bba299413e80c70d6a003c002801b162220ac8fe84831ae633fc63b841f21ae0f6c40383d91862137c6588d5e850f1004063427d818e1abc003828704fa2bdc3988b450e8909f606382870d6a0014003827d266a11fa13ec28709ca131c14380c7001e001430a827c88ff4d9c5a142bba5322bd2143c0c70d6a1abc0078005050e0aec23f87310e8a174c3f5844f23f911fe15d8287018e1abc003821317a50aee1438005266a11fa143c0c70d5e001c23f828705761cc41a78745286a178c7e48a4c85772f2450c821309910a1e23f80c70d5e003c00284912a8613141a790850ba6205430a873f1a8a256451b895d19ea2ac404d914b2562093401e824f0272528420f808127be493426e87050aca1da417a933b220e0aec6e786a3050e0a7c6e4473f9f923cc230ad5430bba178c2e985cb146a33cc31491fc898b001c26285fd8bfa318c5e245fd8bc636aa262c0070bfa107c2628a0f21822842262c47f018e1abc00384c51bba2f12262c0c7000e415c26245fd903e11fa262cbb30ac21ee20cfccdb2109031e0078005018e2d2422984c5033e0012262c615000a031c5a48453001e13142fe4615818e2d240028453294209340038ae7210116463cd926c833f124483e91fc818f28b4063819e894b368c3558da6833f38b468d9084818f003c00284a5018e11340cf44c58ba647f20cfc005029f17ac8fe40c7894a053c0cf90850ba60d3c39892b1026e452c916825704a2199438d84c5026e047c916834f0e6219fc06344c58bba2882063cd7f1a0a26446b184df0b22471c8828fcd0636031a0cfc00717de001c476414f800e3472037ca590d562952007c00f000a18540378bd1029e1abc63a8b6e829f003c0028c7516e101be30a800f00de0014003814f0ba61cfc0cf86af098a114c6f092351c3628645f58bbb14fe2fe45cd8be2898b1abc35a8005000e2fcc6cf8a5315b233b49588d23026e52ac9168c04833f053c2e9800f00de15540028007098a114c91a8ccb1c362a0c50e8bbd17fe067c5f244c5898a053e30a800f000a1db448586b50d5e053a3b6c6150bfb001c9eb85fc8c2b00143b6933510c218545ab86b516a217745b24861800a1db499a800f000e185443086b5115333b4535486199da1a1230ac0050eda4cd430a476d801e0014430876d16ae1ad4aa3883592ea2d923b6c00f000a551c002806f001e21842008555167229b4503876d0136183c41a8db30a25218600780052a8e01bc0038005001e22a450286b5262e551c53585d30aaa4ac409b922d1626218467b8d11033e361267bc5dd19fe357c5cdc4df29552c4e86c8ace940b22a40078005000e2814573c4531c361a12502c8a9098b1cfc0078005000e1312454c00f000a22a430ac4010c2922a6229881f903e528230ac5551735003e0078615115237a45a286af1be9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x34a429c8dbb0c6f10d46ad45399ab64cf46ce44b98a8a4a3225ac5670c6d072e0e58d4e89671a4429c44ab896a12ac25c84ad0966397a25bd34d1d564d7424f44b5895612d425784a71ced12d673184b5209d12c601584668393072423044ab896e12c425484ab1cf112c673984b120cd2cb66788ca90ac233720a9c691012610340a94b27a0ee49fc9054153981a054a58dc09309e20bb2589c57d01be15142ab82ec962341ac6948d5b1bf636ba57bc32f05bd2b9e36a86d7012621b225bd051209a12dc7304ad980a6119a27ac4f50c19213e872884e883b49fc20e484faa7a068a231cdd506be08f2069c6430dbe1a2a05dc38902b642bc13a80d3060602ec06b884e84930924231449f9d564d3a0e1c1c3093d170e2da84470b852a7e2ba8498893f3944817849f20452a7639286570cb2054e0a9838295270b0455c4a7f8aba34a22bdc1150af529b62188a599faa19aa52ac86508b22eaa026cde710ca11647cb938f009a0e3cad380b901b2042c28290c4926b165449a840d0c1528de92c85ff19550c8e03a891f0646213a4d9c4d52751260e03a92df1cf64d6c11d809100aa103465a8c551bbe4df24a9c2931305159612692f484eb26cc96a827526520e040ad895289cb15942728a37056600140af8c2914a91396272856585662962272c2b3146e159400284e520e24cd4535c7ef0e8529968498742946f0acc51b8a598bfa1392529c41f0a2d28de00282b3146e29642728a53172a17745c84a5999ca29568388746946f00143a18a3700d61fba526ca4d07f9294e3a1872f0e56424c6d88bb5142215844a2822321ae1c34526c3d9138128de15980050aca28d62fe87468acb00143a187471f6a174c2b2486190ca057c4304a2188a619ec39185ba9437379c22c95a704ee0e3a502c07700ad003e774933d026e003a4f8c091011a0c224d9c275070e26cc392940c936709d496a838712621c947f849a586724eaa186c64d061910f6392836306c219ec224845d005d0c6e8e89105238e0c6c21e45898b1233d24c8c5e70bbe35a24aec58b223909e60ac8f9512ba0e72072c26f076a020413c82b501ca06524bac459244d218622c88610f3a26cc2de495d86d60b444acc3d50a4225b24a9c4491819170e2e183829293184470549358b2a530c3cb44c58e5e13122b2c56526624562495c1370b7d23b62258c0c91c3058c0a889ba919339ec60c935a8193032403a48bf864a0a5a459c0ab01d9019624b806491530b4498d406984de01a2449c4590cf9218690988651a66379a426c7ef0e81170e39385c288ff0d7c23f482d8dd62e820b9c36d02e512061d7892a88ef4b0c23b414f804a1202034c14f004601a2415c02317510ca6954832882db19640b64473805611ca3f1c6510fc5021604380848f3b165c957412382461e72356c6ad0da920860568892850b0344652405f80be0a1240fc0911191120600b84809033538441648158dd6329a3dcc6eb1bdd03c607894028f1f1bac65847058dd632720b4c73302d11a4e48f8b2d2a891906307898e875b108c320866a81e32a4c07885e715610e6e79885e327b9053e0118c0a80d70014035850b122a0ed41338aa507364b4c0ad88d905da04dcaa18693029e0204965848308820ce49b884cc829f00140048705000a053c1d6439b80d60ed492092d3130e099c2858c59073638ba3b9c0af1e191db6185830905cf0d1c17344ff916613fc074923f153d11a602984688e7f03a454e406b955601aa382d2b50e951bb639385990b2e25841c246a399864abc0b0406b80d61a8c440835d0e7a0ed414983a507b2001437690870e821c4c3978ac3186a4a4c6bf46ed910238fc0af86ed01b62692351c06b0d2736c426243ad8e821c4439885ab1799028e0bd82aa80d70eb41ae8739075e0a4c1d283e707b20ea403580090d261c141d780050d461d0412687110e5e028c09b817b0b560aac69683391e811c160358009075a0ebc1ae873905260e941f3869307b2057c90a824d0d451bb61d7815f242a09741d889a70d2d1a8e0028ac10e821c4c3978c31157e4a4c6b94693a0e61e9c2ef85e727161e3c0af8c2f05824854126906c8d2309b40298388875b01ac1d684e521aa1e9a1d6c06b00120eb434886928d331c9c95785c28d27001487c872f2a4a424ca918a768d2300241d680051eed18a60118161088e20a21d6d07320e2177c2f3938b0f1e396c61741c980460eb20a7c0050e821cc40a781c925fe2f145c78f69141d18560a989610711170e1b08153125230320e4cbed14363da45cc414f97d2285c7b48b9680d7053c39e83af0526138c04083b10d7e24ac035802e829f053c002808102ae0ed44a48b47049a0d8c1d085d30e822b042c9414f8392053a1fdc3eb07d227c20e4c35f1baa0ed423f802d0056006432b848306be42bc85e8dd50e7208f434e81c90df60fac58d42ed876a303431442b3800a4ad20a7c739029e00141598565083e0bb42e987410e5e1cc4a929093142229dc2e0910d26c2088c30783fa85db141c1da8081092200148fe85550ae61c3419c82b504da53f405c85c31cf23b847fa82ed0d31170e2e5833f10e90ace0a780050566174c3a0872f0e62424c5e08bb512a62f52159c3b5010200142b2841f23fa133c242857b01aa045440c414f829e008c0b28cc30b72) (ReplayFast.packedGroup 6 0x1bbc0e386550e722364133804b0aae55cc14f830b016a24c4094802e8097009c48a84e5010a2a9c39c88d904ce55ccab4831f12de104c025829f0615012e37781c70caa1ce4053837d009608f2053c6ef2b020e1c4988727014e0824312839f24a2181a042c027122a139446c826705d211bc24f8773076a42bc1c092d306c2142c0ad815f05da2c6c5a480c307fe3efc35382fd010a22fc040818b02f6064418e8b1301de1e9c7d88f931fae3dac7708f4320ce08cc01c80f703aa0274090880c8d4f0ed4353449f804e099c1da9309093d1a9e013891504ce0ab47df95a2893f009c48a8267076a4b4c24f834912be0c2415b90af08de057c5d685fd10ea41e435146818c4a52d227bc4f70b231bd436944b9ab56012c4a3449f804e2454133830b0b22568a237c027122a139413391da804f009c41c849e84972c94a89802e8147014c394812900d60a2c051824b0b3e31d423781170d01127e013826f0903476c27243a988221f5a102c481005d049e0bd82b080d721b425c802e8067001c3a1402780660ed45608033004e55d4035402780661cec35385d3076a38fc1d8849f0e060ed401986a70ba61cec24f835d024e08141d48025004e197c3eb43a980660ec41d484cf805a0bb21d4c033076a1a9c2e9873b093e0ec41ae8007005e104420b83a8893f0d740a5896b07090e9639d83ed051e0e92102c033024e1a9c0038c17167208141d88e3f0a660bb2102c7e7049a468a093c2051baa0ed4857826d29f60974353803306ba001c39d83e72976276ca97812704721ee420b849e8753174c43a87a7210e172c040833f26e2132a102c3b500661a9c1d88bf323460974872814b049a1cec003835d099e009c1d4859f0e5218ec3368df712ce08144c244cf8e762f0224fc5d3053a127c267800892d705d435f829d034517664368bc10e5200b485343a992d617644c540a381460ea25e0c86d005e4c3c5e04bf3876238fc39d85d306ba2ce48d1825d0fbe08dc0a5817519c645a2560c15f21c9222e397872d1ae11a3631e868c8e0742bc6ea835d0e051a9e01980070e8d134639c86ef0caa0ae442681610d4e104c553412b857a1342019c0330e7213943778655025632aa426ce1f2afd00ce01987928fe72fd43578bf28f271fbc3a28c17241e421a376c6e9111641e2351cc230bb2178c61742138e5a1cc4109403389ca04ac34e8033076a057c614831d164a1bb42dc85d3109900ce272803312de0ed43f78743063a0a1e0408c9c828f1fcc14340338b42139409583b506e217bc95485951582141c2798aa7191a1a8c62c94db089a2b5408c831d20523c24811851d0fea1e4c0a3803324f21d847284c8d8b2a0594ab74ac18b2a4aa4272812b076a2b040b281610706196c27d878d8e421e32560c5952552139409583b5173218540af89b913f3489c8c193a508ca01244b088be8c2b165439c865515360d841b186149037013c05e4301852e0c0234ec7390dde32c2095c35f168e04aa264c65b0e721bbc20b869c82570d7c6ea83b502560f641e894fb024e206c1af90af049a0f641e782b721a2323c26489f9182e42148368a7c899321d45608c8c82570ed426490d1215e093409589f9191f421c6db49f995821ad43a0d2b50bf904ae60b812b07ee0fd419f8acf044627e2264c3b5215e09346ea847f21a2549443a8c8d15821d0435c8d1b09913236a928c8f0e821abc35d8c8d1a370024241956891170adc0d4888a92db519467a896c99ef11342934cf581ce0b842904cf399de32a426f8cd299db325c0c08a90999732544888c689987356455c8c2d179e396c6394cb18caa32ae36a8e1f0d3d329e08b8c74891312248ba86d28a0314048f94b118b822a1239fcb11177641322b6c73f0ad9329694d80db03393166a988c58993b057c2f581a70346082c6f14c93844654da63ad5050695318e266928d056923b622f88ec80b301641c24c598dda16f262bcc4b05822b6a626d3990a491cfea4c91210e7e1402624c17903392ab65568c20817b02f49b14c0baa060aaa5cdc36326c62e6ca7580bd817a035487d4c058382166c27d860a955b31a45df8aad1cb6349a549cd59152630b25ffc6a9122d2f1e95a8bc697f31a9c390924297db09bc43549578126104c0b0453b8b5e4bbc2d444d182c2196c25cc9571665129e021951c893b134425c82b48937564cac88f8687af0b6c59942e787ae5174173904f093641221ebc53b07ae413424e904485cf129c24a905a84eb35246ad856119f502ee5e4826704ea2ef492083610e421c9c17380ba97a706ac0ee4bd18d6e360a5ded5a906052eee5dd8bbd1aa126c693789b09797561c6ad47af8f5e19c25d0c08125962e841584ba98e4e0d8c5d44bc984da4a2245fc2b5117e0ac24d8c9b11ab12f0636c8af70da52ef621584311a3d2eee216843119f52ece35d92b4975730dc7d08ac49753536c04984fb05d92cb68358b2c8c2b4aa45cc861497430c941a54b9b86be30344ab8b48973300ac27d94da96e33a6c72c8dbc96af50bc2d544f58c4613d25a4c725166630323c1d26f220a107c3c14b3f83f2356c6dd93bd1a5122366e08e9b1b751f9e74d86710fce491421a8d52834b0d7c1e783d105b6494c44681a4967321644bc89c90baa266a599c4f10db11a466d78d491a3236944888da88a73)) (q (ReplayFast.packedGroup 6 0x49246c643ff9a6e34fc4e28d48839b30b461b92491889062e01380f7046609341be818b0c3e32420c5c4ab031607321beca5f18a6085c6018ea11b39062e72c818b07fd073625581cd248a295a119c3b50711073625592450317312c5fb8ad31b29054e07b83b5006a057c6148009154a093412e826d004e0c7401a8c59164a107c4d386710b72324452b8dbb1b4a174c7b440f7876a00d4013826f10c203943eb813702b6052c8ed87a7054626ec0c5867a817f117433d405986724f0a01ac059171a00d2034cb571aae354472c8d5a806b016428580591c7e01a4137824d004e00d402c83b524861c9c07b89bf017d03de034826f049a009c01a80f70f4e02ec4d886a681ef01a41378059076a490c1b1872702ae09b412e8829004616e457681530966129c92980bd23e60674311914101df070c0044069876a4c2402c403580b2142c02c8e3f006a01a402c83b5004e490c984815717920d8c1268233010203bc0e683a10e7e174c1b1836101ee53ac44181a90c1e1ba429c833397fa39646014233806a01a4013839680d301641da938302ca20a4415849700d20974133826d0706054c232878c80b311a41da805906be4904857826f29f6009c11990bd035203bc09b869106fa3d2c209423380b2143c1da90af04da3754234835f29f611fc0a5865b09f61f7c19982b7004e0ed402c94fb06be4904119433387aa0ccc1e7437d94be34a41be8ae28a1f11a41da805906be490401394fb12b20adc119d0af026e09bc1268233167e173c72c85d8846708cc68f8a5727c22b6a234c3b521a2016213acd371aae11d465c410588a619f205dcbbb0d49029e5b8888c80b3029c02c815f076a009c082891504ce490405d8361072e020445f4105804e029c02c815f026e09d423480e501de2cfc2ec86370d52041436f8d591a4e133e6c0928f1b5911a60138839072d09d601380a700b2057c09b827501ca03bc59f86a70c6e2ab448884b684eb009c053805902be04dc1da87a7072e09bc917818b883e16bc6ac8d57152642d46ad40a780b2057c01380a704ce056c5de82b7122a133c07280ef039a41e45df8bdd17ee2f3c9478bf0814f01640c580a70e7600d41ae814b02be056c013873f0fbe468a053c18b00b2057c0138137099e039459f85d90c6e3964126814b02b6009c0af80e50e7e21b40408137076a11a405341cd986e30846258c45251e30b2053c0ef167e176431b86a92262041436e8ae70da60adc7df81cd001a029c15581170672132c38685d304ea143c8748d068c6f35f46ab8d25251e36a22eccd771aa249246d2446988d2103c27d956e899f01640af8027006a0e5a0c5c05902be009c0a5815b006a062c1ae873b0e7e17620c5c18b010201640af815b029600d40138137076a03bc0c68b3f0956396435481050dba133c1268ae71f7e302a267c15b004a133a255cc4f14b636645698bfc88df18dc69442338cde1c5431e85ad1aad07360488fbf10da20320c6cc911896295c5fb8d95031a3a820c5c02700b2057c01a81cd2ace00242308bbb0315063662583db17ed062e18e8ed304663d940ea8f89031a062c23784aa817f02fc24f85cf1cb2370469487f11ab502fe6dc8dbb1b6a02fc85a4059876a439402c46a78d4e324205fcc571b7101661da80bf00b21f5c2b6802725a603bc55684b7071209343538435093d1a9e3f38bf68adb26e42ca856d244d082611181f78c2253b202cc0bf076a4b4c0138059041207dc06084b708262ab435387e7086a44c46278ad31b311f9e6dc8c4b1cb62b6a104c3b50fad016605f83b525a6009c0fb87e7050e0164104893080b309bc90088ed00b102fe1da90e5017d1cfe4bc89e512a2275c48889f4817f0ed405f8389070609b45d445399a3e36ec9608da481df32446348c7b19164a3c63940bf804e02fc01a83b525a603bc4988389049a14e40fc8e591afa355c2ea8da88a7314e439f8e590b9d203663a82aa8e7f19c429d958b17950e5e23080090f4e17b42ba873e8467290c51d90b114ad02fe1da880d050e02fc2ca8b99255227e205fc3b5050e0ed401392d3101a0c7400480bf07060e5c1198389049a24c4338866d085a18f469249319a3e312c52b8da51b2a2b6c04d8bd288cb1c8c32d84650b7923e636c86d30dee49ea406cbed2b5a23b490047e793de211c472887112a223e44d747d784de0e223b9ce27081a464a077c0ef19310826004831d04111d2637f86c48d4f2e245fb8a8517ce3d2460044b7979e356455c8e5b1859127e337926f0c7a36f2237c48d096d0cce1e5833283ef28946348c7b1812320c0fb8c96882727f452e8a5b0302295a1ffca5b0d52295a1bec54f260903066e08d291b06297c6ce81f718a502fe9f58ccf0ec202fc06082af01ae005c14b4233952228946348c83181206ac04d8e9884132ab4a188ed50c7e36f20c8cc99192233b464a417b8c56322a090c71d0e921b4a082c7070b822432061c2df2192039c07586f7018503de30e8b9a81df32446658c728187189c3ae40a7a3ca2a2c83c8a84810b1154913404b8daa1b5c32d84fc804f009c48a826709ca236404286ef00960e0496980a70aae056c60640a7804e099c02583810e4e24542728085154e1ce414188d92ae655a418f896f12ae3bbc1a4915d0c4a0e7c08286068097009c48a84e5010a) (q (ReplayFast.packedGroup 6 0x55fc928839e82f3311461685d5186d058637b86f501d9056e3a382130e85055e15b84d52325054e55c8ac50baa2b5a063c0c71a3103460688bce82974da46a8412b89e6445c30487230e9e2072068c0d117b9049e5b48a10824304845ee873317f9048639a87371af901364ba804c81cb2b1404d8d0681bb4ce46a240db9b0236b42ea8d5881ab369452b8223192103462ea8bf0818f175468340c194a228ec2ea8a42817b18442fa40a3a33a0012011cd49086a3462000c0230e7200041af8dd5076a261c23f8b47179253ec01686570992118c4b640658d6e29b2013d36310362bb2000c06506ba009c00080a3076a008c14987390d7e0ec48728137017a09740a186f2817b0d740118293024e502a051c0230b2a4aa434b406580ca142c1da806500020af40b0802b0b361a040bc80230cae006439c802d047a028c01389df2612055c05e8081062210040ce86fb0df253ac0f2892c817b00ac2cd868102f2195c1cb85ed09de0e840d086050c160a740f28623018e24b2032c0a3004600041da802700ca099c92092d32a861c9c1b08363026e2f240a1802f0a660e5c040831109061be46318c192add0196051802700461ce400083b500ca030409b814b02b6050c2ff80bd06fe3034299901d0d4e330c1cb80810622120c24e8aad0ba64ef205ec02700020ed40119041047a1a9c661825d094a02f2060c02701460194011873900020ed43eb86a7198602f40408ca501822ab42998a6906c6258406840c1804e008c21a80c106c6034412687f1099d034604082b117424b2c14880d5213e3122060c385049a097413688c70cdd02f63d380090862430c5e88a6c814f3a6c38094f6814700041da80230b2a4aa4051815f13724b4c9169227014e18a45a393830d022a742539183274a12cc65a81790c0a06743118c1f05221bec5fc40a78002057c91383b5245a4aa405180a70b8615b2053c001076a18540114001804e0ed4011873900020a4c71f86bf014e02f409b8469028607340a986970f4e138c2cf40bda5f60002053c001076a2b02000c027076a008c00080a70a162d1c26889df2612055c1a68363049a1a9c661942f01ca034404083a10ba64ae455680db057a0582053c001076a009c05392d3026e05ea053c0270002008c1da8065014e0634661817b026e0df405e80c117920e2412680d10102036c6528c0c81b71c9439383110882120c36e84cd0f06155457094a7192d034600484310f5d0306013800102f604dc53440bd804e000403280a702f604dc661942f031a0ed41cb8aad01024ae42e981a3033e082c42740658d3a008a000c3b502be4b4c0008629168e01945e48363017a4382000c3b502be4b4c0138001011e023406880dd1bfe211c48480db024100061da828702be04ac0538009004e061c34c80c10aea41ac000418782be29a2095d2d300461ce432a86ef109a0982092c35714cd04861a58816814f2aac01140a3804609bc82088ed294100d6027876c8047008c1af8b47004600d48d1826d075e24541af873b07ce52ec381812d074d00d6011835f168e008c4c380350146008c1af8027014e06441da8383070204dc12690bd035217642348f4b1b5e39646d44069815a149201ac023130e00d4011835f1baa0ed423f8bc916360e04015806902421f7a034c02306be0ed41c0824d070604dc01380a3014e01a42e987a703f202042ec81a51cb20f640928c9515be086ca9b40a7a1aa008a051cc870047028c28580a31c7e028c0ab8027006a028c09580230c3a061c1da838307120584393834d049a029c277860b03521a9c07284ab1cb22ff4374819081cb314c571821725263702053ccc3285e1a9c0c880e506660f6c5d580a7093e1cdca15418784de10f41c3412b8146142c01a80a3076a04aa011c0350146008c0b28497030d054e5ab83fe81ef1cec41d40e1a61e1492051c3b501c2028a072cc4f171230b461e863d0e6a44da070c03511b24b4c09b8267122a009c5528bc905da14cc0bd40a381c20ed401a802701ee14cc119813702be028c2ec818b01ca050e4cd8979167243a2072c081029600d429983b10409028e0af814b07621cec1ae803504de039415189bb0cf6028c0a1824a81ef038439d8027046604dc0a5815f0752104c12684ab00d203dc0a98e5903f1104e8d180e08753009c1d8835d04de38141d4864f137627bc43889e5121224744fa43a9875219ea119c3b521ca03820a9ca5b1afa36644e28da881ef295c6ca8d77138a3692070c233049a00d40a980f7004e104c0af80e0882708cc126803502a6009c07b846501c303846488c951cb23262070c4ab082612dc2878dbf1b06300c0fc92450e660d5c070450f9cb2296c5fe8adf1b520f6c64944b797ee1bb435344ab989e312c72c8c528827104c6164465846609340a9802701ee26e4916922700120c742e9841f0ce2324452b8dbb1ed23692119c233026e00d41da8aa502a603dc01385d908d2119463d8c8b249231ca232c1cd082611946c192491b5d11962558da90d521192255c22324922b145ee83db2a6d11966d48ad717e224743768dac88272f3c37684b68317002418e85ed0f4e122c536905f1aae11d469b4153831604dc013815302f7073423483ff08ca05ec20944699476290c9248a5088cb0ffc209862b03561ba45f844139aca) (ReplayFast.packedGroup 6 0x29d2253c4e513ee0a0c13f8a18884312cc1d884210956139401f9159027e1f145e181ab0e86475c25394068967119427284f3154e29aa255d159120a45fc09b85a7083e174c2df8a0e8843108450e8fc9007e2f32253c2b72afd12961a6824d06fd11fe3a1847f1f69128616e8704893f0b744ac447f8e5e1cc423f8a76893b1d0c3988a34892f107c482447f84aa4e9a171c4f31176230439182e288cb00042328097049a4bd435a843c88cb104c0f4443da102452c342442186a233a20f4c565012f043c04b81e91a22431c67f41e980021084003948d021e025c210843d000e359c51f822321ae1cec1fe83d903d235d221ec00718ee2da46424421884210f408780970b2613943a190c71b461abc4b78d9e887b10f4210810f012e164c81e90c70e8a3504a218be8887b043c04b88348843043c04b842109ca359c51f8bd50446435c1fe83db067230c42388abf0f8e35d2210c10f012e31dc8638c8487131354143c2b70db1025e14380971dae001c08787430e8e1cbc1c48cfd127e179c231800886ff4764a0b8470850f00041bf8287012e0f9c1b28007021e241420f842d001211948ac8137244e10f423f83d10352498c8638007120a107c8ac8137244e1d0c3a38ed70e22174c210908d0b7642446b0447f800e0f9c1b287431dae0f44388872f124a53742104465812e001c14383e706ca1d0c9f98398850f0dfc143843d012e001c0879159120a04dc20f842d244e00243a18ed70e221cbc210846508fe2a544be84631ac111fe520883308c511964668463186510866bc898d08c50dfe04b8007120a06dc3a3837f10b2118a143c43d012e001c5aa8421000e4bf43a18747083e1c4439785d3246a2bfc5a682872119108621092fc887b10f404b8007120a10b42328007007d11a6482841f29ca1d1a232c10f0012025c1bf919908c70ecc4a9437f800e0dfa222cae527e510f604b8007087a24143a18747083e174c91a896f073100fe4829159007e1d1a21ec90508431d0c21a872f167909961cc8742824f17bc84e4097812e049c35a8d17218e3412093c097256a108204bc001024e104c21e8265088a1cc404b444589ca043c35a8413088a1cc49f484631fee088c5e58ab705064a746154463a43e28e2222c7310d6a293c7fb80971a8d099635a8264887b1ad451544138d6a28b2093d2b5120a10d420f84e5087a104c8ac81371dae049c222822308c655a4232922712d111965e685fd23b9118e5fd91dd0bba2f5a222cbc517d6489c4b74127824e2852209c00115f62bcc4ff82230826477221ecb9516d22e42210cbb7218e2ed2209c5dd15dd1016332914a812f0d3ca208581012e452a200c5e711f90ffe00485e728b10fbe31e903e87db001c3f943d7a7d22b721e1c25518d50ed6445874287633ed43a141b78cc206da066c65901990ebe32d84f68747166c27a43978cb60f5a1c0c65b1665048e2cb83a280bb0174091437d8c3a24b21b1c00122ed03361b580cc868b272c54043338122171a171c75b11110b2e1b3868885472f1c3a3424985aa56ac13084b9002a006491381cd0e4a4e8490841cd9176080427e41b7885a00220c1c5630c69043e00195430902000c1d98ef70526539c158810f0ad103de60c8df0800703dc7c781830492174c1c080f700061204222845723b60ebc5ec893b0cee513439183970ed9060e07b84811bb20e0400187d5037a52ea07bc003020a000c240800104661d1c2e987430e5a2d148ac8137076602041b181a680070e04240873b23b615d40e6837d29620a8c22f844b07622f641da80030ba6305401482e3051605641d99363059644f407b80ab01da1d4c3a88332800712041c091db0aea07341be94b10546117c22583b517b21cec1d880030b621ca432989bb0eda16c42da81b722d2060c1d9834504820f0a001c45f2962112c5ec8575182a2b54145800283071cec0c4818307da1d4c3a8882f066603b21dad4b705a20b7a1cbc3b3029205d48b481e5034107361c0837d0492174ca3f91db070203f4240873b06fa0ec4225845f0492174c11991e7039a1c9c171839718290ec6225845f25522f6423989bb15350df624082330f4e17b41be43af804a02343b643a98e3a19da1d0d2c522561b74792438184920e0411981050e861cbc3968d690bce33021cbc7430e5e1cb44c543899a02177468940038e760ecc89e875100050e1e9c58420870b0e7491343838b0645aa1c0c00104660dfe3a1872f0e5a2d4c52082911a610df61d9903486c7020467382b1064a427a0bec17d0326545a1b0c6d309421d721afc72311c216f21aec08110b50cce56a94990aa50c46421922d246a103427f42ed802a058c9b142e58e7a0a4c60394a085c70a2c3ff42df96f630544d3802f0b6a529215ec2dd18350a8e33d88e12a950a4609f9158850f2d340d58a0084bb09742f3939e84df06ac5b0426d85aa1ab211bc4f3103a22e4169802f046e182c90481310d35099e408918a84c356ac027894684bb2d3c2ef8b2084970854076424984661d1a122c24507a108ce8ed8004842726ac90582df01d61dfa105c249099a0022102c2d30d59030e06182e4839b0b8c2e280e72a1d069637789aa833f56b40b0416787de059a0cec1610db5064632a8260831b347c6ca84df1b71062e27680ec830f1014935851c82f7)))) (q (q (ReplayFast.packedGroup 6 0x44cc126891f06063494287c33914e50ac664a810700022de452d8da92266504c126833911f507de64a822321e207dc69285610a1e35f20fbcc95044643c409b8c291afa07dc675410780022de40838db515f244ca083cadf00022de41a88c95020e44cc1bb824d026e00845fe8dbf0a661f1c10d83b303e6010c1584107820e36646d4800116f20d448998377049a04dc6f38d570d2235f2083cda915be00045bc8351192a36fc19f8f012266504c1bb83db049a296c09b8bfd0fd233aca918107197d204610d83b088ff15c423f88c8901b4b042e988188fff451c6be47f384364772299cdbf1a4a0d4452d8da90ac20ddc899924d026e187c12a841f1b6a489c48585328fe33f7436347e7a6f607b2083c369020d1f7e50f813f179d15b62b68b728faf173c53747c5a33a085239ec74b0e791ebe0b189a68f33482c84e87b08f1b0f9ca5d94b7144e06f43a5873d05ba0b4407e478984d603f23a5c45d10d64d5a39ec9bb281a3152261c09707370934136d07f0e8509863278d2b05aa21ac13688b904c109de6628277198252b466342778012000458e82770e7a1934149952926f2301c20b94a106ca09348998c0e84ef2e8c80e800127b62c72131c27704c600ba060c39b0181031e0638cfa852b130c97541ff83fe0a54454403580aa00d2013d22d0b7216fc2cc80268d2f45645aa469380aa114c10a42db800e4bd210ac23b000209ea106d2fd1d36107c12686928217300c085820d083e2fdc2798aa722622ff2106c10b042a287c5fb84f32a8a2a143798aa71cb22ff2085c10b143e08dc1068b9c846f04ac27995450d2d08362798aa717fa18bc36e88c5089e11245d882370d622c42085cbdd09e62a9c5fe800115fa18bc37a864f03a2042c45685950b3a113c8bc8bcf041a2ec43a585ed1e2108565f8800102162bf45ee85810b2a41845e7410ba4121d3c2798aa717fa300c085841f0c5e44c45fb410ba22e482410a81a909e62314859857f25da042c07680010dee2bf436b82b705b6475c5c44783a4221c9445d450f8a1e22823adc6c30e151d0604a85128e7f1b7c5ff42e385c6193c71182d51fe20e043828b7b242214848448d2e8de7095437947038e0e382436246fba8120bca379c00115f9064637781908963005425846eda16e4282001c7e900051b6e6f380028aa315443c44135826a21ea356d44d005e09dc57546538ca6098c33d46ab8e463fbc4d34247a156091a353c2b7216908de3278ff1046d1a96308931e882b3894394400da32a003424584150c091236006848d15aa147a34dcceb1afa355c4558d248d33093443546978c9e21ac27988f88d231754344c6110d0b161448746718c9e521a332c893021d195e3978b508c6f19343f195288c5f193c40e41038a8e040a17fc2ff0a4918ae05b924b083e47da314ca5d027e356230fcd57027e296a30ad08f29c1173e55c813f13f9171e78d82048b8b31342ba453b886214ea2e1c65b037a21b43c080b1128d154e0d58b6286cf0d9c2a945bb82c6219c2de408582c602122c4c2552aed161e0918c1508b6058c2df456d96fe1aa45bc416fa0ee05bc292456996da3b745a5441d8b2e10722b2cb2d1b5e29fc6784247848e2ef22b1c36507ce47622a9c25b1a2914e684e899d21a514ce6758da91b3234943cc8d7c8a571ccc8b5410782ea041a28ec5870b11143e0e9914689e31654278850f276207fc1ce450f8b2a13c44948365146d0ac615882b5051e0e9e1a5909f2b09062639e8bd903120e9c14a892e8a1726446e944e385a2007a1ebc2930d7e138c3c0835c840b0564a748df3137e115422187230b32269c1eb820485db02c4176405780ee015a27fc727064d13c62ca853303fe0e7443c4057816a057422d8056883b111c2ab84f1083913de74d8b5480f302c4134807908aa058c02b44f596ea328a268d46b099a0a42267c4f10882147a266c44709e2147a264c46715b24dca25cc0b3202111fe0599002854f06f41ea42a589e200ba118c661007e000411886b900123c6c66d800104621ad46db426790ce119a118c50709ca00fc33087470ba611fc05b82670e82056478d823084cf0ba40bf8947054a0a9c13341998332064c92542679ca2099c767412b838204aa06eccb301b912de980866c896706f40a481ec894f188ca9a44a189da151428f446d934e21ea232c5570daa0b7401743318662062a21ec15526e5062e36a86d31656062a1ebc1cd26c60bfc36c86d50a96525a1d8d13f124244e2148c4a118a909be0b0959e807f000413784e508ca0a441d8803f27b612aa01fc3b105221194272803f04de1ae433080090d6a006c1eb957f05ba4fa44fd8ac3202a2adc210c5eb0c5e33421ebc6ab0d6a0f5a1d8c413007d0a46272803f04de198435a8afb1c5a0a441418a8285231ad412a843c84df09bc148803f0d72198400486b508ca13941d8957f154e55a415b84f308da108483c8c35218e310a210cc79190214ac644858b0bba20da1d8c6b50cc201bc9588137027e30a45e54291807e198435a846509ca28747168b870dde195440e8bdb17ca27145f7426f807e1ad42728465140e2bec58a8b050dda09bc374403fa56a0ec4ab684e508ca108425392f5049a12ac148803e89570b544a380b5015e0e040468b7b0e0a14841fd816109da1b5a01fd56d007e) (q (ReplayFast.packedGroup 6 0x20ae328867a8de71bcc5fb482986160c0c05a82d1005d206e44b83d490330b3423f410b82162f9a40bc225225218e2408c3110c6d1ffe13582608fc7202c0874237846e22b23e4c1a907b24c62007c585001d1ab605b86ad123d1eee04880930db11e86016801904f515b6ace856c8f2302c418340db81ba036a2e1c00116821eec5e287a115621f8c2e182831a861e446a093db04c1170e3f186c11a921eec5e2800116821e846138c6d256a0f6c89985c307ee0fd46a080ff20f21ad412887c88b874ad42e191328fc735243dd82b317891eee6a480070e861cbc69647a198da00045a087a11a9213945e293e9119635023d0cd49000e00045a0956d1a82351c3a185c10e5a1b74a738d42878b0cfc16086c1000a1c2417987430e1a1b84371870f0e261f1c36582f5078a00e43dd47919dae352227bc9b709ed14162f7850484e7058413947899bca084a2b4c43f0ad11bf648089e126b51ab63c881f08d37070442441ab87b606aa31bc26b021d187e0df859d222d04ae09580fc88bb02cc22e85248b87093411945458fc635745754535a66a18da0c3c02b274a489c27e406180c2022c0c344ff986e34dc9a38b5889173f4c5bf43119f221f8c05b826b13e2513435693530ed90ac62728c9718020f6c62840e7992a039c62782b114b60c446ab8da9044600045bc861f0915016611183fd00b20782245d0d7256233e41ec8bfd03524c62188cc950562296c6df8da90622366424585d3272e35f2245c48b1a4a36a41588a5b0622366464a80e7189e435c1ec84ff03521ffa27fc12307a213fc598448b992a0ac452d8da904460c446cc8561114235f2188c311192a0ac452d80e7189e122c29a85d3245a48d409b8da91e9606a442489348a6b36fc2458d250562325452d949d1b51122e64a831101ce313c6df85950562296c6d490d707b211042e98f69270233aa220c59502460c9c3c7431195be3254188833f1b7d0c4664a82b114b6504c6d442b181ce313c1588c951b7e2b7c19f83111b6a00045bc8af925920fd420dc2b707b25092158c3111b6a039c6278c9513ca00045bc841b0562122c6de863f083e4bf4083866f063a0f641268451088224cc48f448b856202dc20d80e7189e325416a8381060e251c19c805507ea0f6438242b1856236f4692841b083e14d2158cda91b7e34942b0841b083e00045bc80e70562313a20dc00116f236fc6d480e7189e122c692841b0ac215146de82b18a2e201c04a84df056236646ab9221026e3b7a2a2c48b0836349429acdbf1b52039c62789e50a6622ec2e187828a671354403448b80022de40738c4f2a8a13542998dbd0956158c245453380022de41888db501ce313c64a91c7056e52dc2a2441b862236d469287a1085a53a467543119b5236fc37e8d250ac214d40738c4f0a6603f418882d1056e36f44f287891b32070420d84730cf62af449a869a8f13137ca2f88f30d951bf629a80e7189e14cc07e8c9513ca00045bc878d0a8b244c5fe453581ce313c29987888623039c627853301fa00045bc8535123e0934a5b83108a6b151464a93c90a6915160738c4f0a66269407e45359a4a039c62785331b7e36f46d48e45079e0f4c5bc872506ca07045fe8d992296137c43e88068a6736fc6d480e7189e32546958adf067e14cc4d586dd0a6a29cc69245358a6626ac36e80e7189e34ac56f8dbf192a0e043a894a70e0a15547e74533856e32546df80e7189e34ac56f84958c9e080a245c24d0623452c5fe42b181ce313c26a84df1c2e36620fbd33d09be3852083c3f707ea086c19c924b1f9601d2073cc9500022de408380e717fa04ce1ed828e820f32540738bfd07b620a2073cda900022de407383510266041c6928c951b7e0ddc30f8a5b076e088c0fb91dd1b32174c188410781ce296c0998dbd00022de41a88c951f920ddc6ab8137009a1e746da8c290c7e122c675831d0cd60ecc8118493092a4d846d440e7820e00045bc8351192a039c899883d06ed039e64a800116f2039c147c81107ed039e09981071b7a34940008b7906a232546df8377026e0f6407383df226609341db89891b52158415880d701d6348429990cb0436025431a83fd239a14d41a08e2b07660a3c7e0453380022de41a88377026e14ca158cdbf1a4a36a42b08133020e36f40008b7906a20ddc09b83d901ce44cc12689e503ae03b4158853383e607b404a81a9239a475c36182b70a650ac62948da9192a0f7c1ec800116f244cc12681330e76041c1db8989043618d41fe860f06720d04715875d07660c0c2a282411f81075e0559599105d039e39d80e701d21bf485c875c826704cc1ec800116f244cc1268f7f103106ae9bd936f249504ce64a8da90266296c0d582b721ae0eec158413383ae36a439d875d0c1e32546df810700022de41a883b722660ddc1268137106234942b092c10c6a174c10d81ed03e604cc04a85b90a2e169c6ab41d79b7e205c0d581070dba32540008b7906a244cc1bb824d026e20c46928da90ac22514299870b0d9a0ce433b830b1b6a02543348516835700045bc835114b6475c0d481ab1b323f241bb8d57026e075c2ca92270c16445c20f84d50a2a349240bc2b7102e206a414ca5b21ae36a240dc00116f2562440cc107288e325240bc2b70dba36fc1dd82b11b5214ce083800116f2) (ReplayFast.packedGroup 6 0xbb66fc88e3069e34ac34d89d5135a0a0c4c4873513e6491c89883770b02161420f81370b7a25da043c08701120bb417480fd22964fa412691db13a9203e90882d506da0f4c1f58272893b000443b4413935a022c83a89988803000444c42eda3ae238a16dc661040a0bb400484010cc2081416d800885db081433082ed0011101616a917111810bb611882db0bce50748428bb4839b1c8c2cc85950b2e0b4c0e682ed005d0b6e35c8a64840b101410288752a4d0816202823109ca00fc16d8413151e23d41024413a18e1014a92823109ca00fc16d8a8d11e2081459a44058462139401f82db081a52c42028413040a29da209c405046200fc272840d2962081416d90c714f5101601f84e5081a127445882db119a203c2098ac70b160004398840500b52336863880e916352c4042480f8e620b6c209920f1585127620684e5046200fc16d849d101e2a1c4668204901f1274206823109ca00fc16d880f14ee22c4102480f89ca1b0416d87312276203a24ec4e505b6431c2098ed70d3a2b42209c40d09ca08c401f94b104091036118849d0d6a103428e91ef1a09103635a840d086a07e4a3c440d8b86431c69a4085810a30140e082bd16f60f521ccc40d244d0b6e1cc82db04aa42042ee956d000e1ad49f48bda85b7000420982da92431c1c7b98630892f147c29380b305490b6e3a3839900020b6c2ee8a0100020e6433085e7001210fc24b94e88733000402d956d000e1ad49f48bee85b7074401f80070cc255b416d824d0002016c3a187470bce0e6400442db83a20b6c01f48d79242016a401d3d500b51f365198c69044634622e2c0b70b8a39ea041c6dd0105154e2a98b068f5f454418542d3805a0b4a34bc7431202452cace42d38cba0b4a32bc09109e90b4e16984f48c3b00bc5bd956a8c2b29840f742a581260a9227ac6d510061b62271c4e301f9130e2df85b726361eba25ac467009e0c2a1dad13317090e1e2ed84b483ff1d0c1368fb481bb07fc06e8c17000215a43d3800504da093400140dd89ca07fc06e80010ad21e9c0028e9b25fa13143a19159049a1cb42d3835d1a6107fe2728001000a07fc09b8697070e07fc09b8001000a0ed474d824d0e8645641ccc35d07310ed61da81ff026e0004002874322b2195a1dac3870002174c0028849049a1d0c136954707310e1e0ff8137000200148ac825c83ff174c00283b5098613d412681ff070e24943f092fc89eb00041da861500b5130e00083b500b6174c002892e876b179c2ee82770f9a17742f38277000200140ff824d0c3907fe61484c30ba6001404b80fd0b7e376422a84f503fe11a41da4615800a09b2261c001000a185426185e70bba09dc6148097049a1f3430ec26d16aa3a6c5a844c38c2a0004002805b0986174c00288d70b7e01341c3841f25fa249230ac3b30ba6479c30a85bf083e18740f6821b12620f6449990e1127e16642cb8263109124fe002893f128e17744828d72928f0014a468d6a927f001497e84c507ee31da499c5d30b7e107c00288d708b20e1c97e83fe9263174c8f385970b3218542df88670c3a00bc14592a4925f0e6c424492d800221fa492d4590011248689f82b2922b18d4318821b0ba607cc2df890f812a294a480ce2d0d6a0fb247ecbcb1a96563a47dc6b501cd17fe06f85ff0aa123ce1fd83ce91db2a6427248e1a272074c89f481b8382206a382c1bd070221b438288d98ea21b52202c34f0e36101495a48d18dbe4b1c89891050e0e160c2c581690875231ea8f8c14918b4f6c238485587ea44cc19c824d1efe0c0a424cc9f021d10362ca8e17240a0704095840d10aa2124576412ba44604aa45fc41f201d0a5614a901c86bb0ecc1ae4003a03a000a456c8651435096e4328cba82431fbc09040cd84b6033243fca2d16fd1bc6378887e857b024415e43618e3e0d8207bd2c301ed0bc617881e0915326ac444c2b720d91a4e398914b049a1a4a43ccc65067e2a8236dc24d026e407436d469384661d0a260d58923b50e86a18842d0c760e8202dc05b10f22db202dcb0f09822d9c02d82b32afe0adc5b6907911122bca02dc4c116ce0a0c02d44c18d2613045b648978d4e0f3a449c8b509550b8e18882e28d2709fc5b6405b80b62db2260c6af16d5016e5b5805b295a2d9a02dc05b16ca13045798731241e2daa260d57510f1016e5b5864d0e7221e4abf8aa70dde1ec42a388930466028c78f869f097e130434982990ad2016a449c893256a2bca449c8790dde539a43cc00510f10e269f0838927bd223637785569113001c43c48838b2a489c97689a103ce445a43ed1050e0e142433548798e861cbc5a7486184aa532242dce3d2b4921662a783fd1931213e64c8daf26c2297a159c85917060acc8428c448567213c622885905662e0a427c84f10b6218454c8c3e90c33114621885b00022c0442c884f11a21ad401f82312ada0814544485b8d46311242ccc45000e5234617484f98263114a0e8c2e81930324418841f026e48aa072c0e514851ace35786b30871127e2db85bf0e4e165c24f839c909b188c2a591f2802300445bf4847a9360782379c6f3150920f6909810e88a7114c051421395ee084a163c2c703b920ee67784751b0120e633e86750ca2357241bd13318a120d60008b288cef53fc33b424586ca0912419c7df15f9))) (q (ReplayFast.packedGroup 6 0x431c6af405d801221a435a820500ba0474097856322b2241420f811f231e309208fc137119e30a408f81cd0b7904be06e917e823f1ad40f4411d8d6a1f9202ec6b50fca21a435a917f227e04dc23490ea80b3334c001886900b20174126811f187a0d441bb8c831f22365402e824d023e30f409b812f056e05d4185811d016e292409f8c291a7d047602e824d19063e446ca811f187a04dc09782b702ea0c2c167825104ae343c42a957d23ae0f7c5f3811d030629243cd813f1a7e0ecc2f581a70346317c0bb89ea8307021c04a89a903a206cc3d48d8d0eca1584213851682eb0ce483c8be71b1a504c52486ad1a1e2764354827e825f3e446ca957f01ce1aa41818309067236344ec94131a1e02dc524411f9f22365416a828308e252dc255834705a60a5c14180e70d5212ac68782d5135e44c44f3841f1a7e17ac261824880bb44cc08f82d518790166669800310d2016402e411fa266452c61e94b717cd01760978d951cb2039c8998c3d229622045f340599b3621a4669812f1b2a18fc64189a905d2095c128805d056e3cf485a86cb0dba039c02c8d0f09ba05d469f8d6503060a4c1208be7076e0d3c958811f2681060e39c89af0d421a7c24187230cb20e74a224175810e1b8c3708d39086a1bfc3808edf0a2e0fd41fe813b03f603cc88740599b3618fc1268059041a02dc418866902ea04dc76f8d3e80b31ce452480591a7e4d1c7fb8c3d17ce0f9c149824480b317ac22685bf00b236320bac5eb089a048c9c7405d90d2334c0978d95049a366c641805d187a05d45f3835d01ce1aa436f93d90e1105d61a88377026e0f6c94e86e9043623840d481ed149101760438d9b10d2334c0978d9504a2095c31f8c8305d20edca5b8be7069e4ac40ba82310d8a471c37191450f961efc98a81830e220e441ca83e300b9060e31f81828463366c958834f025e365412882570c7e0ba408f8183a682359208fc08701ce1ce464189a90e22047c20387650ec61f2c3fa87bd04623cf436e86e10dc64c54273839107b20f8c3ae910f1b1a183c112818284630c5c8a28319072105d635492e70dbe4b8496387070b4a10ea097c0871b3626a417486612a86039c85a82b7025e30f497094b717ce0d3c8a592b1258e00f411a8259023e101c87f412faa86039c6cd90b5056e1b7c1a8913306ee09340ba8311025e343a0bac13714924d1c69f85eb144104be181850f1b19000e118800319a6320c097823902ea2b3419f89ab056e476c12682f2865f193c8ce923d0efd08e6641823902ea193c8c9919d247a379211cce37159a0adc1014175959a363407e94b3149104be5668c83046221a46ca9477159a095444494b6800708c4434817525ee08e426286dd000631fc09780070b8104be97b84e517c21bbc95a86af1b1d000e001812f09ca1bbc1d2412f8e760d941f3952f296e38dc197872923aa04bc40f44c5898a1cec6ec836507ce52ec2e48003127604b4a9745c9800e4bdc63f8d85067e27646859159026e30a44408d3b11161722262d2f7098a2f846af93891b091316272864f241648f484e9569074b1a4c43742398472001435987c28473316c00485c10dba1d0c398872d174a539c6664175846221a454b84c51592000c138824d10ba452c53c873b06ca0f9ca9783b3227a05d41d282390f8a52da262c6b50e861cbc55d423190d221d41188789159a365461e8c8304aa0cfc8a594f71cb22f9c1e2cd9b04ff55d4073423190d221d43c4823125ee31fc4cf8c39098a09fc6c7869d078a3642262c0050d5e1a746c74231959213141188ed712de2b2a118c2311dae55d456544c5898a2aea3c4c78900061e245668c3d19060cfc8ed8d9b058254ac85a8be706ba039a3c4c24d0f122b3461e8c83067e53dc2278d9a90eb21a4608958919a60024119827f203a3332437d4ad17c51e26001824d04be1e24136444f84be193c227919c8f130014051864f089f23e4227878890d300045b18b1f10d221ba439c26b000521a600080050d6a1abc4348b5d16be4cd439c879890df00045b1886f0e5e2d32437c0010e862d8a434c001000a1abc3778b5e80b304dc02c4863821e1d2c52a883c8f8b1f148ea432d865a0244559955690a31d5436947a58f4a35da425d047021d092e2a1824a908b52840734089a5c20222252cfc9094a3eaa297cfc90e323fca250c3d923ba4b041f9860f082714bc3854401826e1ab2044d54301cd021e043808900661cb44c49575080102262008087011212844228731210a1d0c35786bb1312104c425828310a22a642e5484b8826128404388450e621d0c35789890d6a0224200828310c5104e20992250941211625080890802104c42288b70ffe4894425484585b6021a250c8bd010e12844c48ed70e621d0c20080010d662734516869ba7b61f8a250c087011210040008283145a21a49f486931399022604488db010e022444e87310e86100435a86af11a62624aa1869c811302242099079000237e4439449d89da12843694413810e104c00387430e5e23ba209c49d113e021c209869311ed104e043889f0e62483c47f4401810e0bb600280dd0e8d022e003826c810f241c04388452392271a043c9c70826021c461808b144e238a045c0011bf22262043c401138e021c437808b01120bb44f691c713aa0c444a791d313e5) (q (ReplayFast.packedGroup 6 0x1c742418cfb1ab6158425a8d590dbe3dec55c94a7052912d6465835689070b4c73a80d3083e0b4c1ab80dd233a160c1a7873901ce1c749638679049a0b0c52e897f106d0b4e1ab834f01a61ce407380dd0e3a34dc68382d3083e10d46bb84830b4a19e4126925e85a7360c683871f258226cc40340d386ae1ce407380dd0e7650b406982d31a6e2f741a785a90907341c20f84351aee46749638d8085a7034ca1680dd0e760b4c5e78bf117ce2efc30885a9083e10d45fb919d212e3002169c72b0e72039c1ab942d22a60b4c06980dd090634fc67d86112582356a241c0d30906000c4558d0e89070b4c06980dd0c22120c68f92c11b75120e06e871d166d0b4e1ab873901ce36346f6863d0c8636946d68d8d0b860374451919c81a750b41ab873901ce1cec16980d30986131424184b4898b50b488e8bdc89071ce407382d301a6130c06e873b09062f9c3088685179d130e31e86431b71120e1ab942d069e1cac38d40d385a650b406e871d247a034c9748cb881a71ce407380dd0e56120c35884c31ade36b423a80d28987130c4738d808987239c6ac86a51b35120e6d78d8318823672169c73901ce037438e82d3090648f42f68b271b06367421c8daf08ea1c74308907509aa214482e448385a650b41ab873901ce1cec6018d83290236ea169d42d06ae1ce407380dd0e761cac38e82d3179e0d3c24192471aa1120e2e18d371a7e184491e85ed197209d4593856720ba1bb482c42d3a85a0d5c39c80e70e761cac1698bdd22a635dc2418ff71485120e18883a582ea31ea169d42d06ae1ce407380dd0e761cac24182d31b2a1a246d242d385a61ce407383a50d22000c5668c830d62548a1d2c7390e3a48f459385ed01ce037466e86b1195d0b4e395873b01ba1ce40738357285a120c1698bf11b4a0c441d242d38e561cec06e873901ce0d5ca16848305a636540018e0323390b4e39c80e701ba1c740008611263e130c91e919d0622107c16944c3a372086c06a92bf2495120e31e90b12182000c20f8483096a18447f99153143e0cf4aa244b5a6822fc2241c691257a2b5a1abc73901ce000402d8b59169621fc2418b73251e2cec1ab8a6f03022d54259869116c512ce38e871f103a1d5490444278c2249cc4ee90e886af1ce4073800116b22dcc44d873b15fa1cac1ab873f1cb22d541268426890700045a58b5908c7160c06e871d25d10d5e58383570b06491a21dd1d90eae477a203cd810c524922085c10b18010ea65ee82c3143d0e967fb8a5081bb03741d481530e72039c0fc83a502961aa400085690e7603441a78b39080e0a5469b8e59049a095c46880db084e55f40bc44278e3a1c8423882d50a4208042fc440781ba0e940a5873901ce07e489880dd074a052c00085690e7603441a7873901ce1cac2d19246875307e406e83a5029600042b48739257a039a1d2c73b01ba03440008569229609341d440dd800215a43d3873b01ba10342fe869b182d031e28e80c6872b2d6c504439198960954583426f81d209ba1c1cc170e890c5ea1484b4861b32dc3a140e18822038203ec07d04150b9e00485ed0aea0b9a178c2f106f50b6e3998382806b1944327944d04c600bc01a867c85a728c45948f13197103de9e380f684cb179c2f08d3e800b001402d8033175e1d142f38b4515322c8a002c00504c90b2e01982da852b06440198c72832331cc0c88b8f00021a4c58442898d3a0db4186419198e631bc63886b5256a2e3a0bbc3d9076102fe05f810e8117022c41e403380661cbc3968001051206445a9817716a1064601980070e8e0a24396872f0322222c6b4850b0bc6242c69841918512001c3a3817707fe001c3a380dd0dde0ae4136824d08c505de003874701ba1bbc32a80330e5606940c887a70f661f8c99a829525d6555411d81768323001c3a380dd0dde482c0d282b90ba600cc397872b10922a6411d8277032241dc5178b77053a2a7a144c28900661cbc003874701ba0004396957516a50a26003874701ba55d4003874700661cb439787130e1e0ddc2e981370cd6107c2d385bf1a610a1e2f385c284ff06a4a63408b849a022a043c0870f81017e043805e848b021c8874241810e1d9a11cc0870ec508c6043875e819f021c06741e9810e1e120d9c0870ed1069e04387648347021c1444183810e1f420bbc5d301ba134cad6920b08ae0b2c11e909c82eb2b146c181751aee05dc327923d1a0e01746b74177810e193c19f83f50f8e07ec4ca827702ee00ac0c1870d0b823dd408085590dba0c8468387851356482c317877b056e13546b2906d05ea09342969213238a34da0c1c2770c9e1ac48ed80e7049a54a48a58bdc82ef0cfc327919d23b6093412f8cb5050e0bca0bacd83158a218412a8a43226630dc6c18ac5067e266c6b780fd02ea0fd41ec87c7043612cc21e886d08ca0a4436e870b0aaa159c267827682eb03f45628d8302ea35dc0008b5904aa0cfc9648e59056e55fc073417581fa35bc6838d83158a01762b094a723b61b7412688a88007000c02e8d9c825f02048b7411f8136453202ecd8b218e358a02ccd6d227d000e001805900ba18dc43988690622047c48d8cc914520b8c82b84e5195a372cad386ab115a064cab2411f90d218dc1888873182233245149057195a4dec456405d8006016402e811d9b0a) (ReplayFast.packedGroup 6 0x122009c033081a079401984e500621954009901d247a014a018c03309ca004c01889bd0f2500c6018803309ca002402991da806300cc272849100a6476c24880130062012c01984e500aa2234133888d0de2195459280a301660cc42be83eb110a149a02ac49100a600cc272804b0062004c119800d00aa3d140598b25014601f4015836d0522217c1ea8d0d07d201a41a5818b055e0ab43918185031e04d2059c0ad123207ba034c1610d9e01a203ecb2510da119437b807c81470dac453407d964a21b424e81110afa125a02ac49100a600cc272804b0062004c59291db0466219c233814f09620ebc1cb855702220a5c1a582af055a307c8b34053802600cc2728031009608cc0068001217e260413d805300aa00ac1d7844924ba125a02ac013009600c485f8033046600044c0827b09ca193c592800d18aa35745bd83eb0ea204a439485ed261a3e940c540538c9e2c940f781ed015a04a4137857d005e112424b4013806200cc025823309ca00340008055049a004c85f80530c9e09c403e80b3005624ec061840b2ad2028c0c080d7a9e20902061c03309ca467402940b3801a00cc272804b000208cc02a80130062014c3278271028e357203ecc0516f608f202ac10f00a700cc024c40d03c900c603e8031009209c408740498062012c0dc81c10066139400680c303960024024817b0c4e12147354049881a035a018c07d0032005c02581b9037a0704019823309ca01543a5815b00921144264803100a62cac1f480dc80a7006422884c900a602cc84f81e30de20df20f1c017060100c627286f70dde427c018415b8382139402a81e30879037606e86d480ab02cc0dc81bd0382023c02a84b900a2149448c87f702c22cac1f4818b01bb1c941f8407d809606e40de808f00661394006886d054601f401984e5011e012c0de81c1001a08546ae919d08220f343b940a38066000c21c815b0d5e028c06e88bf19ad0856019840d009608cc2728215018655fc06b41cb881a1aec6c98da31a9e072c807407d809606e4047803309ca00340de886d05860b4c0b086ef04e6070411982cf0db20b747df83cd005e01ec1578ca7082e104403e82e685a71b541e583cd06c21ca2167c4e5213a55a437b86f502c2379427e802d052e01ec1578ca704150b0e019804b09ca023c0de886d03720034151c46502c202b41434111815a0a9414b85230a3204441574287837a023c38282dd079a03840174273811e06f4436810f0cf61c1422482dd07963152119c4e502ff0b54139830902fe0d2413482330f06024c407423385aa09cc184826902fe0d24047823284e7023405580b1101e08ce0de81b904e5012e019840d009607962c983828097012c01984e50c9e56b440881e509e6065c30f88f90fde24ec119896283cb0034019804b10221394ad6864f021e23e427d8d5d04e206fc0a3c12929d503ae00086a3226610fa025c04b1022012c019840d09ca03ac06187450e6232dc66f8be1001e25ba075c033081a305a025c03309ca103402580c30d3a035e65b874503ca1fac3578da2818700cc075404b818600cc272864f0002012c006919d23b6498493d8e27247a1e9a061c03309ca193c000804b001a1d1c11980a30d3a49ec9308e27247a1acc84287770d762fea025c03309ca003400086f701ae012c0a389ab05b2030a0a3c0010066139437b80d700961034075869d196e240447e81470e8a1a5c2f1882700422b3a075c40d0545012e07581c7059e4b9402592df1cf6247c02a880881af00cc27286f701d6035c690857d050e0b3c6e24287806613940068cb1050e193c227884a850f00cc3c941e58bc623f40ad41e383ca078c50242778c9e52dc16e94bb037a0d9442f8dd907ce00343c6883f093a03b4056891901c210f41484241a10228b20c0c5e5050d00963238645068606ca009c025002656b413d4169807e0c3206ec7710d661aec6aa400d801a03748e740d3a33a1392006c0dd0e721c74073835701a6090425982c305a60ea40c0800d04ee35bc6d2923d02d2337213bc73901ce1b7c38e84371aee48f413b856711b910de39c895b01cd00360738db9247a17b4677800d10761ac482f418187520b4c16180d3048212cc1ab873901ce1cac0c08faf1b01060639c80e70d5218f41a7872b22a606042c18ac51f92083452143a985a60d5c161834f01a60904259873901ce1c742e18d371ab2239c65c923d1aa223f472c825711a10b4e6ad80d3048212cc6e0835705861ce4073834f258e160c6c142c381a609042f7835701ba1cec5e7810b0e72039c321873b17ba160c39582d30751090606983570e72039c39d871d04822f3c5f88bbf05862fdc6018f7b150a10dc3218b9d00ba300221bc73b17ba160c39590a5143e0b4e4bf916b17110b0e39d928f17b9090606e82410b8635bc68c82c327663692161c2411ade118c2e1424185a60d5c1a780d301ba120c25a8583069e1ce4073872b0586130c12093b31b7509062c1834f0bde4a3c4e88c4b0b5243a48ee871b086e109409d86470482445419586e91921130e9238d1e858725fc26182c31465130e94790a514ad12d66a88cfb01ba1ce407383572b1a356c2b0863d12e61cac47486e70dca491c8ee92c10cda4b9c4ec858f0b1a1864020825101fe091221dc71d0e4210ea241c73901ce))))) (q (q (q (ReplayFast.packedGroup 6 0x1e35880088007001c1768002800f000c1658003023a000c025800700662f92003c04b0006001c0848191049a004c0e5826d00050646001800710c60012084c00100662bc2025c0030c9e012cad680070026218c12f8007000642142e988c6818b13d410982d924f501963bd81e88007000c0628d951b3a1adc0328d0f085a4bf41d08d9a818b031413582151b3a0314aa180e704d61b7c3ac82b706060ce438486b1000503166ce8acd00ca343c64180c50212366a062cacd018a30f46ce8c8309762f9c0328d0f0006157c0c88c6729cd031656680651a1e367464180c5021301746c640c581fa001a032c9af000e000c03281e31b3a36342b380c5159a0c4405b8d950d6e1c3419c807525be1ebc13483330212306a062c003000e36746c685671906019419f92311b2a0314a9141e39b3a00045b18c3d0006001c0f18d950d6e08f45668c8303562f9c12e824d1cb23a6c1e2425d880244fa11ec00303c6365435b80010b9a2d8a0f1cd8d00ca000c0038311018a2b34a918c8280cb000c6c68d9d0ace09940068d3f000e01946ca8311159a320c78094a70c8218c20c8c2bf01cd022e29d8008809b10c4004400780020134003819116c2291c61d8d9d20ae34f4899824d012e078c0458d9283c74dec6f34191800e064400181e3190508ce2b385db0c71064600381910006078c52441918446000c1338190842b476c6cd408b806600fa003c08b1b1a001c3f2408b8116361401f8d8c8117000402d804d05660d4463e8d8b148a000c0458d870d620854563833f057e3f247ba8d890b8619c4684421584d63634332800481171934000805b042a2f7c6c6808b000908563498d8c83cb0f3c1e9834d03520b1c1ba404d809a097410a84e5190636346ce8003032307947b4404d8002097410a804d17ca367411e8a2c809b00041198b0d19062e4c63e9057025e01340c84233800608cc5ef8be70446099e2b38f3e8467000c1338233025e36546c686b70ace1c3419c833f159a0a0c23888b501cd099e0008bb316c508ce3498d8d04461ffc119425d842a00045018a13149208f6349812e84770d946e64215806636740198d8d0066085464142338f8e2b3210ac0030ace2924111863903cb176c6b241e38bce53c20e5c6bb08a600220d2c65d00520b741b580a311724e82097c38b025e00fc39887430cfe1abc26390850bba368a097d2b507161394097801b154e55cc146956920ee00142f58329145e4272097c38b007e00045b78005063a04bc9ed8096825f11342f58123025d063e35886bb01cd062e0028d36830b4fec6a841818d5223ea0bdc5a7227d05a608a8ab282b700143eb414f8a1a348a05dc0050175052e60b814a826b038470c410f91c24a72061c403048901f631f887c809b452c36d92b080130024176804c801301f4004408982b20df203ec04d006601f402684390002193c0448ae9174e001441e824d018629c4a59805d141a2e7c062826c81870134327800504d620f2044c07d009a10e40008089021e09ac06188cb14c5030e02680010d26016c02e8b188113013400086710e6202243a2407d809a000403e40898d263b6a03ecb8b0e621d145c5869304b9013641a800900fa32a421c8c650186013460e913f2266215409b824d077a1cec66e8565098212842e98089245a1e9a044ccef195210e46698cf328be4b8420f8844809b10e40268a31018601f46958cef026a33cc0444135809a28c40618d2b00fa070402a8cdd0aca289c5d887a7256252fc31c40558382165402a40c3954210e443c80c3049a476c6778135017e307209ac439154221e4061824d23b6013407e8a30818710e463291331e020bcc20d8c1c80fb10e40268a3118ca24e403e8c1d00120c4455088791e021f1c1ec821b018604dc958837b176209343c640c383e607b49998095037a479417c82b7049a007c39e407d8012384407380c319de44cc126807c81d7484c22c80dd84e2097c4a18d5c81870134518800906222a8415f843880fb476c004404d809a33bc00484c100f90136004807d06a2074463284390d823f2465c8377026e01346548cdd293a174c916879480fb10e460e807d1762030c5508563296e33bc15b80dd216a039a06ec43903a23074004807d1762030c55094bb07ce1ceca5b856319de037416882b706ca24e492b86ab197204fc3f840dd8dba1b7c3ae80e70c9a216a061cc65018610e203ec43918ca01f455080c3a966337203ec009069e3374632843904460dd412683fd04c20ce4677954300fa0c0a05fd133049a0afc80e80e680fb1a9c073406f8c860b6a02ac9351b8501260028d50806300c40028d58806300045aa8005080e36b2002c2ed0026001401880010066012401f8a4a809301240b4806f20ae23f2024c03f05762d0a002c03300aa0934024800501d50156024864f10961e9a024c0310092501c3a2404987824672002c00505ba004c006864f075622e412f8096800b193c00695ad006200144d591930dea19dc8d98b7b0fde08f41978ce0800b476c1268001006201243d387ef210209049688004809300c43f7801305aa193c425824d0cea48f420f87450b96031c1c480c08063003401882ed0dde482c0248053a0ee1ec2025c271017d01260d286ef0572407499a92eb04761e6422b8abd04d60a22018c2ed2aea) (q (ReplayFast.packedGroup 6 0xa08bc075123e0b440af8e7b022e17120afc44702bd06160aa88c882cb06e40de80b725be1ebc40c414b89aa04d6302800281ab1e5c0014067867611e201fc03f025e2e5a024c42b001100762eb8008801f003c68f8da5009203540e8816502b2000c6bb858b0c22425c6dc81a11896019c00e893681ab295c0248da5001e03540ff8c4a81ab35dc64880d5001e347c6d280491b7615842e888a10c1e000c0e5879680d7174c2f593b7001101266d2800116e6354402493bb14ad01260078da502ca000c0248c4b03420632024c00f1a3e35440008b73192205940018dbb1b4a16142b0913f026e01ac0c881a903da07c410d809523ba05ec28b400f9b4a003c0b280d50092012c00481350bb635da09ac04b00123d9c6dd40498296059452b800116e614bc6a8400f80022dcc64889d7000606140e181a103c6041c48983d917ee138ca5b8049297604d4595800f037206f423f849a838700045b98a57038606140018d7701a6002452b8da5041232420c2c0031b4a312c0e48c4b1b4a00045b9820501ba0612102c04b000636946bb80091346159c6dd41c994ae27146bb418d831a51c20e1cd51027e17620cdc1a90c3905960cd8c4b00ce05940cd8c4b192207241ed8bf71b761cec6ef8da500022dcc4eb81c30b2a47cc1028d1f04ba278c27790ab005d070e0cd8c4b192207246dd83df1b4a35dc0008b731aa2052c89f9133026e093412e88171a3e1fcc0e141659b76059468f860f0336312c6d2820502964b020b2c1650336312c00080dd16e505960cd8164839300045b9819b18960a3c648419b992207040f181c907b2066c23b936f1325066e0e483eb07d2275c0f18a2717ee00040cd8b728393275c0f18a2717ee07040008b731e5a0f4c3938b2b240a1a040cdc62301da02aca28922082cb019c625406b9a3e17bc6dc818d211a09fc289406783a201aa010c021226500764eb83b714ae141c2e9801d16e64dec4eb83b70a0e48b42dc85bf0726073420f8095031a145200ec165003a019c2dc802703920a040cd42058b2a084c2e992c10c1e47cc26a8807083e16f409b81650409084e2ca85b91f8e04dc102d13f16e507fe6dd8d1f076e07443d281ff09aa47cc421860f0ba64b020ffc00116e6201c20f937b244d01ae6488a5715b600045b9913f026e36ec0358da4830b2b6c0008b731b76061452b81e3189644fc09b8c9100d71f1c10d8dbb15b632440f18c4b00d607b470e8002830b35440008b73027e06120f1c1a101f9072e0e08a570352347c6d2800104462dcc67c8f4b1aa204dc2ca85b91aee174c0be8dba838700045b9913f028204ec2c18c9106a227440e18adb249607b468f81a925820a3c1ba85a923ae185c1ee8235084a09120e1cc9100d700045b987e705d200041db8b7313ae06a40df94f323ae36e415b81911a3e10f44aa806a834305fc56d8c910342000c6028dbb067e07043e383f504360f644c9882c834305fc56d8c911aee36ec6d2861121ba1f1c0d4821b03da056409b85d883231584360913323ae44fc89c803d06321edc15b82ef294e144c36e87f882fb431c06a91dc8093012409ac73b29760f9ca5b81a905a204d400180331aee451c6d2416f9bb20d9405b80c501c2057e22d82de826b37641b284411e5a071454d817d09e21e7432f411d8b662b62075c4990996002203fcc7b00fe03ac07cc033002501fe63d807f059631da075c00518f50376899913f049a100203fc001161631ec002845307361992025c07f00963c6c61480eb02be04dc06e80f8809703ac614815f1e362df4001804b00b3016c5048b07138a2d62025c44d0bd616dc02c8c2902be3c6c5be815d111e13542c081370246000c03f804b100617d4a448611074a4e3a02cc44d2a621084614813702be3c6c0758b7d00fe194c07c805914122c5c5838afd0aa61ba202cc0eb1e3630a40af8137089a54c4210865300fe03e402c8a0a81f308140978b85227e2bd2075cf1b01a5037699a890a81af1d3439440d396fa11342f58c290b6e048c393827901a6012ca44938e81a72df422685eb0b6e1c8c3dd849e818b0d9407e80b70e76289c09a407f889a53a403f844d2a6202041d985eb185203e40ae8a2f0b6e012c1458367254a128ca44888f19ee13b419a832d0da901fe226953101020ecc2f594e912e230a40ae814d145e16dc091804b271e2f641458723291246243c082aa80f736ec4da8e9a8097113403f857309a5011e00b80190cbd004e075801309ca56b4069804b2a3e0e7413580010c9e467455480dd0ec201ec1548671008e269c00480d70ba6179c2ef922d018a05cc11781a1025a209451e40c58c9e031206bc04b049a000406b800881f705bc2a0951081a7004c0698001009632f412681fe81a715d4009804b01a6002407d85d3239e174c225847d0486070c14d932318c103ee00984e50aea012c069844b0ce600243d1848901f60c7c8c240fb890e1a542a3920a81a7034c00940dd8096004c27295ad02b23e5c06e80130096139422f80eb2b5a05647cb8c150ba60934000800901f61aec12040fbab5a05647cb948f182903ae009822709c901a622c886506be03ac2668557070203ec034404b8902004e00280130096056401f404b8012004c35c846880270024009804a821350f41b1404ba83a2f52009c3ff2109) (ReplayFast.packedGroup 6 0x38244d1444184fe088c121443f839a451c12b443d8b160b6221cc351069e085221bc07f05da0b7c2b782e68863072c9588200885b0ae46f682bc8857447c07344258576095455144218aba0022153c36d054d106e2e1829521ae00fa20bc3ff07ee0ac2206c3f704f5102e16f9165055906fe0df80028813311c0014407aa86039a002c0052b29003e002800e80b3001402c407b800a01ea085c00502150e46002839082a700140a940d1800a03421cac005072902fe00280be82eb00140ba4401800a20ca1ffc0050f990fc6002880287db001437940e5800a0392008c00500210f760028858878b001442743c1800a1f7a1dec0050915039e00280e6876b001427f43af800a51d213ac00504e90eae00289b4875300142e743a5800a3f4a1d1c0052b3505e60028178804700140114143800a050a1d0c0050ac90e6e002846e873300145494217800a085a1cbc0050fa50e26002853c870f00142a74383800a24321c0c005104508a6002822886fb00144a84363800a226a1afc00511290d5e00288408697001435e4343800a270a19dc00513910cd6002899a866300144ca432f800a25e2196c00513e90ca60028902861b00144844301800a17a2177c0051b050bb60028bdc85cf001461b42df800a35ba16cc00516b10b4e0028c08859f001464542cb800a3262161c00519f50af60028bbe8577001459d42b9800a341a158c00518d10abe0028d28855b001468c42a3800a252a145c00514650a260028a508503001452f427f800a27f213dc005162d09e60028b0684e7001457e426f800a2d2a136c0051739099e0028bce84cb001455c425f800a2b8a12bc00515ad090e0028a9084830014438423d800a36ba11dc00517e108ce0028c20845f00145454227800a314a10ac0051711084e0028c2c841300144724205800a237a100c005150907fe0028c0283c7001451241cf800a288a0e6c0051589072e0028a6e831f0014504412f800a290a069c005143d00fe0028a3a806b00146ad4031800a25ca013c005192e00d401f836507ce4fcc00280d3007e009c52e812f0062360401a83e706ca0f3c1688dc11b5a088c39d89ef031e012c69385611142000c54d804719a9063e0028dc1004e29746c08dad0012159c2ed9360825f00140008b55006a00fc1f3836507a206a40138a5d1b5a088c0978cf91ab104be01a803f07ce009c39d812f076608ea097c005025e3702069c0051b82009c52e8dad29662b8201fc00500022d540138a5d180200fc7fb8d58807f00146008035004e29746d682231b02370401f812f000618442e88d2701a60e1c004412f800a36040138a5d1b5a088caa4812b8466002201fc005007e00045aa80351b0237040138a5d13d2003c06dc73704460d3c8a590d706ee094412b83d907c60f8409b813907fa0ce41a081e505a2036c001922d0652174c01940db8b16228483a871b0ab61024122403f800a00fc5704097800a0d3c9f7800e807f00140138a5d2966370201ac0051b5a00140008b5518a20d440138a5d006236046e08377026e2714001922d0ba617ac019cf690011009e002803f15c2325c0008b55006a31441a8802706ea0ac412a8033001d00fe0028c971b5a00045aa803518a20d440138375012e0ac41268d5900660974007803f1a4d025e0028d811b82325c6d6800116aa00d46288351004e0dd41bb83d90562093409b873b04ba349c2b089150c1e18443ae8003109a140201ac035000a27bc0e080fd012e0ee44c981ef08e6187423b80ab074618943a9953901d9025e0028dc11b0236b410d8097073204ac06d91dd1a4d025e0028dad026e49240ac8d58807f4a3c6c04035800a000c6d680fd1b8200045aa8c97012e30041a7891306ee349c09b81a1007d00ce0198003012e04ba019c00500022d5439d89ef144e36b4628803306a20f6401a8ae11b820dd489f824d026e1f1c10d81cb0c460734a7381ed037e24ec004818f2a45073600283b31b821cec36e8dd1294e170435f8561197e349a0e5c75d1bbe1b7449d901d0b82063c0044035800a27bc1888473006a3dea097c0050bde04bc1888d2705d2314401983dd1b5a19840008b5506a237041ba913f007a04dc0d087b723ad06860d481f103da025410d91cd0be21742097c00518a200cc1ec800116aa0d445708dc106ea44fc12681370f8e086c1d981ed039e546204bc005144e000ca5d81a91b5a00fe8a38d8080670edc0008b55004f00146288dc11e0221545704013889220aa002c027006600144768012804f00140d08033004e025c12681cb059604bc01f8a1717ea29f455a8bb8839700cc0e680270396025c135812f049a000416583b515e9073617682d50396009c04b826b025e0b2ca5b82830b260fb43a141cb800a068601981a0833b377c00140f98b2a000a042c3650e51009e00280f905da001401394b10b8d009e04280050096072c16580330b261d142e98159004d02161768005296202140e582cb006607341f585930e8a174c00294b105da012c6f189bf02b253a439185971f4a115415e85390339073600281cb059600cc17685930e8a174c8f394e90e4e165c22a82bd079d072e0028a9905d906ce3da81b280cb019404f41c990ce125a0e1c729040222eca4b88bb05aa180a0d0c04b002506462ca85970e46195c0e6418da44e))) (q (ReplayFast.packedGroup 6 0xc44aa180e70c8600ec15e895d05710dce69580270622183c7c7841f06e652c4240837c86e73e3c1b98419080d120626f847d24ce201c2e144198c1e34ac013841909be4b8423ed26700691066695802706220abc36f847c86e734ac22f844b0ea6138c60d42638002013c69583110382098c1b083690ea61bac1e983d1059a1c9c1a6872501da105c055912103e20dcc33d4263838211e40ce800301261c8c20c82628077137c01d86df081911f618882af06fa550c13580e7216a0adc15383030faa0ce4003870884c7187413188670cf511e60e0841c88ef24f420641038b02423407c40e981d2036406f810288eb137c01344738402026c15e446fa56207fa234c63f0cde4bf422683aa8887110c223857488cf4dd40ff443d883e14ca206c23d20ea0bba1d1c33907b9077607c85b8823714fc03140598a8646a2008c0110396063c02d82230f8e21fa008c18f10fe00dc15d827b0746016ca4e805908ce00440d48002802309ec43f80370576063c027827900220e8c02d949d00b2119c37481dd04e6025439d90d7282604d41ec8339070a1d7408d8306874721fc01b82bb031e09ec307823700b50046027818f10fe00dc15d8b55002210f41d1805b081a068a21ec04f04f210f454a43a3831e21fc13d80370576016ca4e85d32a86003c233813509aa201c20f85b70745119e07c856880232d5443f80370576039c85a8011056e016c2b089450e1626942b6440d81f2183c96085d30f1616dc89084168347016c43f860f034504967c8800e806f063c02d827b05b200dc307910d0ad2012c2274037806e013c13c887f04f6063c02d822300b20b641b18003083a1604391841901f2081c26a83af0f0209bc2b48b55218218e4970841f08aa039c33d835d001e04941394059809e016201bc50700b6013c13c887f031e06a4174835f04f63d2c11181dd006e1034a09806707be0d043b5855b0c6a185c16c434b89220d2a180c49106010026249800888cb156400444638ad6002222cc4af0011108e211800888af12a400444338866002222ac5670011114e256800888a311d4004444f8bb60022226c6b70011109e2f7859e8007181c001441d8c12000a20bc60b000510563068002881f13ac00143af89e6000a1d6c4f9000506ee0dd8002870b13ec00143698c4a000a1b0c62300050b8e3008002838b071400141c18382000a125c59b0005081e2ce800282cb023c0b241178096045a0cdc65b0839065ead682e2823b103c08e40d7811e092a05ac4c908c101ce1b4841480cb1eec23240558e460d82027c04f00aa035c43f8065031e09bc13d805b06c60b642b4858326c244347b485a90aaa183c004841f00e64f1c2938095016a066c0ee4065809e015406b826f244604dc16c856921d10156001805504de013c02d82d90ad21844213818f0c6215543ba935a80ab013c02d806510fd013e0cb80270576016c027800309be0c6a027c20700b6013c00782bb10fe01541d1880680ab016c15d887f032e165402a827b031e52749038806847f25c4001420790fe0aec02d8197004e135426f8003047e15a413d949d031e081c3a98e12847f0aec0cb802709be000c26a805b10fe385c8f9818f0c1e09ec11bc2230ba1013e20382bb10fe065c01386df046e09bc135805b0ac200ec00192e1216a135415b881b177a0c240278095047d08de43f8197004e016c4738d970011065e11b81970dba0a0c3ff837f857621fc2b6894500b508de1b1887f0506039c17184ab116a003a0cbc87f0506039c71191df001e1c8c449887f057644c476a841f0746002407ac5eb0b6d0196025819680730dfc01c887f00b60e14001806505b215a413790c1083e08dc2bf80f50ada15543918b810e0d0e1643f805b070a065e0cb8008870b039c01c8385137a15b21c2c039070a26f4007438580964b9c20f826f0b0a016c16c856912910dfe01c82e90d390c6e83a82d8832f159c4d182d880cb065c44180e7083e1164898800e80730c6c43f80270dc61b8417483af04f2016c283835f04f60cfc17982f500723c04a5987c707be0894032431b85d20ebc013887f04f63cf4007833f0d8e18ec37d4313a03a039a170c5610575068e2b492c082db09fca5386dd05121b0436f80e70e72068c2ba8d2102da034c9f4914b001e09343268679097e1ec20b6c16d05c252da0d1c27f294e1b7c07386e30dc21b0436e833f06260e2c0b694b70f8e54042bb821f044a068c7db431384fe034c9f4914b27ce003a142c3f1000a016a0f2c3710702088c86b83fd07b20ce40f282b705aa009c85a80e72a86003c79e800d138108fe1898f8f001d077e7a587c921ad02661b88343047a0fc4167836506ee0decad08b030e2e09341bf8027297652dc0d482b703b6077c3f886cb01e6087404c86e10dc6137412240f781ee0ac2118d2b1057903de156828b22ae03da0d8d0b51102039a07bd31907b2105a06bc1b10b2a129c07b801700520dac168878f11e6035c11f82848363012c27795af088e47cc05790a129a103de954838508b603dc3a9881480c3002403086b7070d01861118001031e141c1ab8225043e4bfc97e8e9b28460eb401f841f0866094409785db089a04dc1bb913f06aa0c6c11881a709aa1dbc3d4851f22c206c42aa84bd228e0182226d2270b7a000c2c086110bea) (q (ReplayFast.packedGroup 6 0x8a407e8aa709aa4664abf800d00ee1bc416e86ef0caa01e45bd806505221ca41fd822d211501e600a86f10bea17ec30781a9073e264c0b481c880ef0c7c0314069800603f4abf82dd16562a9c8cc81c1070a0eb4029c05300ab307c4c94053852200bc3a9819c805b007c00180fd000200b4abf8739154e1bbc02a8a9900a5015626a800301fa0154034831b00b501a600782b700d209549648077067e452c0ff4077a7d209b2034c00309aa03f402a825720ea0732016c00301fa007c073802d00d2097c100834f0e6a232c681800e80d300b400180fd003e01dc007807900d202240ff826d00ba0af2034c04b00d10226016801f00ee003c00188d480f3039c11e82cf067e2a64003806907421c3203bc0e7000603f402a825500b318f472c81ff12ba0bba02ad4b1038203e420b80a30b760e1460d402d800209ec00f827300b6000c0e580fd05b200b43a987510812162c308803b067a482a01dc0e70e6a000443f833f06be003c2b69247226239642fa83fd0b820d6c1ac8403008214dc112821f0dce0912016c00301fa0004a58805b05b200b4051887f01ce0f4439387250b76315401d856d137e370c244845508a2110c82d403ba962000c07e80a307a21c9c2dd8c5508964672016c1a9228e070200fc003296e2cac6ec801f01fa0b74a5d81bd0e760d942368163074e070442f83e7005a4d5402c84d100aa50f41d98077056900b637a8161014a022200fc00301fa007c9aa802d0e760f9c1b29509297606f40e0842708224672016d4bb0352070439d800307ce0d9400f93552a12160400080fd005a17ec36e839f296e0adc1bf843f001e039c1f7846b029e466a016cdd906ca217c0b094b70d9e2cac39d8277015a038429185250ae2326c05a401f8002000ca5d81c1296e2cac15b81a901fa183c3a7801f04ee003c9398265052a00d4a62826e803f00041f3873b00aa49cc0428265006a09bc3278655001e06042e6400380061cec1b2801f296e0b4415b94bb038206a46ec83e702fe00ec36e93550c1e057c01680b103ce3154208838e805b05fc001873b06ca52ec0d481c1296e0adc00f803b0dba4d54307815f05a2376401680190822269c6e1402d800637641f394b705a23154a5d81bd0f02000c1b294bb003e52dc15b803b0dba4d540e0885f04c605fc0d4860f02be46a42a682cd1bb20c2c4e78079076601dc077401f800652dc16882cd056e52ec0de836510be1cec6ec83e702fe1b0413180b7018a05bc23f80e1107e044c18b4003803e000c05b874d005a023c0de83cb07921062016c003016e07c41dc801f07d60fa401680cb2962045c0a880ed217e2082065c02d000602dc0f881370772007c1f48143183d00b600183b9043602dc0f8801f0e9a1d4c1f583e907b2037c0ac814902aa18741be802d09d2038423f8525078e1e9c20f92df06724cf41fc82948007032c06b90df0006183c131800f02fe18fc000804f0352070402888eb0571035e0658003003e0fac1ec817f0002013c131800f05d20edc06b91a90382043206bc52906c2056406b410da9620fa44f083eb02fe1b0413191a901da03e4086841722424ebc10540cb803e000c30783eb07d2098c0bf8001009e04540e08361019607bc10d8c1f06762ce431940cb811a22ca001c17f0002013c13180cb022a07040018479033a092c04993ad0c390456007863f00a204520b2cf152679045617782b905be062c21a85028197007c1ec8263001e05fc31f8001009e0ba41db84090196014403f82ef06620bb415c82df07ea0d048a584df07ee441411a821f0dc20c3a06bc63f0196014403f82ef06620bb415c82df07ea15841a0914b07ee245411a81fd061d01462c5805109be17d49a080ab8c2208ea028d3410579007e375801f056e0b34168805105f60bf408980d7022a02aa0afd27328fa0b0a08ac17f0002013c131800f019607041b0861481af007c15b82cd05a2014417d82fd0226098c0bf8001009e1c841e880d7038102ae055875c82271bac131800f02fe045c00681132af61d72089c113077207cc0de89d30309044e08986fc80a3007c10c8075052e0b34375817f0d82014408a86fd041e03648d44115822a260a028c075016e0b4437583b900a20f3462a833301c200340af8dc2822b0b4416686eb022a0a640dc8165194217143ae815f00190a661e887210eba08ac64d429785a20b3437581c107a20ee44c0836d10421bf41be4219803e0adc0bf8001009e098c00780d703820f44393837281af003c15b80cb8c7e471c26f842c8157098c007817f0c7e249c00f403b84c6003c79e817e803f1bac131800f02fe0a9c1e983cf003e06a40dc81c10e4200ec96f83030f220c1c12680ab0196079c06b875d132e039c937841f071e0e6c0c0924481af183c3a780d7066e03b42ff848081af0a6c14e821880770f3c39083d30372007c15386eb00760a7c1928299054217e414b891f06121be405880cb03ce08643ae403b879e1c9439083d3038206e43758263001e05fc1a385f90692035c3ae89970a96214c073935b00761cfc15740d78352183c06b85490aa24d6c240c0e70076437415c417f82fe009a20cc91f01c21e021bec19d0006092c30e4373a78a105a131cd2b04c60dcc135837d296e4d5415b83130dba1d64013437d84c634ac0008027009e) (ReplayFast.packedGroup 6 0x28e00181250146183c006875d07b2106c07686c50c763dea092c001050903b6076841f03ed03b60018001009e4bac07686df01cd028e000847d234a0a1414a8237007d022633091c7056e52dc08a4059822e08c200ac015024a016400c8001009e0a0c051800f011206040ab40898032000402782810596129401a405980320004027828301ce10ec2b18249049a0164044800e824b0054119822705a6049417382b30ac218448a388a1046e06a410d90df039d049615982130466089c0928129886a2444403893d01cd00567c8800f02be08cc1598227002a04a4aba80e682530594094821282cb03e48988163883e03d40db4015801e057c119801501ce058c109800104f2089c07c82152262107ca294163856604a694782e6802b003c0af82330566089c37787390caa2a9c0e3815509aa00541098435100d0056104800101f21ca41b78015025233540c3415f801e000400c804f0ac60a0c0ab8181074623140ff41578002158c027800f136e0934238824906720e8c0ab92b1057a276411d4157800a276408b4155875a16420a8c22d0456307c0cf92e4816307b441781f3037e06ec0cf80b12416071c1c2802e829f04dc00081590ad2006489f817881f741dc28f80fb0ae904b612683650006000439d94bb296e0f9c02782d11102039c13582692a5e003c3dc8211025a39641bd955b077a092c42b40ed83fe0ef495840af861620a405781c5040e03b42078416828f03e4a1f4143807e0a547a585c2823f5284073411b86e24ac4a598380822f0b0c09f828a82271134007411184be115412b40fd80b6115443f40ef801e0eac233887e81d318f43379131075502064f88247005d010e1b8825f01d2003c12a9133044e00641c3804308f64fac07e8f6c80870dc412f82af0502026c1c3823d059604340888c5f0af6010c07785eb01024fbc86b808f069a0f649f98e0080870ecc02141119d3e03f61d9808e81d303f4074828081fb193c165823d055e097c0e8809b114a03f4154810d15320e842ba8dd7249a11649b0410d823e00d207ec23d04460abc04d81d106e203bc54c83bd108d03be1d085751d9503ae7cf825e81d300642608226817b160405e80f881c70ddc09b89150b7217ac21040e18596085c86b403983960edc01c404581be09bc283800d034621fc0228011033a15a495c800f01c2072c780898f294d03861b187d481bf09bc76d80490b51035e43f826f00b6161406b81370342451c16c40d784de15a42d5405380a6003a065c01104f5031613f93cf04c902d68ed824d2956055c9f040b38512183c0608630815b034c11d840108e60782052c611046d028e21d80888127073c09f82128113193c0e182d704c101de39d8bd90e510116022805a80db01240b24069a27e44e409b81a90be21d040f5406380464b9a02ac2cf0f8e08f2029c33f03022762022c2e110fd010e9f481fe80770aec2128374805b01dc03f402b800209ea00cc00301fa00640e080a3003e00ac1d6802d0126014a016cb2b1b8d00ae0e08479082e1d4c071401f84960e1420b4019800600b41148069001a007c07e802b09aa00ec393872506d61b4c36c848f0dba0adc04883cd0086018c00c8c55110a219c2924043800600b407e802b09aa00ec39286d9056e1b4c052801f00d20db41e6804501221bdc37a800d0e4e123c49d804308ba2dec22480b280871e9c11481d10aea0e8460f81ef008618e431885f11eaa38347b1806d07e616ac14a40458db2024415b86d30dee1b741148339194e224484f852303d6018c09b919d1276107c1d085ad0e1600d201dc00301fa00ac26a802d045201a400f804507a20f643a880e70002482c369800f0c7601e402a808f011239641f6911f0076072a02ac24305964af413d4045805a000c07e804505ba217c7ca802b09aa08a400681a9249e17dc307875d0dea058402a80ad050e148c29280e103ea117492e80b480ab011400180fd005a003416e924f045206a42fb860f0eba1b3436e82b700d2007c0318055014b08f412b8203059d01560d4914700fe000c07e800100ed011601584d5000603f436b8751079d00ae0158003005a08a407e85fb03520f4c1ea872511b100ae00f80691f7e0244001802d045203f42fa860f0bf606a402280550056196c3698019014a031441c40b38a3e02cc2be40c581ce11248ba85750742419482a86831fa10296048893a80331b7400c802b000603f416e8b2b01220adc016822900d2039c000801f001e018c3d0811102c2217c1a692470e6a0fb472c81fe80ab00b400182290bea183c2fd81a9008a2cac04880fd014a1c945bd86d30dea0152052c001005a000c11485f50c1e17ec0d4804500d2039c00f80fd07a20f643a8920b0da6003c31d8079011209b488e827a8113003c073808f1cb202241f6911d0395023e0ff887f0756452a044c1812a6e18b483d4079847a095c95e805a80ef05d416c4071859e41d403f406381ce0004007837f223e08041f681ff20da09b2022c02d001a007c0348fbf000603f416e8b2b012201c4368875d07d60f1c987807900c601dc4c0804480f313b407680ad183e07ba022c063023603640748e0f00ee011443382ab085e03aa03bc147215901a6016800d000603f4abf8aa709aa01a411485f50c1e01dc1cf83c7261d01de001802d00d2)))) (q (q (ReplayFast.packedGroup 6 0xb3c001913f026e005400780290dde560415b907900a500a6073818100c644c407c9456802b000402d8003227e04dc02a833b002a193c0aa802902a202c2014c64f0006000402d913f00aa0b3c19d82ad000a040ca8f80f9115e4a740144055802a000c000805b00aa039c7c8800f030218f40319131083e0b7ca67852a80b30e84003870680ab000c16786ef154e560409382b712f641e4149823a802b000402d8257002a003c12a92bd2296039c029d575047500a603b823a802b1304001c003010600640448015047a095c14482cf0136479415b94b701310056044808300060064065801504be0a041ee82cb05e204340218137022e009a00ac0530106016400080030032032c04480150052009c01680ad00361cec1f3957101ce0604003800f0c9e01cc49d402980b2020c00186c11a9a015200ac08300b2005407395710052009c02ac08500a900a602c8083002a039cab8800300a6006404480cb0002158401680a50052056c83d8380802b02242b08015155e009a00ac0530106000c00c80cb13b2251436e80b5001e193c8ed95ad2416093413884d5070a01746ae833f040e01dc00a40b587de0594062405980b20004001808300a600641d98089005a02640658043015b029401483c102b6232c04b40a582d210c41bd92b1016a0fb204cc08900a600040018083003208f412b83f10132049202cc0010006020c0298019004e01641d98089010a08f412b83f101330b3c08187c6810b02240418019019602142378137022d021600180830032032c0448099039a110410092b1026e021204cc08900a6020c00c80cb013201fc13692b1005304dc01440998106006406580890ac2000ca59816c8113020c00c8003055e2a8c156812d0515017616581e3059e0ac4a55824280b30ecc01380558002000c0418019024a032c02c8055015a09b202ac08300320004065800325620ef40ad83810ac2046c0b6405381120154001809904fe0a2c09780a5004e036c0f1828900ba014a06dcaa70eea0a22052c4df20ea0a2204cc0190105022602a808300320a0202ac089047a022404180db07ce000400182ad059e095c02d834305be026c19f858b05ea0fd463582b7046a0c6412995a1286e01540d4821d0131022600181d101ca032c0a180ed014a0cfc158807f011222848a3800f03a64d6206dc00303a2036c06580e5028603b40a380a584862a8c05281cc828f0cfc158807f04da4934044858b1142451c9a0800f03a6095433184b681db03b41c1414380060abc0218475081903b62b0833f0561039600181d107ba03942b0812d070503960e8800307ba03b407288a103aa451a076c1d10006032c38586dd01da2a8c096d4b3056103b600081d10a26135426f8027005a482c450800f07861102065c0010195036e00080db04f600040e8801081b708ec0008003047a0ab4167825706860b7c1f88f01067e452c1f1858b027a04e41f083fd049e074c04cc2211de217ea044c0b508ea52aa041c233000608bc0008279044e0acc2b08083087208541ba824d0722232c01383130dbe42d4175870a8107089c1598561040a0e2c1698f01294e41ec3e3832103f60f9411287db0fba201406785370a621b941738179100e02f422981630695011e11181ce8053040c0424015a2960802001c015000608cc01382b3044e158401480e7216a1b7c55782b70e16060419c800f04d63e3c48783048053009c15982270ac2082439c9543001e00a40238088805318fc28b866f012a0934185876d0672005c014828d01061c2a044c41f086a06dc11f8212808f137c83a82e68007000c000804f004e02240238099297652dc0d482b70fe2220407386df05020e1c0ed40998002013c23780ed0002013c001816901b64ac415e812d09be41d404c412d80020fc47a582370352183c06a40db8002013c040d2b104d9011e0448027008e04dc0018081022e036c16f812f00fe158403581dd0fc2517a08bc281047a0b2c03581dd09be103206dc0030102036c08184df0b1641d484681d30511040e09b80f903ba16f42e985eb083e0e8428b851103b2135414480f782d604d206dc0030002013c0408137010a0d0c16782890476452c1fb83fd027a568412683e107c60ce41a080db01f207742de85eb083e0e849e1851681b701448b286490c96186c12240858ac2477445081468103000402782bd00060ac48a5824d05720a2c15182af055a0ffc06d800f020a0e842278638808f04dc01394b7056e011c0d882ae808f000c01394b7056e52ec0d4812d06ca1cec044810328fa02140e285bd0822020422f8881008d02260018001004e0224a5b82b701ee06c41de40f7a96e0adca5d81a907ce000c000804f001a03dc1bb81430fe21c5c76f86dd0d961434284875d23c602ca044c0030002013c013808900b204940ab84d502be045a0b4d2b101a5057e0018001009e0ef40f283c1100e4b8401f914b083e10d4073824d2942003a0abc003024a00040278157077a07941e085610166452c1268135009e0d3c001803f0b024b1c09780c101ce4a3c860817d083e52820abc001009e045e051924901db4ac417640a3a562099a044c001009e000c013808909be045c07b80588113000c000804f0112003c0ab805901da028a0abd4d9297503b636e87510d8a1b2438a82b729bd) (q (ReplayFast.packedGroup 6 0x6bc83a84db09ae27141ab83952266019c01e82510489014e02880150046010c2b0803b000209ec16c86110c6a088c0c781591229014600a80430076008c00183b701f2014426a8135082e183c1b4880c80a300ec02280150086008c07c8807083e03d2022c0150046010c01d8001008a09ec16c844f00a203e402984d523ba088c0c78dc3083e201a029c03b002a00040118043008a0b6402880f9089e03da028c44f077d011600a80230086000c02289d9000e11340738e11001d01160018351002a010c01d802306ee04dc022906f00fe4b041df860f01f2063421e8134808b0054001804306a20ddc09b80230ac200ec022818d00a2174c8ee92c1293a0efc10d83f300d204ba028c03b00060d444958376808b0054001804306a20ddc09b80230ac200ec20f880709aa01140ee945f004e13040079131154e039a022c41f100e13542e985b123ba4b041f9860f227217c409a4043802a000400182bb05620ae402183a1089e4d841458049008a0af4158952b0005011601d801500860e8415880010576000c15c844f26c20a2c2f980f91b860114024c63904360fcc1d84045808a00ec15c8043074215d4011804901ce2b5422883b3203d0126126870d068a044a021c00300020aec01d80150092010c20f805106a20ae41458377026e27140c64051809200ec4b28042809300ec022824d02090116001800122660aea021c00f00060054011803b00020aec1588043057a0d441ba9131049a0142021c2b90ade1cdc14593e9137e2a8c2c08191036a009a01dc04300760b0c06390c1057100ee20f803b004e000c0228043004601240078f8f00b1012602182c3008a000c1a883770b4a00ec0139133049a04ec0a082b105460124330866704a210a438d81a70f52014c15e86e9253a0454195405386ba039c39982b880a30d74073403b8086011400a800306a200041bb9133049a0b0c09d814100460ac403382a3009200348ed8051001e10a40bd803b0cd2094411c881710aa0f641ef89210ab607a2028c2b123b6003c01d913101ce55f41ae82bc8087010c00a80230ac2000c022835106ee04dc028818b228e0efc4e288a1035252f40604051800600540229133049a010c011856100a601440134053a8be137c20f843525c2047c0074051898204a400740438006011400a8051052a44cc126807f251e1754021405180060114024801500a2014c01f9133282615bc126833919ce099a029c051000601141a88015004601540299187056e01741118225043e0d5c1bb913300ce0fd4780814102760cac126823506720ea43d487ad222a0c140d387cf019e025416484e1239901761fb805380a200540118561008a000c02991dd268e030202ac003008a005402880230ac244e402991dd19f20302029c3d9002a0034011822307e602cc20940518046000c00a80510c1e174410d92c10ac201140a781ed03520b8c89c91d707e60adc3a781f30e161b5c04a80270d864732028c01500461584001804506a201441bb813700a606a420e84d5298e4732029c003008a44cc126800d004644e48eb83d9056e1d7436e94a70e164f641324051802a008c2b08003008a0d440068377226604dc1268051035244e48eb83d9056e1d7436e94a70e160ce41f9830302a64772028c41d09aa4734403809502f61fcc0f5404580020aec13d826f00a201142c182d880a30144000831b0029014600080cb0576135406b800104f60aec0d180450b0204d2024c001002a008c02882bb04de037c03680490b02068c0a5880680a3008c028802700a6003c05d844d25f9014e001801500460e84028802700a601543d3835106ee04dc14a91dd293a086c01f80bf04ca07b40f98855035202541f991d70eb6473202ac06d1e2a01248ee92c10b5e3c4c4038517218216a40fe80f30c1e050426a84d90c42160440084150ef606a4a79809c80a70ac41618f1500a6015400380e72a86016605f8aa280ab41ec55784071545014e00780bb089a2962028c00309820e842ba8023001e118405d844d209d008e0008003055e21fc1a88375049a008c01a82ef03f24ecc021d0c1001e107c43594a1004e01bc073402380460054000887f00060d441bb813703ba174c021860f0bd60e8431840438086008c000887f00060d441bb8137031a03e41db80d5026a06a4a7c91390a960f649a582168087005415782cb000221fc001835106ee008c09b81dd00a60dd4126832d008655f442a81ff07b21cec028405380d60a02028c0f901c6075c30780d50eba06ec0b04023802a000443f800306a20ddc09b82af05de10344e284df0502009c02189370ba607e40c885b8802b08f4000800300a60ba400a802700b60ab41a1833b227e44cc01e824d00460144007901d01ce42d4003805525c10146011800100b6000c899824d227e0b3c1568015004e18fc1cb81810cd2014402c8005051e0d741ed823a80b304dc2f581dc80a3137c3a4945e8047000402d80032266093489f803d026e0cec1568053002a009c02c863f25fa01f420f80231f7a06dc36e80e705be1ce40c6840b00a2183c14989410eba248c0b34059849a0cec1a182ad05d2003c80e80e70dbe42d4970805900ab0b1426e87d504b204640d94053802a009c001800100b6095c01480bf001d00a602d8f9f04ad005602a800100b6) (ReplayFast.packedGroup 6 0xc540c1401389ee44cc1c4401182221c1a006c25b0009001e1d780068017073495e82ee800f03e409a4005800a24b4005800505020b2c1d2913f044e08f47a581a9297611ba002c005000e090c008800b03c60a5400e93cd27fe3eac20f8699001d001e0088371001600141c0801d227e0b4c2b18080800b002c0028011003a000c2838013000e09fc19f8f010f8e0034126802a801b44cc8a58034800f000c00e800709560a0c0cb801e800f001400580030512004400e800d00260dc40e7839500460d4442a83d907b60f0400a8f1508aa18c4490860f000e0e7c0734015849a202c007835d007604ba002c01d0006141c008801300160dc409f93cd227e107c1bd8fc91e160934020835506a60054435800f10c210a40a984a5040a069c3be80a103c20012009c011003a004c012824d000612ac132802b84aa476c0074025804a004c008800b007e00748a582670ac6505413240258026007419c833f04ca11c414187ff003f09340738e59001d004e0088371001600fc109913f002610041ed810e8027002c008803f0426007c19f8265003a0d9c1c58003001a44fc09e813922660d4419780312aea062c0738733004a08a42c680130b86003c47e841b07b20fcc02f89c10d19009638d92470049007ea0985c2802300ac000800b0021007600f800b00020044013801d0c7e003c32180e70e2e1fb200ec00b004e007c006801d007e00e42e1841b044652cc1ec83fd04ca0ce44e081e50d8e084c01182b707760b1a01cc0a3227e010c109401d803a1c642c18377001604fc097401d801600e409f812f26820f040218023039e093416d80e706ba0b9400e800f009a16a2021c3e706ca009c440889701cd00e600585ab0182000400f92b100720ed417681df05bd00e6000800b0b5a4924002800b004e007c0009249050a0d0c1b283e71f565684581801500824c641e781a9056e33e436386cb043a1b8437180c2803f00040058381052a01fc92482ce802b0d0411083fc8017000c00c800b002a0e2c0e88001001a007c13c82d30072041c1ec804327e61c9c1a683752aea093419140438622003c07381811cb2093406440398002084c117833f040a09e42838f010f8e07ec01a824d072240743f480e7000e381c83d810108aa1194043403583f60dec17982f902820c64079809f07ca1f643bc401f800200340058015003e09ec010805b04de00d41268831026e492416c40358622003c1b18e5901ce00d41d983d6806b09bc76d808a8043000401c401fa266002c00a824d003e097413282550766003c29a87e901ce123413a80072045007e00a80dd049a0d440058021003e00d43f4800f06ba073401dc94d01cd00d612b800d022203c431880490e16183c4c783f4803f44fc09b824d04aa1f1c007821b03da07cc0d491d729e60adc013801f2325008606e824d001a002c12182cf04aa003c3f4901d18ba11540738639000e086c0bb892080170004001887f0032089c06e800110fe44cc0008035000609341d5800f0fd2002c33e841f21820bba00ac019008600ec0018015059607fc010800f03560dc4047402183fe0b2c00183110042097a00ac003008600ec00a829504ce06ac132907927d20e64465800e802b00ec0018043002a011406e8242808b00ec00a826d012e0054021803b008a009c00189bd008e0934435841f18ba430403f4047807644cc0214045861a000c029824329e60afc16081a901ce0114007901d0a8a09340a494c705ed011612a80a70719005601d8043008a011c00a813304020b04836824d05d20afc18983ec808f161401d8003004e00f402382b723ae06a40288053040212541f6405381ba000a028c37920da04dc7108200808f000c899824d123e476c1f6403d804e0f6c8a590792562019c780803d056e1edcabf842a808b00ec0218003008a042c1ed9181229641e495883f507ee0cac3d59254808b010c01d8003008a039c023800f06221934a0882010582080a023c03b008618fc00a858904024cbc0e640158076000c0e881ab047600540688583249216a409b862a808b000c15f864305b60734188873f001d010e01d82d3044e0854021800306e20744022822f008e009c8a5824d07221fa480e80e7000e2472023c69d000608bc10a820501ce4af400789bd000e0fd42e0870d07c20f8c372845508c6021c1fe40459226000a021c00306720cfc11793db00e900ee01d8019000209e201dc00104f609cc1ed9181035241e415b803b00060ee496f821b279500ee13d827310fe0f6c78081ca805f011c159401580fe0bb40d5812e8027193c7f883af002a1b64009802f040e04c40068728804744cc049837a803f146c435401388920bfc0094015803e105c103802e801708f478a8034800b001446b4003802a010c001802300a60144022803b0b420154198807f00ce016418091dd25825274112821f0c2604bc00581e880b3019c19887fb0ffa002c097941321ae08dc9a4834107be184c3c3400ba21244b489f9133007a17ac1a885a103a2479c67281450b02003c00581af211a4fbc16491d680ab0054021802300a201142b0803b1142451c10d81a900aa056402c4055802a010c00180510c22459401389c50982003c02a81e280b353a448781ea80ab005401180430ac2000400183b700a222841129147035a))) (q (ReplayFast.packedGroup 5 0x4400280030096003c2278015089a1154a1184410c7100560078001000a000c025846900f6115c1e24013801e000c17480050096004c19482cb20de0b3c22684550c621c3438386390c32185c07f80148027000c0008037000e001402580130d822a9c37784d5075e3e342c580190bea11dc01e80aa8027000c002804b164a003c0008037000e009c009863f049a006489f8017026e1134335841f00ae16f407d8703134e1c8c36e81708033089c159802f0255005e0028037227e04dc3ce804b164a08f414089c501c2435c02b81dd07660f640c44011800600040108278800f00040018019000a012c0078007009e2c9400880270c7e005c39c801d0036107c22d84470cde4bf45bd824d089a0e5c13e82cb05020e8c066844f165e4f441ce939702e60b34057401d80060014025807f05be0bbc0978061089a245c52690d68037000c003800500960064000804f0022009c00b800f0c7e006c9a0801d089e22040028003009607fc069803304d9007611e80430475006e0028001299e013a00bc00f0c7e000c002804b01ce0c74973873f1d36107c2118433059608f41778281299e435c22893410e66568402f868e8023000c003800500962c9400c8283033612ac16a81a5080a007c1ce84ed0b7a1e0428d81730bf20c1a003c00100060014025800f00221cac39c80e7002e006c2e98007005a01e42288578800f1c741d78851000d006e002873901ce1c7c00085b7083e03a200bc00f00220014001804b0e3e0004013801d004a16da008c019001e001400d80110b62008c013801709aa00ac8e34017801e008c0028003003200c400b888e80631c9c67a881328c900ae15b801e8047001439180030032012c000802d004600ac26a85250da6147c05486f50af900ae00280f9000202f4038840d00b6095c4308288804700040018019000a00b42cc872300ca223c37784d501ce02f403c4011800a006c07c85990e46000c02580230f7628bc00b82dd00ca55fc36c86dd063a1354038840d0b820042011c0050002000c025800f004e008c2df8025883e11a2011c0050036165c07c80030032012c0ae811d0046036405c888f2736149a011c0030a0a223a00fc7270a42204c1ea401b8002000c002804b001e007c2dc81230b6e0c9c0a6841f003611a4013401b800a04240118091011a006c0ca88870481008e5bd887a803f00040018019000a012c007801d164a007c3ce85bd12522dec20f87290caa03a4073401f8b6a05340ae887b111e0dac152401d800a174c00080030032012c007802708d2107c2de8137032635341f880ef08aa18e4226844120f63a6c12a827a802b) (q (ReplayFast.packedGroup 4 0xbbc00a866b0d0e00243834007800e004c002800300960c74005848d2046005c05b819902b20e4a00bc00f00260014001804b063a002c008848d2046039c0008037002e0bbc00a83b30241005e008800f0002000c0058037000e004c002804b063a123481180e70e660054140823d0766038200ac3511a05004600280030096004c18e800b091a039c00382e708a21ccc007863d20461a2c11380030dba1b7c01381c7000a0b9c10482d3009600640cc85868017003c00980050006012c18e80070022002c2e6822e8017003c00080070026039c008800b0e660d4431e800501d2336438d4013800e0004007801300fe0b6417382ef002a1a740e68589004d005600282ef0006012c22682e7066a000416c807f002a04bc4db913f049a04dc3ce805705be10dc5ec8444802b000c00080dd05b1004e39c80050006012c0098015002e1e7c01340178006000400380050096003c360863f0036005c2278611126e08343188137071244fc07e4017800a012c1cb80168037000c002804b164a02dc00380f91b86278c191844721561e0460a81bf1f59005e31f820c802b004c00380050006012c007869d0022009c00a942304ae044422785f3000a03e4a2a8dc2802b0e2422680ea8027001c009869d004e001c000800f002a00a41594015800e) (ReplayFast.packedGroup 0 0x1800d001e001400080030096004c073831d0c7a0044003845105b2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38759 : (runProg 6 (evenMask 217) (s38759,get4 s38759 0) p38759).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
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
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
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
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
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
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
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
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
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
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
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
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h58 h61 h64 h76 h84 h107 h116 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u94 := (R u128 (R u126 Z3203 126) 128)
  have u63 := (R u127 Z3211 127)
  have u124 := (R u128 (R u127 (R u126 Z3291 126) 127) 128)
  have u120 := (R u128 (R u127 (R u126 Z3292 126) 127) 128)
  have u112 := (R u128 (R u127 (R u126 Z3293 126) 127) 128)
  have u96 := (R u128 (R u127 (R u126 Z3294 126) 127) 128)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u164 := (R Z3653 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s38759 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3752,Z7699,(R u1 Z5 1)⟩,⟨(R u7 Z719 7),(R Z4943 u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1663 1),(R Z5504 u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2336,Z6766,Z2336,Z2336⟩⟩,⟨⟨(R u84 (R u76 Z187 76) 84),Z4274,(R u84 (R u76 Z187 76) 84),(R u84 (R u76 Z187 76) 84)⟩,⟨Z932,Z5218,Z932,Z932⟩,⟨Z1791,(R (R Z5629 u96 96) u120 120),Z1791,Z1791⟩,⟨Z2619,Z6890,Z2619,Z2619⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4460 u96 96) u120 120),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1114,(R Z5333 u112 112),Z1114,Z1114⟩,⟨Z1921,(R Z5720 u107 107),Z1921,Z1921⟩,⟨Z2885,Z7122,Z2885,Z2885⟩⟩,⟨⟨(R u76 Z578 76),(R (R Z4596 u107 107) u112 112),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R (R Z1336 u94 94) u122 122),Z5421,(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨Z2083,(R (R Z5812 u107 107) u124 124),Z2083,Z2083⟩,⟨Z3378,(R Z7448 u28 28),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z3967 u124 124),(R Z7750 u28 28),(R u65 Z27 65)⟩,⟨Z772,(R Z4976 u120 120),Z772,Z772⟩,⟨Z1713,(R Z5540 u124 124),Z1713,Z1713⟩,⟨(R Z2427 u63 63),Z6803,(R Z2427 u63 63),(R Z2427 u63 63)⟩⟩,⟨⟨Z270,(R Z4320 u96 96),Z270,Z270⟩,⟨(R u84 Z1002 84),(R Z5256 u124 124),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1826,(R Z5656 u112 112),Z1826,Z1826⟩,⟨(R Z2662 u116 116),Z6937,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4487 u112 112),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1149 7),(R Z5356 u112 112),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z1973 u118 118),Z5743,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u121 Z2957 121),(R Z7217 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u76 Z595 76),Z4628,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1384,Z5444,Z1384,Z1384⟩,⟨Z2136,(R Z5839 u112 112),Z2136,Z2136⟩,⟨Z3428,Z7516,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4113 u124 124),Z7778,(R u1 Z45 1)⟩,⟨(R u65 Z849 65),(R Z5024 u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1739,(R Z5567 u112 112),Z1739,Z1739⟩,⟨(R u57 Z2515 57),Z6836,(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨Z298,(R Z4362 u124 124),Z298,Z298⟩,⟨Z1032,(R Z5281 u107 107),Z1032,Z1032⟩,⟨Z1846,(R Z5675 u107 107),Z1846,Z1846⟩,⟨Z2719,Z6986,Z2719,Z2719⟩⟩,⟨⟨Z460,Z4524,Z460,Z460⟩,⟨Z1202,(R Z5375 u112 112),Z1202,Z1202⟩,⟨(R u71 Z2010 71),(R Z5768 u112 112),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R (R Z3092 u58 58) u64 64) u188 188),(R Z7285 u116 116),(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R (R Z3092 u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z635,(R (R Z4664 u112 112) u120 120),Z635,Z635⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R Z5464 u107 107),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨Z2195,(R (R Z5869 u120 120) u124 124),Z2195,Z2195⟩,⟨Z3503,(R Z7592 u28 28),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4227 u112 112),(R Z7830 u116 116),(R u7 (R u1 Z101 1) 7)⟩,⟨Z895,Z5193,Z895,Z895⟩,⟨Z1759,(R Z5593 u96 96),Z1759,Z1759⟩,⟨Z2560,Z6859,Z2560,Z2560⟩⟩,⟨⟨(R u71 Z327 71),(R Z4414 u124 124),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1072,(R Z5308 u124 124),Z1072,Z1072⟩,⟨Z1883,Z5694,Z1883,Z1883⟩,⟨Z2828,(R Z7032 u116 116),Z2828,Z2828⟩⟩,⟨⟨Z483,Z4565,Z483,Z483⟩,⟨(R u121 Z1270 121),(R Z5394 u120 120),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2044,(R Z5791 u107 107),Z2044,Z2044⟩,⟨Z3318,Z7364,Z3318,Z3318⟩⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R Z4702 u124 124),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨Z1558,Z5482,Z1558,Z1558⟩,⟨Z2253,Z6732,Z2253,Z2253⟩,⟨Z3632,Z7639,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3800,Z7723,(R u1 Z14 1)⟩,⟨(R u71 Z733 71),(R Z4950 u124 124),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u1 Z1678 1),(R (R Z5519 u96 96) u124 124),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R (R Z2345 u110 110) u125 125),Z6770,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4290,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z942 u20 20),(R Z5228 u112 112),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1814,(R (R (R Z5635 u96 96) u112 112) u120 120),Z1814,Z1814⟩,⟨Z2632,Z6895,Z2632,Z2632⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4464 u96 96) u124 124),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5342 u96 96),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z1925,(R Z5725 u112 112),Z1925,Z1925⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R Z7135 u28 28) u116 116),(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u76 Z582 76),(R Z4603 u107 107),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R (R Z1340 u94 94) u122 122),(R Z5429 u124 124),(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,⟨(R u57 Z2093 57),(R Z5819 u112 112),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3386,(R Z7466 u116 116),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4074,(R (R Z7757 u28 28) u116 116),(R u65 Z31 65)⟩,⟨(R Z780 u12 12),Z4994,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1720,Z5546,Z1720,Z1720⟩,⟨Z2459,Z6815,Z2459,Z2459⟩⟩,⟨⟨Z286,Z4325,Z286,Z286⟩,⟨(R u84 Z1010 84),Z5263,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1830,(R Z5661 u124 124),Z1830,Z1830⟩,⟨Z2667,Z6953,Z2667,Z2667⟩⟩,⟨⟨(R u65 Z421 65),Z4500,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1165 71),(R Z5361 u124 124),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1977,(R (R Z5750 u120 120) u124 124),Z1977,Z1977⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7227,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z599,(R Z4641 u124 124),Z599,Z599⟩,⟨Z1391,Z5448,Z1391,Z1391⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R Z5845 u112 112) u124 124),(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨Z3445,(R Z7527 u28 28),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4192,(R Z7801 u116 116),(R u65 Z65 65)⟩,⟨(R u65 Z856 65),(R Z5034 u124 124),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1744,(R Z5574 u120 120),Z1744,Z1744⟩,⟨(R u57 Z2524 57),(R Z6842 u28 28),(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨(R u7 Z306 7),Z4376,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1046,Z5286,Z1046,Z1046⟩,⟨Z1859,(R Z5680 u112 112),Z1859,Z1859⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),(R Z6994 u28 28),(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u76 Z467 76),(R Z4544 u120 120),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u84 Z1220 84),(R Z5379 u120 120),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u71 Z2018 71),(R (R Z5772 u112 112) u124 124),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u128 (R u127 Z3242 127) 128),Z7298,(R u128 (R u127 Z3242 127) 128),(R u128 (R u127 Z3242 127) 128)⟩⟩,⟨⟨Z647,(R (R Z4668 u112 112) u124 124),Z647,Z647⟩,⟨Z1485,Z5468,Z1485,Z1485⟩,⟨Z2209,Z6718,Z2209,Z2209⟩,⟨Z3519,Z7607,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4243 u120 120),Z7845,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z902 84),Z5200,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1763,(R (R Z5606 u96 96) u124 124),Z1763,Z1763⟩,⟨Z2576,Z6865,Z2576,Z2576⟩⟩,⟨⟨(R u71 Z331 71),(R Z4428 u96 96),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1076,Z5315,Z1076,Z1076⟩,⟨Z1898,(R Z5699 u120 120),Z1898,Z1898⟩,⟨Z2848,Z7059,Z2848,Z2848⟩⟩,⟨⟨Z491,Z4570,Z491,Z491⟩,⟨(R u121 Z1277 121),(R Z5399 u112 112),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2048,(R (R Z5797 u107 107) u112 112),Z2048,Z2048⟩,⟨Z3325,(R Z7381 u116 116),Z3325,Z3325⟩⟩,⟨⟨Z689,(R Z4713 u124 124),Z689,Z689⟩,⟨(R u127 Z1594 127),(R Z5488 u112 112),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R Z2266 u12 12),Z6742,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3644,(R Z7647 u28 28),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3854,(R Z7735 u28 28),(R u65 Z19 65)⟩,⟨(R u71 Z742 71),(R Z4957 u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1695 65),Z5524,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2402,Z6781,Z2402,Z2402⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4302 u120 120),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z950 84),(R (R Z5245 u96 96) u124 124),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1818,(R (R Z5641 u96 96) u124 124),Z1818,Z1818⟩,⟨Z2652,(R Z6922 u28 28),Z2652,Z2652⟩⟩,⟨⟨(R u71 Z367 71),Z4474,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u7 Z1135 7),(R Z5346 u96 96),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),(R Z5732 u112 112),(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨(R u57 Z2940 57),Z7154,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u76 Z587 76),(R (R Z4611 u107 107) u120 120),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R (R Z1363 u28 28) u155 155),(R (R Z5434 u96 96) u107 107),(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨(R u57 Z2100 57),Z5824,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3413,(R Z7481 u116 116),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4086 u107 107),(R Z7762 u28 28),(R u1 Z36 1)⟩,⟨Z811,(R Z5000 u124 124),Z811,Z811⟩,⟨Z1726,(R Z5553 u107 107),Z1726,Z1726⟩,⟨(R (R (R Z2475 u46 46) u64 64) u176 176),Z6820,(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R (R Z2475 u46 46) u64 64) u176 176)⟩⟩,⟨⟨Z290,(R Z4336 u107 107),Z290,Z290⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z5270 u112 112),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1834,Z5666,Z1834,Z1834⟩,⟨Z2672,Z6966,Z2672,Z2672⟩⟩,⟨⟨(R u65 Z430 65),(R Z4504 u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1172 71),(R Z5366 u112 112),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1987 7),(R Z5756 u107 107),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3022 57),(R Z7248 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z620,(R Z4649 u112 112),Z620,Z620⟩,⟨(R u76 Z1423 76),(R Z5452 u124 124),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2164,Z5853,Z2164,Z2164⟩,⟨Z3470,(R Z7562 u116 116),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4207,(R Z7813 u116 116),(R u65 Z69 65)⟩,⟨Z873,(R (R Z5040 u112 112) u124 124),Z873,Z873⟩,⟨Z1751,(R Z5582 u124 124),Z1751,Z1751⟩,⟨(R u121 Z2541 121),(R (R Z6846 u28 28) u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4396 u112 112),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1054,(R Z5293 u112 112),Z1054,Z1054⟩,⟨(R Z1869 u116 116),(R Z5684 u120 120),(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨Z2764,Z7004,Z2764,Z2764⟩⟩,⟨⟨Z473,(R Z4548 u124 124),Z473,Z473⟩,⟨(R u57 Z1242 57),(R Z5384 u107 107),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u71 Z2023 71),(R Z5777 u124 124),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u128 (R u127 Z3246 127) 128),Z7332,(R u128 (R u127 Z3246 127) 128),(R u128 (R u127 Z3246 127) 128)⟩⟩,⟨⟨Z652,(R Z4685 u124 124),Z652,Z652⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5473 u107 107),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R Z2213 u171 171),Z6722,(R Z2213 u171 171),(R Z2213 u171 171)⟩,⟨Z3545,Z7618,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4248 u124 124),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z906 84),Z5210,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1768,(R (R Z5614 u96 96) u120 120),Z1768,Z1768⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),Z6869,(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4436 u96 96) u107 107),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1088,Z5319,Z1088,Z1088⟩,⟨Z1903,(R (R Z5705 u120 120) u124 124),Z1903,Z1903⟩,⟨Z2863,Z7070,Z2863,Z2863⟩⟩,⟨⟨(R Z515 u12 12),(R Z4580 u120 120),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1288,(R Z5405 u120 120),Z1288,Z1288⟩,⟨Z2057,(R Z5802 u107 107),Z2057,Z2057⟩,⟨Z3352,Z7416,Z3352,Z3352⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R Z4722 u120 120) u124 124),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R Z1600 u96 96),(R (R Z5492 u112 112) u124 124),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨Z2310,(R Z6754 u28 28),Z2310,Z2310⟩,⟨Z3661,Z7668,Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3939 u107 107),(R Z7744 u28 28),(R u65 Z23 65)⟩,⟨(R u71 Z749 71),Z4961,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1703 65),Z5528,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2408,Z6794,Z2408,Z2408⟩⟩,⟨⟨Z265,(R Z4307 u124 124),Z265,Z265⟩,⟨(R u84 Z997 84),(R Z5251 u112 112),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1822,(R (R (R Z5650 u96 96) u120 120) u124 124),Z1822,Z1822⟩,⟨Z2658,(R Z6930 u116 116),Z2658,Z2658⟩⟩,⟨⟨Z387,Z4482,Z387,Z387⟩,⟨(R u7 Z1143 7),Z5352,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1951,(R (R Z5736 u112 112) u124 124),Z1951,Z1951⟩,⟨(R u57 Z2947 57),Z7195,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u76 Z591 76),(R (R Z4615 u107 107) u124 124),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1372,(R Z5439 u96 96),Z1372,Z1372⟩,⟨(R u121 Z2119 121),(R Z5830 u124 124),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3422,Z7506,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4100,(R (R Z7766 u28 28) u116 116),(R u1 Z41 1)⟩,⟨(R u65 Z840 65),(R Z5018 u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1731,Z5560,Z1731,Z1731⟩,⟨(R (R (R Z2480 u46 46) u64 64) u176 176),Z6826,(R (R (R Z2480 u46 46) u64 64) u176 176),(R (R (R Z2480 u46 46) u64 64) u176 176)⟩⟩,⟨⟨Z294,Z4348,Z294,Z294⟩,⟨Z1025,(R Z5275 u124 124),Z1025,Z1025⟩,⟨Z1838,(R Z5670 u124 124),Z1838,Z1838⟩,⟨Z2680,Z6976,Z2680,Z2680⟩⟩,⟨⟨Z446,(R Z4508 u124 124),Z446,Z446⟩,⟨Z1182,(R Z5370 u120 120),Z1182,Z1182⟩,⟨(R u7 Z1995 7),(R Z5761 u112 112),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u127 (R u121 Z3055 121) 127),(R Z7253 u28 28),(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨Z628,(R Z4654 u112 112),Z628,Z628⟩,⟨Z1458,Z5458,Z1458,Z1458⟩,⟨(R (R Z2185 u110 110) u122 122),(R Z5858 u124 124),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z3495,Z7587,Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z88,Z4216,Z7823,Z88⟩,⟨(R Z887 u20 20),(R Z5048 u120 120),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1755,(R (R Z5589 u96 96) u107 107),Z1755,Z1755⟩,⟨(R u121 Z2548 121),Z6851,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 Z322 71),Z4408,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1062,Z5298,Z1062,Z1062⟩,⟨Z1874,(R Z5689 u112 112),Z1874,Z1874⟩,⟨(R (R Z2770 u118 118) u125 125),Z7022,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u76 Z479 76),(R Z4561 u112 112),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u57 Z1250 57),(R (R Z5388 u107 107) u124 124),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2036,(R Z5784 u124 124),Z2036,Z2036⟩,⟨(R u127 Z3256 127),(R Z7355 u28 28),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z663,Z4696,Z663,Z663⟩,⟨Z1553,(R Z5477 u107 107),Z1553,Z1553⟩,⟨Z2245,Z6728,Z2245,Z2245⟩,⟨Z3606,(R Z7633 u28 28),Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4264 u96 96),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z910,Z5214,Z910,Z910⟩,⟨Z1782,(R (R (R Z5622 u96 96) u107 107) u120 120),Z1782,Z1782⟩,⟨(R (R Z2610 u116 116) u122 122),(R Z6879 u116 116),(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4448 u96 96),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5323,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨Z1911,(R Z5714 u120 120),Z1911,Z1911⟩,⟨(R u127 Z2868 127),Z7076,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R Z545 u107 107),(R Z4584 u124 124),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z5410 u124 124),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R Z2079 u120 120),(R Z5807 u107 107),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3372,Z7427,Z3372,Z3372⟩⟩,⟨⟨(R u7 Z710 7),Z4931,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),Z5499,(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),Z6759,(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,⟨Z3691,(R Z7691 u28 28),Z3691,Z3691⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3753,Z7713,(R u1 Z6 1)⟩,⟨(R u7 Z720 7),Z4944,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1666 1),(R (R Z5506 u120 120) u124 124),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2339,Z6767,Z2339,Z2339⟩⟩,⟨⟨Z194,(R Z4278 u107 107),Z194,Z194⟩,⟨Z935,(R Z5219 u120 120),Z935,Z935⟩,⟨Z1794,(R (R Z5630 u96 96) u124 124),Z1794,Z1794⟩,⟨Z2623,(R Z6891 u28 28),Z2623,Z2623⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4461 u96 96) u124 124),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1124 u94 94) u118 118),Z5335,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨Z1922,(R Z5721 u107 107),Z1922,Z1922⟩,⟨Z2888,Z7127,Z2888,Z2888⟩⟩,⟨⟨(R u76 Z579 76),(R Z4598 u107 107),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R (R Z1337 u94 94) u122 122),(R Z5424 u112 112),(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨(R u57 Z2086 57),(R (R (R Z5814 u107 107) u120 120) u124 124),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3382,(R Z7449 u28 28),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4056,(R (R Z7752 u28 28) u116 116),(R u65 Z28 65)⟩,⟨Z774,(R Z4977 u124 124),Z774,Z774⟩,⟨Z1715,(R Z5542 u107 107),Z1715,Z1715⟩,⟨(R u127 Z2441 127),Z6805,(R u127 Z2441 127),(R u127 Z2441 127)⟩⟩,⟨⟨Z271,Z4321,Z271,Z271⟩,⟨(R u84 Z1004 84),(R Z5259 u107 107),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1827,Z5657,Z1827,Z1827⟩,⟨(R Z2663 u116 116),Z6939,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u1 Z402 1),Z4492,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u71 Z1158 71),Z5358,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z5744 u120 120),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R u121 Z2961 121),Z7218,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u76 Z596 76),Z4632,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1388,(R Z5445 u107 107),Z1388,Z1388⟩,⟨Z2138,(R (R Z5840 u112 112) u120 120),Z2138,Z2138⟩,⟨Z3430,Z7518,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4114 u124 124),Z7798,(R u65 Z62 65)⟩,⟨(R u65 Z851 65),(R (R Z5027 u107 107) u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1740,(R (R Z5569 u112 112) u120 120),Z1740,Z1740⟩,⟨(R u57 Z2518 57),Z6838,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4363 u124 124),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1038,(R (R Z5282 u107 107) u120 120),Z1038,Z1038⟩,⟨Z1848,(R Z5676 u107 107),Z1848,Z1848⟩,⟨Z2735,Z6988,Z2735,Z2735⟩⟩,⟨⟨(R Z461 u12 12),(R Z4526 u112 112),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R Z1203 u20 20),Z5376,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u71 Z2012 71),(R Z5769 u112 112),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R Z7288 u116 116),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z637,(R (R Z4665 u112 112) u124 124),Z637,Z637⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),Z5465,(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨Z2198,Z6714,Z2198,Z2198⟩,⟨Z3505,(R Z7593 u28 28),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4231,Z7834,(R u71 (R u65 Z115 65) 71)⟩,⟨Z897,Z5196,Z897,Z897⟩,⟨Z1760,(R (R Z5595 u96 96) u120 120),Z1760,Z1760⟩,⟨Z2563,(R Z6861 u116 116),Z2563,Z2563⟩⟩,⟨⟨(R u71 Z328 71),(R Z4415 u124 124),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1073,(R (R Z5310 u120 120) u124 124),Z1073,Z1073⟩,⟨Z1885,(R Z5695 u120 120),Z1885,Z1885⟩,⟨Z2829,Z7038,Z2829,Z2829⟩⟩,⟨⟨Z484,Z4566,Z484,Z484⟩,⟨(R u121 Z1271 121),(R Z5395 u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2045,(R (R Z5793 u107 107) u120 120),Z2045,Z2045⟩,⟨Z3319,Z7365,Z3319,Z3319⟩⟩,⟨⟨Z679,(R Z4703 u124 124),Z679,Z679⟩,⟨Z1559,Z5483,Z1559,Z1559⟩,⟨Z2254,Z6735,Z2254,Z2254⟩,⟨Z3635,(R Z7641 u116 116),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3821,(R Z7725 u116 116),(R u1 Z15 1)⟩,⟨(R u71 Z736 71),Z4952,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1689 65),Z5521,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2346 u110 110) u125 125),Z6772,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4292,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z945 84),(R Z5233 u124 124),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R Z1815 u107 107),(R (R (R Z5636 u96 96) u112 112) u124 124),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R Z2634 u179 179),Z6900,(R Z2634 u179 179),(R Z2634 u179 179)⟩⟩,⟨⟨(R u71 Z364 71),Z4470,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1128 u94 94) u118 118),(R (R Z5343 u96 96) u107 107),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z1928,Z5726,Z1928,Z1928⟩,⟨(R (R (R Z2902 u54 54) u64 64) u184 184),Z7145,(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u76 Z583 76),(R Z4604 u107 107),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1341,(R Z5431 u96 96),Z1341,Z1341⟩,⟨(R u57 Z2095 57),(R (R Z5820 u112 112) u120 120),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3388,Z7469,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4076,(R Z7759 u28 28),(R u65 Z32 65)⟩,⟨(R u76 Z785 76),(R Z4995 u112 112),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1723,(R Z5548 u120 120),Z1723,Z1723⟩,⟨Z2461,(R Z6816 u116 116),Z2461,Z2461⟩⟩,⟨⟨Z287,Z4327,Z287,Z287⟩,⟨(R u84 Z1017 84),(R Z5265 u120 120),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1831,(R Z5663 u107 107),Z1831,Z1831⟩,⟨Z2668,Z6954,Z2668,Z2668⟩⟩,⟨⟨(R u65 Z422 65),(R Z4501 u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1167 71),Z5363,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1981 7),(R Z5753 u107 107),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3018,Z7239,Z3018,Z3018⟩⟩,⟨⟨Z609,(R Z4642 u124 124),Z609,Z609⟩,⟨Z1392,Z5449,Z1392,Z1392⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R Z5847 u112 112) u120 120),(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨Z3446,Z7547,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4195,(R Z7806 u116 116),(R u65 Z66 65)⟩,⟨Z859,(R Z5036 u112 112),Z859,Z859⟩,⟨Z1746,(R Z5575 u124 124),Z1746,Z1746⟩,⟨(R u57 Z2525 57),(R Z6843 u28 28),(R u57 Z2525 57),(R u57 Z2525 57)⟩⟩,⟨⟨(R u7 Z314 7),Z4384,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1050,Z5287,Z1050,Z1050⟩,⟨Z1866,Z5681,Z1866,Z1866⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z6996 u28 28),(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u76 Z469 76),(R Z4545 u124 124),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R (R Z1232 u96 96) u120 120),(R Z5380 u124 124),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨(R u71 Z2019 71),Z5774,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u128 (R u127 Z3243 127) 128),Z7300,(R u128 (R u127 Z3243 127) 128),(R u128 (R u127 Z3243 127) 128)⟩⟩,⟨⟨Z649,Z4676,Z649,Z649⟩,⟨Z1487,Z5469,Z1487,Z1487⟩,⟨(R Z2210 u171 171),Z6719,(R Z2210 u171 171),(R Z2210 u171 171)⟩,⟨Z3521,Z7613,Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z141,(R Z4244 u120 120),Z141,Z141⟩,⟨(R u84 Z903 84),Z5203,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1764,(R (R Z5608 u96 96) u107 107),Z1764,Z1764⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),Z6866,(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4432 u96 96),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1077,Z5316,Z1077,Z1077⟩,⟨Z1899,(R Z5700 u124 124),Z1899,Z1899⟩,⟨(R Z2849 u63 63),Z7061,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨Z493,Z4572,Z493,Z493⟩,⟨(R u121 Z1279 121),(R (R Z5400 u112 112) u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2049,(R (R Z5798 u107 107) u112 112),Z2049,Z2049⟩,⟨Z3326,(R Z7393 u116 116),Z3326,Z3326⟩⟩,⟨⟨(R Z700 u110 110),(R Z4714 u124 124),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u127 Z1595 127),(R Z5489 u112 112),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u76 Z2283 76),Z6743,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3645,(R Z7648 u28 28),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3866,(R Z7736 u28 28),(R u65 Z20 65)⟩,⟨(R u71 Z745 71),Z4958,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1698 65),(R Z5525 u112 112),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2403,Z6786,Z2403,Z2403⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4304 u120 120),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z952 84),Z5248,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1819,(R (R Z5644 u96 96) u120 120),Z1819,Z1819⟩,⟨Z2655,Z6923,Z2655,Z2655⟩⟩,⟨⟨(R u71 Z368 71),Z4475,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1137 7),(R Z5347 u96 96),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),(R Z5733 u112 112),(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,⟨(R u57 Z2941 57),(R Z7156 u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u76 Z588 76),(R (R Z4612 u107 107) u120 120),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R (R Z1364 u28 28) u155 155),(R Z5435 u96 96),(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨(R u57 Z2102 57),(R Z5825 u120 120),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3415,(R Z7484 u116 116),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4088 u107 107),(R Z7763 u28 28),(R u1 Z37 1)⟩,⟨(R u1 Z814 1),(R Z5010 u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1728,(R Z5554 u107 107),Z1728,Z1728⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),Z6822,(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩⟩,⟨⟨Z291,Z4340,Z291,Z291⟩,⟨(R (R u84 Z1021 84) u116 116),Z5271,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1835,Z5667,Z1835,Z1835⟩,⟨Z2674,Z6971,Z2674,Z2674⟩⟩,⟨⟨(R u65 Z431 65),(R Z4505 u124 124),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z1174 71),Z5367,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1990 7),(R Z5757 u107 107),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3032 57),(R Z7250 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z621,(R Z4650 u112 112),Z621,Z621⟩,⟨(R u84 (R u76 Z1428 76) 84),Z5454,(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨Z2171,(R Z5854 u120 120),Z2171,Z2171⟩,⟨Z3471,(R Z7568 u28 28),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4208,(R Z7815 u116 116),(R u65 Z70 65)⟩,⟨Z881,Z5042,Z881,Z881⟩,⟨Z1752,(R (R Z5584 u120 120) u124 124),Z1752,Z1752⟩,⟨(R u121 Z2542 121),(R Z6847 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u71 Z319 71),Z4399,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1056,(R Z5294 u112 112),Z1056,Z1056⟩,⟨(R Z1870 u116 116),(R Z5685 u124 124),(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z7014 u116 116),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨Z476,(R Z4554 u107 107),Z476,Z476⟩,⟨(R u57 Z1244 57),(R Z5385 u107 107),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2024,Z5779,Z2024,Z2024⟩,⟨(R u128 (R u127 Z3247 127) 128),Z7344,(R u128 (R u127 Z3247 127) 128),(R u128 (R u127 Z3247 127) 128)⟩⟩,⟨⟨Z653,(R Z4686 u124 124),Z653,Z653⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R Z5474 u107 107) u112 112),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2242,Z6724,Z2242,Z2242⟩,⟨Z3546,Z7624,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z4255,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z907,Z5211,Z907,Z907⟩,⟨Z1770,(R (R Z5615 u96 96) u124 124),Z1770,Z1770⟩,⟨Z2596,Z6874,Z2596,Z2596⟩⟩,⟨⟨(R u7 Z336 7),(R Z4440 u96 96),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R Z5320 u112 112),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨Z1905,(R Z5708 u107 107),Z1905,Z1905⟩,⟨Z2864,(R Z7072 u28 28),Z2864,Z2864⟩⟩,⟨⟨(R u76 Z520 76),(R Z4581 u124 124),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R (R (R Z1309 u28 28) u30 30) u154 154),(R Z5406 u124 124),(R (R (R Z1309 u28 28) u30 30) u154 154),(R (R (R Z1309 u28 28) u30 30) u154 154)⟩,⟨Z2069,(R Z5803 u107 107),Z2069,Z2069⟩,⟨Z3353,Z7417,Z3353,Z3353⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R (R Z4723 u120 120) u124 124),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1614,Z5494,Z1614,Z1614⟩,⟨Z2313,Z6755,Z2313,Z2313⟩,⟨Z3663,(R Z7671 u116 116),Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3947 u112 112),(R (R Z7746 u28 28) u116 116),(R u65 Z24 65)⟩,⟨Z758,Z4962,Z758,Z758⟩,⟨(R u65 Z1704 65),(R Z5529 u120 120),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2412,Z6795,Z2412,Z2412⟩⟩,⟨⟨Z267,(R Z4308 u124 124),Z267,Z267⟩,⟨(R u84 Z998 84),Z5252,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1823,Z5653,Z1823,Z1823⟩,⟨Z2659,Z6934,Z2659,Z2659⟩⟩,⟨⟨(R u1 Z389 1),Z4484,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1145 7),Z5353,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1957,Z5738,Z1957,Z1957⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),Z7197,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨(R u76 Z592 76),(R (R Z4616 u107 107) u124 124),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1378,(R (R Z5440 u96 96) u120 120),Z1378,Z1378⟩,⟨(R u121 Z2126 121),(R Z5833 u124 124),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3424,Z7508,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4104,(R (R Z7768 u28 28) u116 116),(R u1 Z42 1)⟩,⟨(R u65 Z843 65),(R Z5019 u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1734,(R Z5563 u120 120),Z1734,Z1734⟩,⟨Z2507,Z6830,Z2507,Z2507⟩⟩,⟨⟨Z295,Z4352,Z295,Z295⟩,⟨Z1027,(R Z5277 u107 107),Z1027,Z1027⟩,⟨(R Z1839 u164 164),(R Z5672 u107 107),(R Z1839 u164 164),(R Z1839 u164 164)⟩,⟨Z2683,Z6978,Z2683,Z2683⟩⟩,⟨⟨Z450,Z4516,Z450,Z450⟩,⟨Z1191,(R Z5371 u124 124),Z1191,Z1191⟩,⟨(R u7 Z1996 7),Z5762,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u127 (R u121 Z3057 121) 127),(R (R Z7255 u28 28) u116 116),(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨Z629,(R Z4655 u112 112),Z629,Z629⟩,⟨Z1461,Z5459,Z1461,Z1461⟩,⟨(R Z2186 u122 122),(R (R Z5860 u120 120) u124 124),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3498,(R Z7588 u28 28),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4220 u107 107),(R Z7825 u116 116),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z891 84),(R Z5049 u124 124),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1756,(R Z5590 u96 96),Z1756,Z1756⟩,⟨(R u121 Z2550 121),(R Z6854 u116 116),(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4411 u120 120),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1064,(R Z5301 u124 124),Z1064,Z1064⟩,⟨Z1876,(R (R Z5690 u112 112) u120 120),Z1876,Z1876⟩,⟨(R Z2771 u125 125),Z7028,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u76 Z480 76),(R Z4562 u112 112),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u57 Z1251 57),(R Z5390 u112 112),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2038,(R (R Z5786 u120 120) u124 124),Z2038,Z2038⟩,⟨(R u127 Z3257 127),(R Z7357 u28 28),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R Z4698 u120 120),(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨Z1554,(R (R Z5478 u107 107) u120 120),Z1554,Z1554⟩,⟨Z2247,(R Z6729 u116 116),Z2247,Z2247⟩,⟨Z3609,Z7634,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),Z4266,(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨Z915,(R Z5215 u112 112),Z915,Z915⟩,⟨Z1787,(R (R (R Z5623 u96 96) u107 107) u124 124),Z1787,Z1787⟩,⟨(R (R Z2611 u118 118) u122 122),(R Z6881 u116 116),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4452 u96 96),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1103,(R Z5324 u120 120),Z1103,Z1103⟩,⟨Z1914,(R Z5715 u124 124),Z1914,Z1914⟩,⟨(R u127 Z2869 127),Z7081,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u76 Z574 76),(R Z4590 u107 107),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z5412 u120 120),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R Z2080 u112 112) u120 120),(R (R Z5808 u107 107) u120 120),(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,⟨Z3373,Z7437,Z3373,Z3373⟩⟩,⟨⟨(R u7 Z713 7),(R Z4934 u120 120),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R (R Z1631 u28 28) u64 64) u160 160),(R Z5500 u120 120),(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R (R Z1631 u28 28) u64 64) u160 160)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z6760,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,⟨Z3726,(R Z7692 u28 28),Z3726,Z3726⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3756,Z7717,(R u1 Z7 1)⟩,⟨(R u7 Z722 7),Z4947,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1672 1),(R Z5515 u96 96),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2342 u110 110) u125 125),Z6768,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4284,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z938 u20 20),(R Z5220 u124 124),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1797,(R (R Z5632 u96 96) u112 112),Z1797,Z1797⟩,⟨Z2629,Z6892,Z2629,Z2629⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4462 u96 96) u124 124),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1125 u118 118),(R Z5337 u120 120),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z1923,(R (R Z5722 u107 107) u120 120),Z1923,Z1923⟩,⟨Z2897,(R Z7130 u28 28),Z2897,Z2897⟩⟩,⟨⟨(R u76 Z580 76),(R Z4600 u107 107),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R Z1338 u122 122),Z5425,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u57 Z2089 57),(R Z5817 u112 112),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3384,Z7454,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4060,(R Z7754 u28 28),(R u65 Z29 65)⟩,⟨Z778,(R (R Z4989 u96 96) u124 124),Z778,Z778⟩,⟨Z1717,Z5543,Z1717,Z1717⟩,⟨(R u127 Z2443 127),Z6811,(R u127 Z2443 127),(R u127 Z2443 127)⟩⟩,⟨⟨Z284,Z4322,Z284,Z284⟩,⟨(R u84 Z1007 84),(R Z5261 u112 112),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1828,Z5658,Z1828,Z1828⟩,⟨(R Z2664 u116 116),Z6940,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u65 Z415 65),Z4496,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1161 71),Z5359,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z1975 u110 110) u118 118),(R Z5745 u124 124),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R u121 Z2962 121),Z7223,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u76 Z597 76),Z4636,(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1389,Z5446,Z1389,Z1389⟩,⟨Z2145,(R (R Z5841 u112 112) u124 124),Z2145,Z2145⟩,⟨Z3441,Z7519,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4115 u124 124),Z7799,(R u65 Z63 65)⟩,⟨(R u65 Z853 65),(R Z5029 u112 112),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1741,(R (R Z5570 u112 112) u124 124),Z1741,Z1741⟩,⟨(R u57 Z2521 57),(R Z6840 u28 28),(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4364 u124 124),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1041,(R (R Z5283 u107 107) u124 124),Z1041,Z1041⟩,⟨Z1855,(R (R Z5677 u107 107) u120 120),Z1855,Z1855⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z6990 u116 116),(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R Z462 u12 12),Z4532,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R Z1205 u20 20),Z5377,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u71 Z2013 71),(R Z5770 u112 112),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),Z7295,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z644,(R (R Z4666 u112 112) u124 124),Z644,Z644⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R Z5466 u112 112),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨Z2207,Z6715,Z2207,Z2207⟩,⟨Z3506,(R (R Z7595 u28 28) u116 116),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4232,(R Z7835 u116 116),(R u71 (R u65 Z125 65) 71)⟩,⟨Z899,Z5198,Z899,Z899⟩,⟨Z1761,(R (R Z5596 u96 96) u124 124),Z1761,Z1761⟩,⟨Z2564,Z6863,Z2564,Z2564⟩⟩,⟨⟨(R u71 Z329 71),(R Z4416 u124 124),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1074,Z5313,Z1074,Z1074⟩,⟨Z1888,(R Z5696 u124 124),Z1888,Z1888⟩,⟨Z2831,Z7056,Z2831,Z2831⟩⟩,⟨⟨Z485,Z4567,Z485,Z485⟩,⟨(R u121 Z1274 121),(R Z5397 u112 112),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2046,(R (R Z5794 u107 107) u124 124),Z2046,Z2046⟩,⟨Z3321,(R Z7375 u116 116),Z3321,Z3321⟩⟩,⟨⟨Z680,(R Z4704 u124 124),Z680,Z680⟩,⟨(R Z1579 u63 63),(R Z5485 u120 120),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2256,Z6740,Z2256,Z2256⟩,⟨Z3641,Z7642,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3823,Z7729,(R u1 Z17 1)⟩,⟨(R u71 Z739 71),Z4954,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1692 65),Z5522,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2347 u125 125),Z6774,(R Z2347 u125 125),(R Z2347 u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4296,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z947 84),(R (R Z5238 u96 96) u107 107),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R Z1816 u107 107),(R Z5638 u96 96),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R Z2635 u179 179),Z6920,(R Z2635 u179 179),(R Z2635 u179 179)⟩⟩,⟨⟨(R u71 Z365 71),Z4472,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1129,(R Z5344 u96 96),Z1129,Z1129⟩,⟨Z1931,(R Z5729 u120 120),Z1931,Z1931⟩,⟨(R (R (R Z2904 u54 54) u64 64) u184 184),(R Z7150 u116 116),(R (R (R Z2904 u54 54) u64 64) u184 184),(R (R (R Z2904 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u76 Z585 76),(R Z4608 u107 107),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1355,(R Z5432 u96 96),Z1355,Z1355⟩,⟨(R u57 Z2097 57),(R (R Z5821 u112 112) u124 124),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3390,Z7470,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4080,(R Z7760 u28 28),(R u65 Z33 65)⟩,⟨(R u76 Z795 76),Z4996,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1724,(R Z5549 u124 124),Z1724,Z1724⟩,⟨Z2463,Z6818,Z2463,Z2463⟩⟩,⟨⟨Z288,Z4328,Z288,Z288⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z5266 u124 124),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1832,Z5664,Z1832,Z1832⟩,⟨Z2669,Z6955,Z2669,Z2669⟩⟩,⟨⟨(R u65 Z424 65),(R Z4502 u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1169 71),(R Z5364 u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1984 7),(R (R Z5754 u107 107) u112 112),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3020 57),Z7242,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z615,(R Z4643 u124 124),Z615,Z615⟩,⟨Z1393,Z5450,Z1393,Z1393⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R Z5848 u112 112) u124 124),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨Z3447,(R Z7550 u116 116),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4196,Z7808,(R u65 Z67 65)⟩,⟨Z864,(R Z5037 u112 112),Z864,Z864⟩,⟨Z1749,(R Z5578 u120 120),Z1749,Z1749⟩,⟨(R u121 Z2535 121),(R Z6844 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4388 u107 107),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1051,(R Z5290 u124 124),Z1051,Z1051⟩,⟨(R Z1867 u116 116),Z5682,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z2758,(R Z6997 u28 28),Z2758,Z2758⟩⟩,⟨⟨(R u76 Z470 76),(R Z4546 u124 124),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1235,(R Z5382 u107 107),Z1235,Z1235⟩,⟨(R u71 Z2021 71),Z5775,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u128 (R u127 Z3244 127) 128),Z7301,(R u128 (R u127 Z3244 127) 128),(R u128 (R u127 Z3244 127) 128)⟩⟩,⟨⟨Z650,(R Z4683 u120 120),Z650,Z650⟩,⟨Z1490,(R Z5470 u120 120),Z1490,Z1490⟩,⟨(R Z2211 u171 171),Z6720,(R Z2211 u171 171),(R Z2211 u171 171)⟩,⟨Z3522,Z7614,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R Z4246 u124 124),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u84 Z904 84),(R Z5205 u120 120),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1765,(R (R Z5610 u96 96) u112 112),Z1765,Z1765⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),(R Z6867 u116 116),(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4434 u96 96) u107 107),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1079,Z5317,Z1079,Z1079⟩,⟨Z1900,(R Z5702 u120 120),Z1900,Z1900⟩,⟨(R Z2850 u63 63),Z7062,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨Z509,Z4576,Z509,Z509⟩,⟨(R u121 Z1280 121),(R (R Z5401 u112 112) u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2053,(R (R (R Z5799 u107 107) u112 112) u120 120),Z2053,Z2053⟩,⟨Z3327,(R Z7401 u28 28),Z3327,Z3327⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R Z4715 u124 124),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R u127 Z1597 127),(R Z5490 u112 112),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R (R (R Z2289 u107 107) u112 112) u124 124),(R Z6746 u116 116),(R (R (R Z2289 u107 107) u112 112) u124 124),(R (R (R Z2289 u107 107) u112 112) u124 124)⟩,⟨Z3649,Z7654,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3868,(R Z7741 u28 28),(R u65 Z21 65)⟩,⟨(R u71 Z746 71),(R Z4959 u112 112),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1700 65),Z5526,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2405,Z6788,Z2405,Z2405⟩⟩,⟨⟨Z247,(R Z4305 u124 124),Z247,Z247⟩,⟨Z958,(R Z5249 u107 107),Z958,Z958⟩,⟨Z1820,(R (R Z5645 u96 96) u124 124),Z1820,Z1820⟩,⟨Z2656,Z6925,Z2656,Z2656⟩⟩,⟨⟨(R u71 Z369 71),Z4476,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u7 Z1139 7),(R (R Z5349 u96 96) u120 120),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R Z5734 u112 112),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R u57 Z2945 57),(R Z7165 u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u76 Z589 76),(R (R Z4613 u107 107) u124 124),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R (R Z1365 u28 28) u155 155),(R (R Z5436 u96 96) u112 112),(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩,⟨(R u121 Z2115 121),(R Z5826 u124 124),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3417,(R Z7502 u28 28),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4092,(R (R Z7764 u28 28) u116 116),(R u1 Z38 1)⟩,⟨(R u1 Z817 1),(R Z5012 u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1729,(R (R Z5556 u107 107) u120 120),Z1729,Z1729⟩,⟨(R (R (R Z2478 u46 46) u64 64) u176 176),Z6823,(R (R (R Z2478 u46 46) u64 64) u176 176),(R (R (R Z2478 u46 46) u64 64) u176 176)⟩⟩,⟨⟨Z292,(R Z4342 u112 112),Z292,Z292⟩,⟨(R (R u84 Z1022 84) u116 116),Z5272,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1836,Z5668,Z1836,Z1836⟩,⟨Z2677,(R Z6972 u28 28),Z2677,Z2677⟩⟩,⟨⟨Z436,(R Z4506 u124 124),Z436,Z436⟩,⟨(R u71 Z1175 71),Z5368,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1992 7),(R (R Z5758 u107 107) u120 120),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3033 57),(R Z7251 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z625,(R Z4651 u112 112),Z625,Z625⟩,⟨(R u84 (R u76 Z1434 76) 84),(R Z5455 u107 107),(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨Z2177,(R Z5855 u124 124),Z2177,Z2177⟩,⟨Z3489,Z7582,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4213,Z7818,(R u65 Z71 65)⟩,⟨Z882,(R Z5044 u120 120),Z882,Z882⟩,⟨Z1753,(R Z5587 u96 96),Z1753,Z1753⟩,⟨(R u121 Z2544 121),Z6849,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u71 Z320 71),Z4400,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1058,(R (R Z5295 u112 112) u120 120),Z1058,Z1058⟩,⟨Z1871,(R Z5687 u112 112),Z1871,Z1871⟩,⟨(R (R Z2767 u118 118) u125 125),Z7017,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u76 Z477 76),(R Z4556 u107 107),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u57 Z1245 57),(R Z5386 u107 107),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2030,(R Z5780 u120 120),Z2030,Z2030⟩,⟨(R u127 Z3254 127),Z7348,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z654,(R Z4687 u124 124),Z654,Z654⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5475 u107 107),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2243,Z6725,Z2243,Z2243⟩,⟨Z3547,(R Z7625 u116 116),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z4260,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨Z908,Z5212,Z908,Z908⟩,⟨Z1773,(R (R (R Z5618 u96 96) u107 107) u112 112),Z1773,Z1773⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),Z6875,(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4444 u96 96) u112 112),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5321,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨Z1908,(R Z5710 u112 112),Z1908,Z1908⟩,⟨(R u127 Z2865 127),Z7073,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R u76 Z522 76),(R Z4582 u124 124),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z5408,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R Z2077 u112 112) u120 120),(R (R Z5804 u107 107) u120 120),(R (R Z2077 u112 112) u120 120),(R (R Z2077 u112 112) u120 120)⟩,⟨Z3355,Z7418,Z3355,Z3355⟩⟩,⟨⟨Z705,(R (R Z4724 u120 120) u124 124),Z705,Z705⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z5496 u120 120),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z6756,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨Z3665,(R Z7683 u116 116),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3963 u120 120),(R Z7748 u28 28),(R u65 Z25 65)⟩,⟨Z761,(R Z4963 u120 120),Z761,Z761⟩,⟨Z1706,(R Z5530 u124 124),Z1706,Z1706⟩,⟨(R Z2425 u63 63),Z6799,(R Z2425 u63 63),(R Z2425 u63 63)⟩⟩,⟨⟨Z268,Z4315,Z268,Z268⟩,⟨(R u84 Z999 84),Z5253,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1824,(R Z5654 u107 107),Z1824,Z1824⟩,⟨(R Z2660 u116 116),Z6935,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4485 u112 112),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1146 7),(R Z5354 u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1963,(R Z5740 u120 120),Z1963,Z1963⟩,⟨(R u121 Z2955 121),(R Z7200 u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u76 Z593 76),(R Z4624 u112 112),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1379,(R (R Z5441 u96 96) u124 124),Z1379,Z1379⟩,⟨(R u121 Z2128 121),(R (R Z5835 u120 120) u124 124),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3425,(R Z7510 u116 116),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4108,Z7776,(R u1 Z43 1)⟩,⟨(R u65 Z845 65),(R (R Z5022 u107 107) u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1735,(R Z5564 u124 124),Z1735,Z1735⟩,⟨(R u57 Z2509 57),Z6832,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z296,(R Z4359 u120 120),Z296,Z296⟩,⟨Z1028,(R (R Z5278 u107 107) u112 112),Z1028,Z1028⟩,⟨(R Z1843 u164 164),(R (R Z5673 u107 107) u112 112),(R Z1843 u164 164),(R Z1843 u164 164)⟩,⟨(R Z2690 u20 20),(R Z6980 u116 116),(R Z2690 u20 20),(R Z2690 u20 20)⟩⟩,⟨⟨Z457,(R Z4518 u107 107),Z457,Z457⟩,⟨Z1196,(R Z5373 u107 107),Z1196,Z1196⟩,⟨(R u7 Z1997 7),(R Z5765 u120 120),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z3059 121),Z7273,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z631,(R Z4658 u112 112),Z631,Z631⟩,⟨Z1464,(R Z5461 u120 120),Z1464,Z1464⟩,⟨(R (R Z2187 u110 110) u122 122),(R Z5864 u124 124),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3500,(R Z7590 u28 28),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4224,Z7827,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z892 84),(R Z5052 u124 124),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1757,(R (R Z5591 u96 96) u112 112),Z1757,Z1757⟩,⟨(R u121 Z2551 121),Z6856,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4412 u120 120),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1067,(R Z5304 u120 120),Z1067,Z1067⟩,⟨Z1877,(R (R Z5691 u112 112) u124 124),Z1877,Z1877⟩,⟨Z2825,(R Z7029 u116 116),Z2825,Z2825⟩⟩,⟨⟨(R u76 Z481 76),(R Z4563 u112 112),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u121 Z1265 121),Z5391,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2041,(R (R Z5789 u107 107) u112 112),Z2041,Z2041⟩,⟨(R u127 (R Z3263 u125 125) 127),(R (R Z7360 u28 28) u116 116),(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R Z4700 u120 120),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨Z1555,(R (R Z5479 u107 107) u124 124),Z1555,Z1555⟩,⟨Z2248,Z6730,Z2248,Z2248⟩,⟨Z3610,Z7636,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4268,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z917,Z5216,Z917,Z917⟩,⟨Z1788,(R (R Z5625 u96 96) u112 112),Z1788,Z1788⟩,⟨(R (R (R Z2612 u116 116) u118 118) u122 122),(R Z6883 u116 116),(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4456 u96 96),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1105,(R Z5325 u124 124),Z1105,Z1105⟩,⟨Z1919,(R (R Z5718 u107 107) u112 112),Z1919,Z1919⟩,⟨(R Z2874 u120 120),Z7107,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R u76 Z576 76),(R Z4592 u107 107),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1317,(R Z5413 u124 124),Z1317,Z1317⟩,⟨(R (R Z2081 u112 112) u120 120),(R (R Z5809 u107 107) u124 124),(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,⟨Z3375,(R Z7445 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u7 Z714 7),(R Z4935 u124 124),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R Z5501 u124 124),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2332,(R Z6762 u116 116),Z2332,Z2332⟩,⟨Z3727,(R Z7693 u28 28),Z3727,Z3727⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3795,Z7722,(R u1 Z13 1)⟩,⟨(R u7 Z723 7),(R Z4949 u120 120),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1677 1),(R Z5516 u96 96),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z6769 u28 28),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4288 u112 112),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z940 u20 20),(R Z5226 u107 107),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1813 u107 107),(R (R Z5634 u96 96) u112 112),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2630,Z6894,Z2630,Z2630⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4463 u96 96) u124 124),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5338 u124 124),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z1924,(R (R Z5723 u107 107) u124 124),Z1924,Z1924⟩,⟨(R (R (R Z2899 u54 54) u64 64) u184 184),(R Z7132 u28 28),(R (R (R Z2899 u54 54) u64 64) u184 184),(R (R (R Z2899 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u76 Z581 76),(R Z4602 u107 107),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R (R Z1339 u94 94) u122 122),(R Z5428 u120 120),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨(R u57 Z2091 57),(R Z5818 u112 112),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3385,Z7461,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4072 u96 96),(R Z7755 u28 28),(R u65 Z30 65)⟩,⟨(R Z779 u12 12),(R Z4993 u107 107),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1718,(R Z5544 u112 112),Z1718,Z1718⟩,⟨(R (R Z2449 u107 107) u112 112),Z6813,(R (R Z2449 u107 107) u112 112),(R (R Z2449 u107 107) u112 112)⟩⟩,⟨⟨Z285,Z4323,Z285,Z285⟩,⟨(R u84 Z1008 84),Z5262,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1829,(R Z5660 u120 120),Z1829,Z1829⟩,⟨Z2665,Z6950,Z2665,Z2665⟩⟩,⟨⟨(R u65 Z418 65),Z4498,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1163 71),(R Z5360 u120 120),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z1976 u110 110) u118 118),(R Z5748 u124 124),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R u121 Z2963 121),(R Z7225 u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u76 Z598 76),(R Z4640 u120 120),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1390,(R Z5447 u112 112),Z1390,Z1390⟩,⟨Z2151,(R (R Z5844 u112 112) u120 120),Z2151,Z2151⟩,⟨Z3443,(R Z7520 u116 116),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4116 u124 124),Z7800,(R u65 Z64 65)⟩,⟨(R u65 Z854 65),(R Z5033 u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1743,Z5572,Z1743,Z1743⟩,⟨(R u57 Z2522 57),(R Z6841 u28 28),(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4372 u96 96),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1044,(R Z5285 u112 112),Z1044,Z1044⟩,⟨Z1857,(R (R Z5678 u107 107) u124 124),Z1857,Z1857⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),Z6991,(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R Z464 u12 12),Z4540,(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R u84 Z1209 84),Z5378,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u71 Z2016 71),(R (R Z5771 u112 112) u120 120),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R Z7297 u28 28),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z646,(R (R Z4667 u112 112) u124 124),Z646,Z646⟩,⟨Z1484,Z5467,Z1484,Z1484⟩,⟨Z2208,Z6717,Z2208,Z2208⟩,⟨Z3517,Z7598,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4236,(R Z7844 u116 116),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z901 84),(R Z5199 u107 107),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1762,(R (R Z5601 u96 96) u112 112),Z1762,Z1762⟩,⟨Z2570,Z6864,Z2570,Z2570⟩⟩,⟨⟨(R u71 Z330 71),(R Z4424 u96 96),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1075,(R Z5314 u96 96),Z1075,Z1075⟩,⟨Z1893,Z5698,Z1893,Z1893⟩,⟨Z2832,(R Z7058 u28 28),Z2832,Z2832⟩⟩,⟨⟨Z486,Z4568,Z486,Z486⟩,⟨(R u121 Z1276 121),(R Z5398 u112 112),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2047,(R (R Z5796 u107 107) u112 112),Z2047,Z2047⟩,⟨Z3323,Z7378,Z3323,Z3323⟩⟩,⟨⟨Z683,(R Z4712 u120 120),Z683,Z683⟩,⟨(R u127 Z1592 127),(R Z5486 u124 124),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨Z2259,Z6741,Z2259,Z2259⟩,⟨Z3642,(R Z7645 u28 28),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3825,(R Z7734 u28 28),(R u1 Z18 1)⟩,⟨(R u71 Z740 71),Z4956,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1694 65),(R Z5523 u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2401,Z6780,Z2401,Z2401⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4300,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z948 84),(R (R Z5240 u96 96) u112 112),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R Z1817 u107 107),(R (R Z5640 u96 96) u120 120),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R Z2637 u179 179),Z6921,(R Z2637 u179 179),(R Z2637 u179 179)⟩⟩,⟨⟨(R u71 Z366 71),Z4473,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1132 7),(R (R Z5345 u96 96) u112 112),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1937,(R Z5730 u124 124),Z1937,Z1937⟩,⟨(R u57 Z2939 57),Z7153,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u76 Z586 76),(R (R Z4610 u107 107) u120 120),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1358,(R Z5433 u96 96),Z1358,Z1358⟩,⟨(R u57 Z2099 57),Z5823,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3412,(R Z7472 u116 116),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4084,(R (R Z7761 u28 28) u116 116),(R u65 Z34 65)⟩,⟨(R (R Z808 u96 96) u112 112),(R Z4999 u120 120),(R (R Z808 u96 96) u112 112),(R (R Z808 u96 96) u112 112)⟩,⟨Z1725,(R (R Z5552 u107 107) u112 112),Z1725,Z1725⟩,⟨Z2472,(R Z6819 u28 28),Z2472,Z2472⟩⟩,⟨⟨Z289,(R Z4334 u107 107),Z289,Z289⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5268 u107 107),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1833,(R Z5665 u112 112),Z1833,Z1833⟩,⟨Z2671,(R Z6957 u116 116),Z2671,Z2671⟩⟩,⟨⟨(R u65 Z428 65),(R Z4503 u120 120),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1171 71),Z5365,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1986 7),(R Z5755 u107 107),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3021 57),Z7247,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z618,(R Z4644 u124 124),Z618,Z618⟩,⟨(R u84 Z1422 84),(R Z5451 u120 120),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z5850 u112 112) u120 120) u124 124),(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨Z3469,(R Z7559 u116 116),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4204 u96 96),(R Z7810 u116 116),(R u65 Z68 65)⟩,⟨Z869,(R (R Z5039 u112 112) u120 120),Z869,Z869⟩,⟨Z1750,(R Z5579 u124 124),Z1750,Z1750⟩,⟨(R u121 Z2538 121),(R Z6845 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u7 Z317 7),Z4392,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1053,(R Z5292 u112 112),Z1053,Z1053⟩,⟨(R Z1868 u116 116),Z5683,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨Z2761,(R (R Z6999 u28 28) u116 116),Z2761,Z2761⟩⟩,⟨⟨Z472,(R Z4547 u124 124),Z472,Z472⟩,⟨(R u57 Z1239 57),(R (R Z5383 u107 107) u112 112),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u71 Z2022 71),(R Z5776 u120 120),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u128 (R u127 Z3245 127) 128),Z7323,(R u128 (R u127 Z3245 127) 128),(R u128 (R u127 Z3245 127) 128)⟩⟩,⟨⟨Z651,(R Z4684 u120 120),Z651,Z651⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5471 u124 124),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R Z2212 u171 171),(R Z6721 u28 28),(R Z2212 u171 171),(R Z2212 u171 171)⟩,⟨Z3524,(R Z7616 u116 116),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4247 u124 124),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u84 Z905 84),(R Z5206 u124 124),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1767,(R Z5611 u96 96),Z1767,Z1767⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),Z6868,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩⟩,⟨⟨Z334,(R (R Z4435 u96 96) u107 107),Z334,Z334⟩,⟨Z1082,(R Z5318 u107 107),Z1082,Z1082⟩,⟨Z1902,(R Z5703 u124 124),Z1902,Z1902⟩,⟨(R u127 Z2862 127),Z7067,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R Z514 u12 12),(R Z4578 u120 120),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1282,Z5403,Z1282,Z1282⟩,⟨Z2055,(R (R (R Z5800 u107 107) u112 112) u124 124),Z2055,Z2055⟩,⟨Z3351,Z7404,Z3351,Z3351⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z4716 u124 124),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u127 Z1598 127),(R (R Z5491 u112 112) u120 120),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨Z2295,Z6749,Z2295,Z2295⟩,⟨Z3651,Z7667,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3898,(R Z7743 u28 28),(R u65 Z22 65)⟩,⟨(R u71 Z748 71),Z4960,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1701 65),Z5527,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2406,(R Z6791 u116 116),Z2406,Z2406⟩⟩,⟨⟨Z263,(R Z4306 u124 124),Z263,Z263⟩,⟨Z969,Z5250,Z969,Z969⟩,⟨Z1821,(R (R Z5648 u96 96) u124 124),Z1821,Z1821⟩,⟨Z2657,Z6926,Z2657,Z2657⟩⟩,⟨⟨(R u71 Z370 71),(R Z4478 u107 107),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u7 Z1141 7),(R (R Z5350 u96 96) u124 124),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R Z5735 u112 112) u120 120),(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,⟨(R u57 Z2946 57),Z7189,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u76 Z590 76),(R (R Z4614 u107 107) u124 124),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1368,(R Z5437 u96 96),Z1368,Z1368⟩,⟨(R u121 Z2117 121),(R Z5829 u120 120),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3418,Z7503,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4094 u112 112),(R Z7765 u28 28),(R u1 Z40 1)⟩,⟨(R u1 Z823 1),(R Z5014 u112 112),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1730,(R (R Z5557 u107 107) u124 124),Z1730,Z1730⟩,⟨(R (R Z2479 u64 64) u176 176),Z6824,(R (R Z2479 u64 64) u176 176),(R (R Z2479 u64 64) u176 176)⟩⟩,⟨⟨Z293,Z4347,Z293,Z293⟩,⟨Z1023,(R Z5274 u120 120),Z1023,Z1023⟩,⟨Z1837,(R Z5669 u120 120),Z1837,Z1837⟩,⟨Z2678,Z6973,Z2678,Z2678⟩⟩,⟨⟨Z440,(R Z4507 u124 124),Z440,Z440⟩,⟨Z1177,Z5369,Z1177,Z1177⟩,⟨(R u7 Z1993 7),(R (R Z5759 u107 107) u124 124),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3034 57),(R Z7252 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z626,(R Z4652 u112 112),Z626,Z626⟩,⟨Z1447,(R Z5457 u112 112),Z1447,Z1447⟩,⟨(R (R Z2183 u110 110) u122 122),(R Z5857 u120 120),(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨Z3491,Z7583,Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z87,Z4215,(R Z7821 u116 116),Z87⟩,⟨Z884,(R Z5045 u124 124),Z884,Z884⟩,⟨Z1754,(R Z5588 u96 96),Z1754,Z1754⟩,⟨(R u121 Z2547 121),Z6850,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 Z321 71),Z4404,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1060,(R (R Z5296 u112 112) u124 124),Z1060,Z1060⟩,⟨Z1873,(R Z5688 u112 112),Z1873,Z1873⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z7020 u116 116),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u76 Z478 76),Z4560,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u57 Z1248 57),(R (R Z5387 u107 107) u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2035,(R Z5781 u124 124),Z2035,Z2035⟩,⟨(R u127 Z3255 127),Z7352,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z657,(R Z4688 u124 124),Z657,Z657⟩,⟨(R Z1499 u125 125),(R Z5476 u107 107),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2244,Z6726,Z2244,Z2244⟩,⟨Z3550,(R Z7628 u116 116),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),(R Z4263 u96 96),(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨Z909,(R Z5213 u107 107),Z909,Z909⟩,⟨Z1779,(R (R Z5619 u96 96) u107 107),Z1779,Z1779⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),(R Z6876 u116 116),(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4447 u96 96),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5322,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z1909,Z5712,Z1909,Z1909⟩,⟨(R u127 Z2866 127),Z7075,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R u76 Z525 76),(R Z4583 u124 124),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z5409 u120 120),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R Z2078 u112 112),(R (R Z5805 u107 107) u124 124),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨Z3357,Z7420,Z3357,Z3357⟩⟩,⟨⟨(R u7 Z707 7),Z4922,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R Z5497 u124 124),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z6757,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,⟨Z3670,(R Z7690 u28 28),Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3966 u124 124),(R Z7749 u28 28),(R u65 Z26 65)⟩,⟨Z768,(R Z4964 u124 124),Z768,Z768⟩,⟨Z1712,(R Z5539 u120 120),Z1712,Z1712⟩,⟨(R Z2426 u63 63),Z6801,(R Z2426 u63 63),(R Z2426 u63 63)⟩⟩,⟨⟨Z269,(R Z4319 u96 96),Z269,Z269⟩,⟨(R u84 Z1001 84),(R Z5255 u120 120),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1825,Z5655,Z1825,Z1825⟩,⟨(R Z2661 u116 116),(R Z6936 u28 28),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4486 u112 112),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u7 Z1148 7),Z5355,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z1971 u110 110) u118 118),(R Z5741 u124 124),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R u121 Z2956 121),Z7201,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u76 Z594 76),Z4625,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1381,Z5443,Z1381,Z1381⟩,⟨(R Z2131 u107 107),(R Z5838 u112 112),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3427,Z7513,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4112 u120 120),Z7777,(R u1 Z44 1)⟩,⟨(R u65 Z847 65),(R Z5023 u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1736,(R Z5566 u112 112),Z1736,Z1736⟩,⟨(R u57 Z2512 57),Z6834,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨Z297,(R Z4360 u120 120),Z297,Z297⟩,⟨Z1030,(R Z5279 u107 107),Z1030,Z1030⟩,⟨Z1845,(R Z5674 u107 107),Z1845,Z1845⟩,⟨(R Z2691 u20 20),Z6983,(R Z2691 u20 20),(R Z2691 u20 20)⟩⟩,⟨⟨Z459,(R Z4520 u107 107),Z459,Z459⟩,⟨Z1197,Z5374,Z1197,Z1197⟩,⟨(R u71 Z2007 71),(R Z5766 u124 124),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3079,(R Z7276 u116 116),Z3079,Z3079⟩⟩,⟨⟨Z632,(R (R Z4662 u112 112) u120 120),Z632,Z632⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R Z5462 u124 124),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R (R Z2188 u110 110) u122 122),(R (R Z5866 u120 120) u124 124),(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨Z3501,(R Z7591 u28 28),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4225 u112 112),(R Z7828 u116 116),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z894 84),(R (R Z5054 u120 120) u124 124),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1758,(R Z5592 u96 96),Z1758,Z1758⟩,⟨Z2556,Z6858,Z2556,Z2556⟩⟩,⟨⟨(R u71 Z326 71),(R Z4413 u124 124),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1070,(R Z5305 u124 124),Z1070,Z1070⟩,⟨Z1879,Z5693,Z1879,Z1879⟩,⟨Z2826,Z7030,Z2826,Z2826⟩⟩,⟨⟨(R u76 Z482 76),(R Z4564 u112 112),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u121 Z1268 121),Z5392,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2042,(R Z5790 u107 107),Z2042,Z2042⟩,⟨Z3317,Z7363,Z3317,Z3317⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R Z4701 u124 124),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨Z1556,(R Z5481 u112 112),Z1556,Z1556⟩,⟨Z2250,Z6731,Z2250,Z2250⟩,⟨Z3613,Z7637,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4272,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z928,Z5217,Z928,Z928⟩,⟨Z1790,(R Z5626 u96 96),Z1790,Z1790⟩,⟨Z2613,Z6889,Z2613,Z2613⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4459 u96 96) u120 120),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1108,(R Z5331 u107 107),Z1108,Z1108⟩,⟨Z1920,(R Z5719 u107 107),Z1920,Z1920⟩,⟨Z2884,(R Z7118 u28 28),Z2884,Z2884⟩⟩,⟨⟨(R u76 Z577 76),(R (R Z4594 u107 107) u112 112),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1322,(R (R Z5415 u120 120) u124 124),Z1322,Z1322⟩,⟨(R (R Z2082 u112 112) u120 120),(R (R Z5811 u107 107) u120 120),(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,⟨Z3376,(R Z7446 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R u7 Z716 7),Z4937,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1659,(R Z5503 u120 120),Z1659,Z1659⟩,⟨Z2334,Z6765,Z2334,Z2334⟩,⟨Z3750,Z7698,Z3750,Z3750⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38759 ok38759)
