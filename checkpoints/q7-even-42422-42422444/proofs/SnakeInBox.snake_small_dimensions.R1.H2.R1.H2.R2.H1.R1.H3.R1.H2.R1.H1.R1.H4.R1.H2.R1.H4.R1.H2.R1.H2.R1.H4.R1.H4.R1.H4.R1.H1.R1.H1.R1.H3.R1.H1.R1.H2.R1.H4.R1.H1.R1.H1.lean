import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s28009 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 14630838283) (lf 7674737351848366751806) (lf 155653)) (node (lf 10805829787) (lf 139648178061336) (lf 10805829787) (lf 10805829787)) (node (lf 1432179319744348190) (lf 17047568570) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 196819964190790) (lf 7969732104954111623176) (lf 196819964190790) (lf 196819964190790))) (node (node (lf 13490069641) (lf 864790093561856052) (lf 13490069641) (lf 13490069641)) (node (lf 99517413499013) (lf 119857237196828) (lf 99517413499013) (lf 99517413499013)) (node (lf 56630151028807) (lf 14631403596) (lf 56630151028807) (lf 56630151028807)) (node (lf 16175194321) (lf 7969885229540465754124) (lf 16175194321) (lf 16175194321))) (node (node (lf 11879456905) (lf 1026932874555457612) (lf 11879456905) (lf 11879456905)) (node (lf 792728653582860428) (lf 119858310938668) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 936861435992506508) (lf 1117024657037197398) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 3178773) (lf 972878684648833046) (lf 3178773) (lf 3178773))) (node (node (lf 88520954929301) (lf 7379400274593406222360) (lf 88520954929301) (lf 88520954929301)) (node (lf 169328347742228) (lf 1053952276181876790) (lf 169328347742228) (lf 169328347742228)) (node (lf 48934106505241) (lf 114360215797796) (lf 48934106505241) (lf 48934106505241)) (node (lf 3211591) (lf 972878685588357156) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1597575) (lf 83569326358539) (lf 1597575) (lf 1597575)) (node (lf 53330676293657) (lf 6715425576528734748700) (lf 53330676293657) (lf 53330676293657)) (node (lf 7084410014100092207262) (lf 15705047104) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 16712081637) (lf 7969849198544423469064) (lf 16712081637) (lf 16712081637))) (node (node (lf 81000833945388945089052676) (lf 102266796302390) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11879637157) (lf 1144046257217339420) (lf 11879637157) (lf 11879637157)) (node (lf 48933703852103) (lf 128656551444556) (lf 48933703852103) (lf 48933703852103)) (node (lf 17114783927) (lf 7305658332095684329492) (lf 17114783927) (lf 17114783927))) (node (node (lf 14161207443) (lf 1916939) (lf 14161207443) (lf 14161207443)) (node (lf 11745452199) (lf 102266661683252) (lf 11745452199) (lf 11745452199)) (node (lf 13893198023) (lf 1080990361923141728) (lf 13893198023) (lf 13893198023)) (node (lf 3490077) (lf 7453205266386399789082) (lf 3490077) (lf 3490077))) (node (node (lf 7969822190145161576596) (lf 7084369463003828371480) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 101717107957927) (lf 8855473083357955145782) (lf 101717107957927) (lf 101717107957927)) (node (lf 14698504347) (lf 14899675230) (lf 14698504347) (lf 14698504347)) (node (lf 3178833) (lf 7453376409769309945894) (lf 3178833) (lf 3178833)))) (node (node (node (lf 2483200005) (lf 10470088732) (lf 2483200005) (lf 2483200005)) (node (lf 864779649611399312) (lf 128655343976476) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 106115624206496) (lf 1144039662563393600) (lf 106115624206496) (lf 106115624206496)) (node (lf 1957999) (lf 7674512144379207122956) (lf 1957999) (lf 1957999))) (node (node (lf 81605370723245044590002182) (lf 1523719) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 828759099600830600) (lf 1026922981165400108) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 12175202411205714526218) (lf 15436824678) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 140204243271870) (lf 7305793440084505690132) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 810731505810817156) (lf 14630838368) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 11216124835161333678096) (lf 918833286473154612) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 62128917192777) (lf 118756383326216) (lf 62128917192777) (lf 62128917192777)) (node (lf 3244331) (lf 7674737332057157451802) (lf 3244331) (lf 3244331))) (node (node (lf 8043618172539877081226) (lf 900803494800850968) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 136901614297269) (lf 1080976073238118476) (lf 136901614297269) (lf 136901614297269)) (node (lf 140202699612367) (lf 828739306377019400) (lf 140202699612367) (lf 140202699612367)) (node (lf 3506533) (lf 891813893100847152) (lf 3506533) (lf 3506533)))) (node (node (node (lf 581639) (lf 918828891312324652) (lf 581639) (lf 581639)) (node (lf 55528894275589) (lf 9150485866255372320796) (lf 55528894275589) (lf 55528894275589)) (node (lf 8338874188302428700867) (lf 128656282927176) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 140203773485263) (lf 7674593209172499939340) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1187857) (lf 12886007872) (lf 1187857) (lf 1187857)) (node (lf 8633913990596238000266) (lf 918828888426643500) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 44535388921869) (lf 131956831289446) (lf 44535388921869) (lf 44535388921869)) (node (lf 3547567) (lf 7305631311597431685142) (lf 3547567) (lf 3547567))) (node (node (lf 711652314142883974) (lf 1080989262411497483) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 16174686353) (lf 1116991671688151092) (lf 16174686353) (lf 16174686353)) (node (lf 1080978823225868432) (lf 91269531746326) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 3522869) (lf 7969849211738563002400) (lf 3522869) (lf 3522869))) (node (node (lf 10537361549) (lf 136349643374616) (lf 10537361549) (lf 10537361549)) (node (lf 16711622809) (lf 125358956822628) (lf 16711622809) (lf 16711622809)) (node (lf 15369789635) (lf 6124994647185017716744) (lf 15369789635) (lf 15369789635)) (node (lf 3408249) (lf 936856486981271620) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 548875) (lf 774702707851493400) (lf 7969885260326791331908) (lf 548875)) (node (lf 10671579287) (lf 1117021360649863192) (lf 10671579287) (lf 10671579287)) (node (lf 140200686117051) (lf 109964048269376) (lf 140200686117051) (lf 140200686117051)) (node (lf 16577847527) (lf 7969759126551875895304) (lf 16577847527) (lf 16577847527))) (node (node (lf 106507) (lf 12080021515) (lf 106507) (lf 106507)) (node (lf 56628540203047) (lf 1117012564825276444) (lf 56628540203047) (lf 56628540203047)) (node (lf 98531217785703672605851654) (lf 15705145420) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 132507124760752) (lf 828744804740546580) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 14027202705) (lf 1106006) (lf 14027202705) (lf 14027202705)) (node (lf 3288719403) (lf 1080958476085887020) (lf 3288719403) (lf 3288719403)) (node (lf 6376005711) (lf 136354072559712) (lf 6376005711) (lf 6376005711)) (node (lf 3277079) (lf 7969849206241004863510) (lf 3277079) (lf 3277079))) (node (node (lf 101715631349911) (lf 8855139800492854706200) (lf 101715631349911) (lf 101715631349911)) (node (lf 101167217918116) (lf 12214599734) (lf 101167217918116) (lf 101167217918116)) (node (lf 66526963769369) (lf 118758396592166) (lf 66526963769369) (lf 66526963769369)) (node (lf 3342663) (lf 7969930278730879074340) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1335443) (lf 1080947482513244184) (lf 1335443) (lf 1335443)) (node (lf 87046201075363972785569808) (lf 981883685282676764) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 9371810785588483047582) (lf 119859653034048) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1876169) (lf 7969876220142187741192) (lf 1876169) (lf 1876169))) (node (node (lf 95118293049477) (lf 918834388602028086) (lf 95118293049477) (lf 95118293049477)) (node (lf 1450151) (lf 810742496698466348) (lf 1450151) (lf 1450151)) (node (lf 44535120437257) (lf 139653681872972) (lf 44535120437257) (lf 44535120437257)) (node (lf 25233924184) (lf 828759098391920660) (lf 25233924184) (lf 25233924184))) (node (node (lf 1220629) (lf 16643981323) (lf 1220629) (lf 1220629)) (node (lf 16040452263) (lf 1116994974249844788) (lf 16040452263) (lf 16040452263)) (node (lf 16040714439) (lf 1080992568731107428) (lf 16040714439) (lf 16040714439)) (node (lf 3277089) (lf 828755800259641370) (lf 3277089) (lf 3277089))) (node (node (lf 1269787) (lf 139650460221464) (lf 1269787) (lf 1269787)) (node (lf 100617327796375) (lf 119859653853248) (lf 100617327796375) (lf 100617327796375)) (node (lf 120410684874907) (lf 114362363281476) (lf 120410684874907) (lf 120410684874907)) (node (lf 3318163) (lf 8191327237512327004198) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11074084997) (lf 1026906483658555403) (lf 11074084997) (lf 11074084997)) (node (lf 12013838499) (lf 981890282352541724) (lf 12013838499) (lf 12013838499)) (node (lf 4765294659) (lf 918844280918343752) (lf 4765294659) (lf 4765294659)) (node (lf 13503521126143398363182) (lf 7969669056758351577100) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 1433745) (lf 14631256075) (lf 1433745) (lf 1433745)) (node (lf 1342097980609806346) (lf 7527136367765052981292) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 129206509478091) (lf 2080986) (lf 129206509478091) (lf 129206509478091)) (node (lf 3162371) (lf 8781532965983954173972) (lf 3162371) (lf 3162371))) (node (node (lf 47830433718291) (lf 15705260043) (lf 47830433718291) (lf 47830433718291)) (node (lf 132503030849709) (lf 12080300084) (lf 132503030849709) (lf 132503030849709)) (node (lf 101553901350691461298487312) (lf 90169349013516) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 3457325) (lf 7969732118148251156512) (lf 3457325) (lf 3457325))) (node (node (lf 15944730714125) (lf 112160387203096) (lf 15944730714125) (lf 15944730714125)) (node (lf 12416639129) (lf 1786042) (lf 12416639129) (lf 12416639129)) (node (lf 139652943790238) (lf 5903624711100845686792) (lf 139652943790238) (lf 139652943790238)) (node (lf 3162479) (lf 7305766433879904206896) (lf 3162479) (lf 3162479)))) (node (node (node (lf 1630343) (lf 94563771711499) (lf 1630343) (lf 1630343)) (node (lf 11611185315) (lf 8855355975473992138780) (lf 11611185315) (lf 11611185315)) (node (lf 55530505150469) (lf 1080983770759037000) (lf 55530505150469) (lf 55530505150469)) (node (lf 9372026984762366017742) (lf 828759097855049740) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 5435957261) (lf 13422878792) (lf 5435957261) (lf 5435957261)) (node (lf 26941055131661) (lf 11543429164) (lf 26941055131661) (lf 26941055131661)) (node (lf 1495239061920104460) (lf 16644915320) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 3260681) (lf 7305649325995941199894) (lf 3260681) (lf 3260681))) (node (node (lf 1253401) (lf 1080990363466727526) (lf 1253401) (lf 1253401)) (node (lf 12550840499) (lf 1117012566435889204) (lf 12550840499) (lf 12550840499)) (node (lf 52232775721031) (lf 114359276273686) (lf 52232775721031) (lf 52232775721031)) (node (lf 3162431) (lf 7969930276531855818784) (lf 3162431) (lf 3162431))) (node (node (lf 10537312397) (lf 1080947480969527320) (lf 10537312397) (lf 10537312397)) (node (lf 105015911211163) (lf 17047437498) (lf 105015911211163) (lf 105015911211163)) (node (lf 15504007331) (lf 7305586267904576503816) (lf 15504007331) (lf 15504007331)) (node (lf 3506553) (lf 936857586492899398) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 77978150488493595035746308) (lf 864774700399067160) (lf 8191291226307494019142) (lf 77978150488493595035746308)) (node (lf 14966579351) (lf 7527046286976412385308) (lf 14966579351) (lf 14966579351)) (node (lf 140200686117039) (lf 112163071557696) (lf 140200686117039) (lf 140200686117039)) (node (lf 15503777959) (lf 855785093397463048) (lf 15503777959) (lf 15503777959))) (node (node (lf 1155211) (lf 119858847449099) (lf 1155211) (lf 1155211)) (node (lf 10847144912193109417990) (lf 1116978477548699676) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 8486430125394151096454) (lf 112156629188684) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1859795) (lf 8191029990041315360788) (lf 1859795) (lf 1859795))) (node (node (lf 1812111379) (lf 1106016) (lf 1812111379) (lf 1812111379)) (node (lf 3154468903) (lf 1144050656337657900) (lf 3154468903) (lf 3154468903)) (node (lf 7449731147) (lf 139653279334500) (lf 7449731147) (lf 7449731147)) (node (lf 3522841) (lf 7453376400973216923670) (lf 3522841) (lf 3522841))) (node (node (lf 119307817394325) (lf 94568200896536) (lf 119307817394325) (lf 119307817394325)) (node (lf 101167217803412) (lf 17047142454) (lf 101167217803412) (lf 101167217803412)) (node (lf 14564262040) (lf 108863462883376) (lf 14564262040) (lf 14564262040)) (node (lf 3162443) (lf 891813892429758502) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1089541) (lf 774704900767711243) (lf 1089541) (lf 1089541)) (node (lf 88521223381137) (lf 981884784794320924) (lf 88521223381137) (lf 88521223381137)) (node (lf 175926223028272) (lf 1080983770222166080) (lf 175926223028272) (lf 175926223028272)) (node (lf 1117024664420122824) (lf 7969903241739952013320) (lf 1117024664420122824) (lf 1117024664420122824))) (node (node (lf 7526974222789667537028) (lf 100064618610742) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11879620745) (lf 100067101294636) (lf 11879620745) (lf 11879620745)) (node (lf 13490512069) (lf 786518) (lf 13490512069) (lf 13490512069)) (node (lf 16712130777) (lf 882806691967041556) (lf 16712130777) (lf 16712130777))) (node (node (lf 99516071190675) (lf 2080779) (lf 99516071190675) (lf 99516071190675)) (node (lf 62125695688749) (lf 9150449850652492824628) (lf 62125695688749) (lf 62125695688749)) (node (lf 53331750412365) (lf 139654621642872) (lf 53331750412365) (lf 53331750412365)) (node (lf 3162407) (lf 909828290133966874) (lf 3162407) (lf 3162407))) (node (node (lf 102814874558611) (lf 864774697781821464) (lf 102814874558611) (lf 102814874558611)) (node (lf 9076653869361651925158) (lf 13423296584) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1679517) (lf 130855172161606) (lf 1679517) (lf 1679517)) (node (lf 3473761) (lf 909828291207708714) (lf 3473761) (lf 3473761)))) (node (node (node (lf 13221601413) (lf 1116978478555529244) (lf 13221601413) (lf 13221601413)) (node (lf 15235113123) (lf 9150449837458353291292) (lf 15235113123) (lf 15235113123)) (node (lf 13624713411) (lf 14631370824) (lf 13624713411) (lf 13624713411)) (node (lf 132507192090831) (lf 7305604284502109274124) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1695883) (lf 15704998027) (lf 1695883) (lf 1695883)) (node (lf 129204227498147) (lf 7527172396562072010796) (lf 129204227498147) (lf 129204227498147)) (node (lf 120410416439491) (lf 16643981408) (lf 120410416439491) (lf 120410416439491)) (node (lf 3260675) (lf 8781541973183208931348) (lf 3260675) (lf 3260675))) (node (node (lf 47832447049751) (lf 126452897726560) (lf 47832447049751) (lf 47832447049751)) (node (lf 12953460909) (lf 126455917625396) (lf 12953460909) (lf 12953460909)) (node (lf 114912724066449) (lf 114358605185036) (lf 114912724066449) (lf 114912724066449)) (node (lf 3211569) (lf 828759099197227040) (lf 3211569) (lf 3211569))) (node (node (lf 1279039888305635340) (lf 9150503878454858579992) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 106115288703129) (lf 1917114) (lf 106115288703129) (lf 106115288703129)) (node (lf 53332689952801) (lf 7010429355525432049672) (lf 53332689952801) (lf 53332689952801)) (node (lf 3408241) (lf 7969885249331675054128) (lf 3408241) (lf 3408241)))) (node (node (node (lf 79791760533807327459983364) (lf 1026915279751708683) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 125905692565667) (lf 125354795368476) (lf 125905692565667) (lf 125905692565667)) (node (lf 125907840311429) (lf 1080973869248675912) (lf 125907840311429) (lf 125907840311429)) (node (lf 9372026984762097385646) (lf 855785093665898508) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 3288604689) (lf 1026930675263766600) (lf 3288604689) (lf 3288604689)) (node (lf 1351106279510458380) (lf 126455380754476) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 114912724082829) (lf 17047683192) (lf 114912724082829) (lf 114912724082829)) (node (lf 3244301) (lf 828755799991205910) (lf 3244301) (lf 3244301))) (node (node (lf 18143619768329) (lf 136355146424440) (lf 18143619768329) (lf 18143619768329)) (node (lf 12282388643) (lf 1144050656874528820) (lf 12282388643) (lf 12282388643)) (node (lf 1540282755513507910) (lf 118757591285786) (lf 1540282755513507910) (lf 1540282755513507910)) (node (lf 3350935) (lf 828755800930730020) (lf 3350935) (lf 3350935))) (node (node (lf 4228128799) (lf 1026940572009267224) (lf 4228128799) (lf 4228128799)) (node (lf 104466155389082) (lf 17047175264) (lf 104466155389082) (lf 104466155389082)) (node (lf 23891583044) (lf 828747002958528520) (lf 23891583044) (lf 23891583044)) (node (lf 3416479) (lf 936859785516154954) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1335429) (lf 10200743947) (lf 8781623070961850581072) (lf 1335429)) (node (lf 53330676293663) (lf 8412490002516081475612) (lf 53330676293663) (lf 53330676293663)) (node (lf 140200551866543) (lf 14631305280) (lf 140200551866543) (lf 140200551866543)) (node (lf 1892581) (lf 936849886690279432) (lf 1892581) (lf 1892581))) (node (node (lf 1155085) (lf 1080962874132037643) (lf 1155085) (lf 1155085)) (node (lf 12282355879) (lf 8855464061865049227292) (lf 12282355879) (lf 12282355879)) (node (lf 1646665) (lf 1080983771027472460) (lf 1646665) (lf 1646665)) (node (lf 17114800375) (lf 8191075026037589147668) (lf 17114800375) (lf 17114800375))) (node (node (lf 12013707411) (lf 15301640203) (lf 12013707411) (lf 12013707411)) (node (lf 7449600047) (lf 8855256909476329340980) (lf 7449600047) (lf 7449600047)) (node (lf 14027448523) (lf 139654084640880) (lf 14027448523) (lf 14027448523)) (node (lf 3293467) (lf 7969930271034297679894) (lf 3293467) (lf 3293467))) (node (node (lf 119309428072601) (lf 1144008873553002520) (lf 119309428072601) (lf 119309428072601)) (node (lf 170428463505446) (lf 128657491673142) (lf 170428463505446) (lf 170428463505446)) (node (lf 136354006106264) (lf 13289062470) (lf 136354006106264) (lf 136354006106264)) (node (lf 3293515) (lf 7305766428382346068006) (lf 3293515) (lf 3293515)))) (node (node (node (lf 4630585349) (lf 102265050595339) (lf 4630585349) (lf 4630585349)) (node (lf 725166411895472272) (lf 12483526684) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 106115691323553) (lf 1080969471202164800) (lf 106115691323553) (lf 106115691323553)) (node (lf 130857656139946) (lf 8781623031379431981064) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 139275) (lf 1116992772206690358) (lf 139275) (lf 139275)) (node (lf 1351817) (lf 12483657772) (lf 1351817) (lf 1351817)) (node (lf 14564335817) (lf 16643981398) (lf 14564335817) (lf 14564335817)) (node (lf 140204310388927) (lf 972878684514615316) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 99516339626117) (lf 131950455947350) (lf 99516339626117) (lf 99516339626117)) (node (lf 62125695672337) (lf 900818887963639860) (lf 62125695672337) (lf 62125695672337)) (node (lf 62127843418185) (lf 90169080578056) (lf 62127843418185) (lf 62127843418185)) (node (lf 3309863) (lf 1071957876719599642) (lf 3309863) (lf 3309863))) (node (node (lf 120409073868947) (lf 9150449835259330035736) (lf 120409073868947) (lf 120409073868947)) (node (lf 9076653868811560468630) (lf 112162668986444) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332690001951) (lf 122060286967896) (lf 53332690001951) (lf 53332690001951)) (node (lf 3375461) (lf 7674737340853250474026) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1105927) (lf 900814492534374444) (lf 1105927) (lf 1105927)) (node (lf 55528357404707) (lf 900805693153017884) (lf 55528357404707) (lf 55528357404707)) (node (lf 14161600707) (lf 131954818023496) (lf 14161600707) (lf 14161600707)) (node (lf 140203907735727) (lf 7969714092754625363980) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1433759) (lf 17047175175) (lf 1433759) (lf 1433759)) (node (lf 129205167022243) (lf 9150485875051465343020) (lf 129205167022243) (lf 129205167022243)) (node (lf 8043708269824413548682) (lf 131956697071716) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 3350935) (lf 828747003898052630) (lf 3350935) (lf 3350935))) (node (node (lf 84023517546408279781031942) (lf 136348770959456) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 132504104607917) (lf 17047126068) (lf 132504104607917) (lf 132504104607917)) (node (lf 941365585509941392) (lf 108861583835156) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3391797) (lf 882806692772347936) (lf 3391797) (lf 3391797))) (node (node (lf 88521223397517) (lf 125354526933016) (lf 88521223397517) (lf 88521223397517)) (node (lf 136901614280857) (lf 125356808634454) (lf 136901614280857) (lf 136901614280857)) (node (lf 1585320401457250336) (lf 7674512142180183867400) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3506545) (lf 972881985465417790) (lf 3506545) (lf 3506545)))) (node (node (node (lf 9731907717) (lf 1116987274648551468) (lf 9731907717) (lf 9731907717)) (node (lf 15369347237) (lf 136349911810076) (lf 15369347237) (lf 15369347237)) (node (lf 1026930679425286276) (lf 139653681840200) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 202317723713616) (lf 936849886958714892) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 10805715085) (lf 1117002667811340360) (lf 10805715085) (lf 10805715085)) (node (lf 97318390292621) (lf 17047060524) (lf 97318390292621) (lf 97318390292621)) (node (lf 14027432133) (lf 131948912312406) (lf 14027432133) (lf 14027432133)) (node (lf 3244303) (lf 882806692101259286) (lf 3244303) (lf 3244303))) (node (node (lf 48929945329673) (lf 1117024658312331376) (lf 48929945329673) (lf 48929945329673)) (node (lf 6863008549520194945170) (lf 105565330604086) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 53332287348809) (lf 114359947362336) (lf 53332287348809) (lf 53332287348809)) (node (lf 3506497) (lf 7305703376888051138596) (lf 3506497) (lf 3506497))) (node (node (lf 6375596059) (lf 1035911484024815640) (lf 6375596059) (lf 6375596059)) (node (lf 35738356211743) (lf 139653279072356) (lf 35738356211743) (lf 35738356211743)) (node (lf 15369543845) (lf 7969714090555602108424) (lf 15369543845) (lf 15369543845)) (node (lf 100064618266635) (lf 999917876880851032) (lf 100064618266635) (lf 100064618266635)))))) (node (node (node (node (node (lf 286725) (lf 9060483083) (lf 7969885257028256448574) (lf 286725)) (node (lf 10805829783) (lf 1053967667331629080) (lf 10805829783) (lf 10805829783)) (node (lf 106115691405495) (lf 1117024661466447984) (lf 106115691405495) (lf 106115691405495)) (node (lf 196819964190758) (lf 828753600028393480) (lf 196819964190758) (lf 196819964190758))) (node (node (lf 13490135177) (lf 900818890580885556) (lf 13490135177) (lf 13490135177)) (node (lf 125906229502117) (lf 1026940572277702684) (lf 125906229502117) (lf 125906229502117)) (node (lf 56630687899719) (lf 13690994764) (lf 56630687899719) (lf 56630687899719)) (node (lf 16175194289) (lf 7969930265536739541004) (lf 16175194289) (lf 16175194289))) (node (node (lf 14026940553) (lf 128656551280651) (lf 14026940553) (lf 14026940553)) (node (lf 96768634470540) (lf 1026940573351444524) (lf 96768634470540) (lf 96768634470540)) (node (lf 1695823) (lf 125358956118112) (lf 1695823) (lf 1695823)) (node (lf 3162391) (lf 999900282413105174) (lf 3162391) (lf 3162391))) (node (node (lf 101715094462613) (lf 85772107743256) (lf 101715094462613) (lf 101715094462613)) (node (lf 169328347742228) (lf 9150485880549023481910) (lf 169328347742228) (lf 169328347742228)) (node (lf 66526426882073) (lf 118758262374436) (lf 66526426882073) (lf 66526426882073)) (node (lf 3227975) (lf 7305766427282834440228) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1204363) (lf 1026904286984699928) (lf 1204363) (lf 1204363)) (node (lf 53330676293649) (lf 7527082315773431414812) (lf 53330676293649) (lf 53330676293649)) (node (lf 9371810785588751548590) (lf 131954281152576) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 16175112393) (lf 8191210127429340741640) (lf 16175112393) (lf 16175112393))) (node (node (lf 81000834017446539126980612) (lf 864791193073483830) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12416508069) (lf 1144050655263916060) (lf 12416508069) (lf 12416508069)) (node (lf 44535120453641) (lf 1117004865827766348) (lf 44535120453641) (lf 44535120453641)) (node (lf 16577781943) (lf 7969741118750436147220) (lf 16577781943) (lf 16577781943))) (node (node (lf 12013756563) (lf 16107233392) (lf 12013756563) (lf 12013756563)) (node (lf 12819226795) (lf 119859251150900) (lf 12819226795) (lf 12819226795)) (node (lf 14966972619) (lf 136355146301536) (lf 14966972619) (lf 14966972619)) (node (lf 3522845) (lf 828752501724708890) (lf 3522845) (lf 3522845))) (node (node (lf 7969822186296669536392) (lf 918836588766134296) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 105015777091735) (lf 1117021362663129142) (lf 105015777091735) (lf 105015777091735)) (node (lf 122610245066955) (lf 15973417070) (lf 122610245066955) (lf 122610245066955)) (node (lf 3342673) (lf 7674737338654227218470) (lf 3342673) (lf 3342673)))) (node (node (node (lf 4630814725) (lf 10469212171) (lf 4630814725) (lf 4630814725)) (node (lf 2617548835) (lf 1116994972639232028) (lf 2617548835) (lf 2617548835)) (node (lf 869299194036617376) (lf 9150666030031676768320) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 62129856897103) (lf 5682272791614206427148) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 1187979) (lf 1523847) (lf 1187979) (lf 1187979)) (node (lf 1400875) (lf 128655344107564) (lf 1400875) (lf 1400875)) (node (lf 1486229663507824650) (lf 1917146) (lf 1486229663507824650) (lf 1486229663507824650)) (node (lf 140204243140798) (lf 7453367392674450538516) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 810733704834072708) (lf 125358956118023) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 11216124835161333661712) (lf 8855355988668131672116) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 62127843385361) (lf 122054918258696) (lf 62127843385361) (lf 62127843385361)) (node (lf 3309867) (lf 7969885237237047148570) (lf 3309867) (lf 3309867))) (node (node (lf 1286173) (lf 1053952274168610840) (lf 1286173) (lf 1286173)) (node (lf 12953526455) (lf 1117004870257147980) (lf 12953526455) (lf 12953526455)) (node (lf 140202699612319) (lf 7969624018563054534664) (lf 140202699612319) (lf 140202699612319)) (node (lf 3539301) (lf 936849889374634032) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1122439) (lf 11543085063) (lf 1122439) (lf 1122439)) (node (lf 10773132750418740527108) (lf 112160655638556) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1613893) (lf 1080973869248593992) (lf 1613893) (lf 1613893)) (node (lf 140203773485231) (lf 8191102043237306908684) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1140957193) (lf 12885426187) (lf 1140957193) (lf 1140957193)) (node (lf 8633913991695749628042) (lf 1053954474534076460) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 42336231399437) (lf 136354877866086) (lf 42336231399437) (lf 42336231399437)) (node (lf 3178761) (lf 7969714098252183502870) (lf 3178761) (lf 3178761))) (node (node (lf 819738705199775878) (lf 1117018060974129252) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 132504104607889) (lf 119858847809588) (lf 132504104607889) (lf 132504104607889)) (node (lf 14698569923) (lf 12349259798) (lf 14698569923) (lf 14698569923)) (node (lf 3359031) (lf 7969876233336327274528) (lf 3359031) (lf 3359031))) (node (node (lf 88521223348365) (lf 17046896664) (lf 88521223348365) (lf 88521223348365)) (node (lf 9150449853405433594008) (lf 15705260218) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 15369789603) (lf 6493929528659879837704) (lf 15369789603) (lf 15369789603)) (node (lf 3424633) (lf 972885284000301124) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 286739) (lf 810731504870522904) (lf 7969930296323065118788) (lf 286739)) (node (lf 12819095707) (lf 9150666008041444212760) (lf 12819095707) (lf 12819095707)) (node (lf 106115691372719) (lf 900825484362317888) (lf 106115691372719) (lf 106115691372719)) (node (lf 16040911047) (lf 828759097586614280) (lf 16040911047) (lf 16040911047))) (node (node (lf 221195) (lf 98965106901044) (lf 221195) (lf 221195)) (node (lf 10846928735012479320070) (lf 1026906483659112476) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 98531217821735768159698950) (lf 131955086458956) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 2023651) (lf 7010438369321756573716) (lf 2023651) (lf 2023651))) (node (node (lf 7674638256168252833928) (lf 1138774) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 3288719399) (lf 1116987273641721900) (lf 3288719399) (lf 3288719399)) (node (lf 7449747535) (lf 128658163056740) (lf 7449747535) (lf 7449747535)) (node (lf 3293463) (lf 8191210135125922136086) (lf 3293463) (lf 3293463))) (node (node (lf 119307817394327) (lf 9150287705672744402968) (lf 119307817394327) (lf 119307817394327)) (node (lf 101167217918100) (lf 125356540198966) (lf 101167217918100) (lf 101167217918100)) (node (lf 66526426767385) (lf 12349423658) (lf 66526426767385) (lf 66526426767385)) (node (lf 3408201) (lf 7305703377987562766374) (lf 3408201) (lf 3408201)))) (node (node (node (lf 1597587) (lf 1080947480969019403) (lf 1597587) (lf 1597587)) (node (lf 88521357631641) (lf 8412526031313100505116) (lf 88521357631641) (lf 88521357631641)) (node (lf 9371806279240076607646) (lf 119859653115968) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 2040049) (lf 7674737322161552801800) (lf 2040049) (lf 2040049))) (node (node (lf 112711552835717) (lf 12214919222) (lf 112711552835717) (lf 112711552835717)) (node (lf 1515687) (lf 981883686356418604) (lf 1515687) (lf 1515687)) (node (lf 48933166948361) (lf 9150666036628746534988) (lf 48933166948361) (lf 48933166948361)) (node (lf 3080313) (lf 7231916391796985692180) (lf 3080313) (lf 3080313))) (node (node (lf 29139004465171) (lf 16644137080) (lf 29139004465171) (lf 29139004465171)) (node (lf 16040583343) (lf 7527136372163099492404) (lf 16040583343) (lf 16040583343)) (node (lf 16040845519) (lf 139653682069604) (lf 16040845519) (lf 16040845519)) (node (lf 3195173) (lf 828759098794573850) (lf 3195173) (lf 3195173))) (node (node (lf 10404098780955983101962) (lf 7527136356769936703512) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 105015642742935) (lf 128655746875456) (lf 105015642742935) (lf 105015642742935)) (node (lf 999919527894007962) (lf 118760409858116) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3342687) (lf 828759099868315690) (lf 3342687) (lf 3342687)))) (node (node (node (lf 13221568645) (lf 1035913685262712860) (lf 13221568645) (lf 13221568645)) (node (lf 15235063971) (lf 8412580074508629049372) (lf 15235063971) (lf 15235063971)) (node (lf 5033730115) (lf 981896882375196744) (lf 5033730115) (lf 5033730115)) (node (lf 1648378493358686254) (lf 6125012663782550487052) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 1695889) (lf 14631256203) (lf 1695889) (lf 1695889)) (node (lf 102816082665643) (lf 105564659515436) (lf 102816082665643) (lf 102816082665643)) (node (lf 120410282221763) (lf 15301640288) (lf 120410282221763) (lf 120410282221763)) (node (lf 3187075) (lf 7453376399873705295892) (lf 3187075) (lf 3187075))) (node (node (lf 30238650343447) (lf 131956026204272) (lf 30238650343447) (lf 30238650343447)) (node (lf 12953460911) (lf 14631206964) (lf 12953460911) (lf 12953460911)) (node (lf 114912858317001) (lf 96766418878476) (lf 114912858317001) (lf 114912858317001)) (node (lf 3506477) (lf 828753601639006240) (lf 3506477) (lf 3506477))) (node (node (lf 18143888187405) (lf 918817893310365720) (lf 18143888187405) (lf 18143888187405)) (node (lf 16711622839) (lf 1523808) (lf 16711622839) (lf 16711622839)) (node (lf 1144036915530023070) (lf 6124985639985762959368) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3285391) (lf 7305793455477668479024) (lf 3285391) (lf 3285391)))) (node (node (node (lf 40133852209157) (lf 119858311258156) (lf 40133852209157) (lf 40133852209157)) (node (lf 12148056227) (lf 9150503880653881835548) (lf 12148056227) (lf 12148056227)) (node (lf 112713432342723) (lf 1117012567778066504) (lf 112713432342723) (lf 112713432342723)) (node (lf 9372026984762366017710) (lf 7305703363693911605260) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 2214731785) (lf 109960223178824) (lf 2214731785) (lf 2214731785)) (node (lf 24741897609229) (lf 14631141420) (lf 24741897609229) (lf 24741897609229)) (node (lf 1495239061920055308) (lf 2081002) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 3293449) (lf 7969732112650693017622) (lf 3293449) (lf 3293449))) (node (node (lf 18143619768341) (lf 1117019160485757030) (lf 18143619768341) (lf 18143619768341)) (node (lf 12148170915) (lf 139652607934516) (lf 12148170915) (lf 12148170915)) (node (lf 52232775720983) (lf 118757322850326) (lf 52232775720983) (lf 52232775720983)) (node (lf 3244351) (lf 8781623044573571514400) (lf 3244351) (lf 3244351))) (node (node (lf 720662262378037388) (lf 1116976278525362200) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 102816351084699) (lf 125356808634464) (lf 102816351084699) (lf 102816351084699)) (node (lf 15772442819) (lf 7674521149379438624776) (lf 15772442819) (lf 15772442819)) (node (lf 3539321) (lf 972886383511928902) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 1106053) (lf 900803497418096664) (lf 8191327255104513048646) (lf 1106053)) (node (lf 14966841503) (lf 94568469331996) (lf 14966841503) (lf 14966841503)) (node (lf 140200686117023) (lf 8412634137495366893632) (lf 140200686117023) (lf 140200686117023)) (node (lf 131407143526567) (lf 882806691161735176) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1269899) (lf 98965375418420) (lf 1269899) (lf 1269899)) (node (lf 11745419427) (lf 139648446496796) (lf 11745419427) (lf 11745419427)) (node (lf 1035937878814244998) (lf 1117004865827684428) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1859763) (lf 828750302298767380) (lf 1859763) (lf 1859763))) (node (node (lf 1812127763) (lf 786443) (lf 1812127763) (lf 1812127763)) (node (lf 4228243499) (lf 819754093999734836) (lf 4228243499) (lf 4228243499)) (node (lf 6375989319) (lf 131957100593264) (lf 6375989319) (lf 6375989319)) (node (lf 3195163) (lf 7674737329858134196246) (lf 3195163) (lf 3195163))) (node (node (lf 119307280490633) (lf 774702704563159064) (lf 119307280490633) (lf 119307280490633)) (node (lf 1499191) (lf 1035927976699150390) (lf 1499191) (lf 1499191)) (node (lf 16644776088) (lf 114361021104176) (lf 16644776088) (lf 16644776088)) (node (lf 3195211) (lf 936849888703545382) (lf 3195211) (lf 3195211)))) (node (node (node (lf 872488965) (lf 810733703893778460) (lf 872488965) (lf 872488965)) (node (lf 106113677893785) (lf 819740900531290140) (lf 106113677893785) (lf 106113677893785)) (node (lf 175926223028256) (lf 1117012567241195584) (lf 175926223028256) (lf 175926223028256)) (node (lf 131407411962027) (lf 7969930263337716285448) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 7527046280383705464964) (lf 1026920779659116598) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1450149) (lf 981884785868062764) (lf 1450149) (lf 1450149)) (node (lf 14027399367) (lf 15301640278) (lf 14027399367) (lf 14027399367)) (node (lf 16711884985) (lf 891813891221798932) (lf 16711884985) (lf 16711884985))) (node (node (lf 99516339626131) (lf 14630838358) (lf 99516339626131) (lf 99516339626131)) (node (lf 62126769446959) (lf 109963242962996) (lf 62126769446959) (lf 62126769446959)) (node (lf 62127843434569) (lf 1144050660901060720) (lf 62127843434569) (lf 62127843434569)) (node (lf 3211559) (lf 936849887898239002) (lf 3211559) (lf 3211559))) (node (node (lf 120409073885339) (lf 8412580072309605793816) (lf 120409073885339) (lf 120409073885339)) (node (lf 9076653869361651925142) (lf 1080973874214862920) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14631403676) (lf 118760812511306) (lf 14631403676) (lf 14631403676)) (node (lf 3490145) (lf 936849888971980842) (lf 3490145) (lf 3490145)))) (node (node (node (lf 11074183301) (lf 139648446816284) (lf 11074183301) (lf 11074183301)) (node (lf 8338730055520019054755) (lf 1144019868937879580) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14161584323) (lf 13422559304) (lf 14161584323) (lf 14161584323)) (node (lf 132507192090799) (lf 828750301761896460) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1302663) (lf 131953878499339) (lf 1302663) (lf 1302663)) (node (lf 129205167038635) (lf 109962706092076) (lf 129205167038635) (lf 129205167038635)) (node (lf 129206509461699) (lf 2080864) (lf 129206509461699) (lf 129206509461699)) (node (lf 3293443) (lf 7674755343157132083220) (lf 3293443) (lf 3293443))) (node (node (lf 84022336846697872777953286) (lf 15704260619) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11879686289) (lf 15704948788) (lf 11879686289) (lf 11879686289)) (node (lf 132505178579089) (lf 118756651761676) (lf 132505178579089) (lf 132505178579089)) (node (lf 3244337) (lf 7305703374689027883040) (lf 3244337) (lf 3244337))) (node (node (lf 1279038238836817932) (lf 10201251864) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 136902151184565) (lf 16107651184) (lf 136902151184565) (lf 136902151184565)) (node (lf 53332287299617) (lf 7231790284410349322248) (lf 53332287299617) (lf 53332287299617)) (node (lf 3441009) (lf 7969930285327948841008) (lf 3441009) (lf 3441009)))) (node (node (node (lf 9740205138888510980100) (lf 128654403534859) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 125906229436579) (lf 126454307012636) (lf 125906229436579) (lf 125906229436579)) (node (lf 1026932878649893058) (lf 1117002666804510792) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 9372022478413690945710) (lf 882806691430170636) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 5436088337) (lf 1035937874518523976) (lf 5436088337) (lf 5436088337)) (node (lf 1351104630041640972) (lf 15704883244) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 13758980293) (lf 136354072559702) (lf 13758980293) (lf 13758980293)) (node (lf 3293453) (lf 828759098526138390) (lf 3293453) (lf 3293453))) (node (node (lf 48930482233367) (lf 136355146457208) (lf 48930482233367) (lf 48930482233367)) (node (lf 12282388627) (lf 12483739702) (lf 12282388627) (lf 12282388627)) (node (lf 1540282755513507862) (lf 96767761055776) (lf 1540282755513507862) (lf 1540282755513507862)) (node (lf 3408193) (lf 7305676355290286866468) (lf 3408193) (lf 3408193))) (node (node (lf 6375612447) (lf 1117012564556840984) (lf 6375612447) (lf 6375612447)) (node (lf 102816283967642) (lf 128658162794596) (lf 102816283967642) (lf 102816283967642)) (node (lf 23891583012) (lf 7969687068957837836296) (lf 23891583012) (lf 23891583012)) (node (lf 3383707) (lf 972888582535184458) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1597573) (lf 83571944112152) (lf 1597573) (lf 1597573)) (node (lf 35736342732825) (lf 8855211860285916020764) (lf 35736342732825) (lf 35736342732825)) (node (lf 140200551866527) (lf 12885688384) (lf 140200551866527) (lf 140200551866527)) (node (lf 1974503) (lf 972878683709308936) (lf 1974503) (lf 1974503))) (node (node (lf 42333143965709) (lf 1116991672695062580) (lf 42333143965709) (lf 42333143965709)) (node (lf 15503581351) (lf 1144039660147474460) (lf 15503581351) (lf 15503581351)) (node (lf 44535120453701) (lf 1117012568046501964) (lf 44535120453701) (lf 44535120453701)) (node (lf 16712130791) (lf 7305649324896429572116) (lf 16712130791) (lf 16712130791))) (node (node (lf 14161191059) (lf 15436144742) (lf 14161191059) (lf 14161191059)) (node (lf 11879702699) (lf 9150404814656219037748) (lf 11879702699) (lf 11879702699)) (node (lf 14027448519) (lf 139654621511800) (lf 14027448519) (lf 14027448519)) (node (lf 3326235) (lf 8191291199919214952470) (lf 3326235) (lf 3326235))) (node (node (lf 119309428007049) (lf 837768496938385432) (lf 119309428007049) (lf 119309428007049)) (node (lf 170428463505430) (lf 1117012566570106934) (lf 170428463505430) (lf 170428463505430)) (node (lf 14967070923) (lf 13557497930) (lf 14967070923) (lf 14967070923)) (node (lf 3342667) (lf 8191210143922015158310) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1409392645) (lf 864776894657298443) (lf 1409392645) (lf 1409392645)) (node (lf 864779649745649816) (lf 119859250954268) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 106115288670369) (lf 1116998268757999680) (lf 106115288670369) (lf 106115288670369)) (node (lf 130857655943338) (lf 7231790286609372577804) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 253963) (lf 139650190983175) (lf 253963) (lf 253963)) (node (lf 1515697) (lf 102266124812332) (lf 1515697) (lf 1515697)) (node (lf 14564270217) (lf 2080854) (lf 14564270217) (lf 14564270217)) (node (lf 140204310257855) (lf 1071957876316946452) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 6641530511650192507012) (lf 136348502523990) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 62126769446929) (lf 112162266251316) (lf 62126769446929) (lf 62126769446929)) (node (lf 62128917192781) (lf 12349145096) (lf 62128917192781) (lf 62128917192781)) (node (lf 3326247) (lf 7305793443383040573466) (lf 3326247) (lf 3326247))) (node (node (lf 6862900449933387776138) (lf 1144019868669444120) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 106115288719541) (lf 119860459159628) (lf 106115288719541) (lf 106115288719541)) (node (lf 1576312652513787934) (lf 130856380121176) (lf 1576312652513787934) (lf 1576312652513787934)) (node (lf 3391845) (lf 7969885246033140170794) (lf 3391845) (lf 3391845)))) (node (node (node (lf 73735) (lf 900814488306286603) (lf 73735) (lf 73735)) (node (lf 55528894275619) (lf 900805693824106524) (lf 55528894275619) (lf 55528894275619)) (node (lf 15235342531) (lf 136352864600136) (lf 15235342531) (lf 15235342531)) (node (lf 140203773485287) (lf 828752500785184780) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 1695903) (lf 17047175179) (lf 1695903) (lf 1695903)) (node (lf 6862972516324592599178) (lf 1144024268058198060) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8634058124478226456714) (lf 136354743648356) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 3449251) (lf 7305604289999667413014) (lf 3449251) (lf 3449251))) (node (node (lf 100615582834835) (lf 17046757472) (lf 100615582834835) (lf 100615582834835)) (node (lf 132503030833297) (lf 119858847727668) (lf 132503030833297) (lf 132503030833297)) (node (lf 8855378520966094717072) (lf 114359142055956) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 3424565) (lf 891813892027105312) (lf 3424565) (lf 3424565))) (node (node (lf 10805813403) (lf 126454038577176) (lf 10805813403) (lf 10805813403)) (node (lf 12953526425) (lf 131953878499414) (lf 12953526425) (lf 12953526425)) (node (lf 12986944728738332016672) (lf 7969660047360073564168) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3539313) (lf 1071961177267748926) (lf 3539313) (lf 3539313)))) (node (node (node (lf 10268778629) (lf 819754097288069172) (lf 10268778629) (lf 10268778629)) (node (lf 12148056197) (lf 17046929436) (lf 12148056197) (lf 12148056197)) (node (lf 1026932878448541828) (lf 9150666034429723279432) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 202317723713584) (lf 972878683977744396) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 11879456909) (lf 139651399606344) (lf 11879456909) (lf 11879456909)) (node (lf 95119232770189) (lf 94564443144236) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912724033677) (lf 136347495694422) (lf 114912724033677) (lf 114912724033677)) (node (lf 3260687) (lf 891813891356016662) (lf 3260687) (lf 3260687))) (node (node (lf 48930482233353) (lf 139654620831864) (lf 48930482233353) (lf 48930482233353)) (node (lf 1482805) (lf 981890284097372214) (lf 1482805) (lf 1482805)) (node (lf 66526963769431) (lf 118757993938976) (lf 66526963769431) (lf 66526963769431)) (node (lf 3522881) (lf 7969786163542802956324) (lf 3522881) (lf 3522881))) (node (node (lf 4228112407) (lf 128653061783576) (lf 4228112407) (lf 4228112407)) (node (lf 11732417495893667069982) (lf 1080990366889279590) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 125909249589412) (lf 8191075019440519381000) (lf 125909249589412) (lf 125909249589412)) (node (lf 112159246352395) (lf 1071975470918910040) (lf 112159246352395) (lf 112159246352395)))))) (node (node (node (node (node (lf 548869) (lf 17046757387) (lf 7969930293024530235454) (lf 548869)) (node (lf 12819112095) (lf 1144039659879039000) (lf 12819112095) (lf 12819112095)) (node (lf 106115691405487) (lf 139654084378736) (lf 106115691405487) (lf 106115691405487)) (node (lf 196819494158374) (lf 7305658325498614562824) (lf 196819494158374) (lf 196819494158374))) (node (node (lf 7379382255801213173892) (lf 918833289358835764) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 125905692565637) (lf 128657491460124) (lf 125905692565637) (lf 125905692565637)) (node (lf 56630687883331) (lf 125358016593996) (lf 56630687883331) (lf 56630687883331)) (node (lf 132507191877809) (lf 5903633724897170210836) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 11879587985) (lf 1080976069815566412) (lf 11879587985) (lf 11879587985)) (node (lf 95119165653132) (lf 1117012565899018284) (lf 95119165653132) (lf 95119165653132)) (node (lf 5436465227) (lf 15705260128) (lf 5436465227) (lf 5436465227)) (node (lf 3211543) (lf 1071957876451164182) (lf 3211543) (lf 3211543))) (node (node (lf 119307280507029) (lf 8412417942723020161048) (lf 119307280507029) (lf 119307280507029)) (node (lf 99517816152213) (lf 112162400469046) (lf 99517816152213) (lf 99517816152213)) (node (lf 66526963769417) (lf 12349390886) (lf 66526963769417) (lf 66526963769417)) (node (lf 3260743) (lf 7674737337554715590692) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1335435) (lf 1035911486239457304) (lf 1335435) (lf 1335435)) (node (lf 87045020344130017658339344) (lf 98966515908636) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 9371810785588751548574) (lf 136352327729216) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 1974501) (lf 7305793433487435923464) (lf 1974501) (lf 1974501))) (node (node (lf 95118293082253) (lf 900819985864507399) (lf 95118293082253) (lf 95118293082253)) (node (lf 11208532105) (lf 7527082324569524437036) (lf 11208532105) (lf 11208532105)) (node (lf 48933166964745) (lf 9150621000632472748108) (lf 48933166964745) (lf 48933166964745)) (node (lf 1144050661371723958) (lf 8781397857995132813332) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 14161240211) (lf 16107044875) (lf 14161240211) (lf 14161240211)) (node (lf 16040452267) (lf 102266661765172) (lf 16040452267) (lf 16040452267)) (node (lf 16040714443) (lf 17047568480) (lf 16040714443) (lf 16040714443)) (node (lf 3178785) (lf 7305649328194964455450) (lf 3178785) (lf 3178785))) (node (node (lf 7969822190145161576584) (lf 12483493912) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 135802505339063) (lf 918839889582719040) (lf 135802505339063) (lf 135802505339063)) (node (lf 122610245066907) (lf 118760007204926) (lf 122610245066907) (lf 122610245066907)) (node (lf 3359063) (lf 7969885243834116915238) (lf 3359063) (lf 3359063)))) (node (node (node (lf 9463472261) (lf 85770967367708) (lf 9463472261) (lf 9463472261)) (node (lf 2886000675) (lf 7379562406379015110684) (lf 2886000675) (lf 2886000675)) (node (lf 106115221553312) (lf 1144050657679835200) (lf 106115221553312) (lf 106115221553312)) (node (lf 62129856897071) (lf 828744804203675660) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1187975) (lf 1523723) (lf 1187975) (lf 1187975)) (node (lf 10994466657705893576714) (lf 1080966176693944364) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1486230763019452426) (lf 16107913328) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 140203706269886) (lf 7674728321559367811092) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 810733705035423876) (lf 125358956118027) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 11879702701) (lf 9150503893848021368884) (lf 11879702701) (lf 11879702701)) (node (lf 62128917192721) (lf 81373255860236) (lf 62128917192721) (lf 62128917192721)) (node (lf 3391789) (lf 7969930273233320935450) (lf 3391789) (lf 3391789))) (node (node (lf 18143888236565) (lf 9150485864056349065240) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115288719513) (lf 139651668459596) (lf 106115288719513) (lf 106115288719513)) (node (lf 139652943790286) (lf 8190984947447971807240) (lf 139652943790286) (lf 139652943790286)) (node (lf 3359079) (lf 972878686393663536) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1237127) (lf 11543830572) (lf 1237127) (lf 1237127)) (node (lf 10773348923200854310916) (lf 918820092333621276) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 55530505150531) (lf 1117002666804428872) (lf 55530505150531) (lf 55530505150531)) (node (lf 140203773452495) (lf 828755799320117260) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 2214731789) (lf 1116998269764829248) (lf 2214731789) (lf 2214731789)) (node (lf 1417261) (lf 9150503889449974857772) (lf 1417261) (lf 1417261)) (node (lf 44535388872717) (lf 17047535718) (lf 44535388872717) (lf 44535388872717)) (node (lf 3211529) (lf 8191075027137100775446) (lf 3211529) (lf 3211529))) (node (node (lf 819742003801809030) (lf 1117018061242564708) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 8855301943827497320592) (lf 1026940573888315444) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 14698569875) (lf 104463671476246) (lf 14698569875) (lf 14698569875)) (node (lf 3408183) (lf 7969885240535582031904) (lf 3408183) (lf 3408183))) (node (node (lf 10805813397) (lf 83569326866456) (lf 10805813397) (lf 10805813397)) (node (lf 105015911276715) (lf 131956026589296) (lf 105015911276715) (lf 105015911276715)) (node (lf 15772475619) (lf 828744803935240200) (lf 15772475619) (lf 15772475619)) (node (lf 3449251) (lf 1071964475802632260) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 548883) (lf 819738704125280280) (lf 8781623064364780814404) (lf 548883)) (node (lf 14966579355) (lf 1144046256948903960) (lf 14966579355) (lf 14966579355)) (node (lf 106115691372703) (lf 1053952276852965440) (lf 106115691372703) (lf 106115691372703)) (node (lf 16040911015) (lf 7305703361494888349704) (lf 16040911015) (lf 16040911015))) (node (node (lf 352267) (lf 119858847449095) (lf 352267) (lf 352267)) (node (lf 10847144907794593103878) (lf 128653330219036) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 113812943986883) (lf 136353133035596) (lf 113812943986883) (lf 113812943986883)) (node (lf 2023635) (lf 7305586274501646270484) (lf 2023635) (lf 2023635))) (node (node (lf 1204243) (lf 1785991) (lf 1204243) (lf 1204243)) (node (lf 4228259887) (lf 1144039661221216300) (lf 4228259887) (lf 4228259887)) (node (lf 5302214727) (lf 1080989269525135460) (lf 5302214727) (lf 5302214727)) (node (lf 3408153) (lf 7305793441184017317910) (lf 3408153) (lf 3408153))) (node (node (lf 88520954912905) (lf 1144000077459849240) (lf 88520954912905) (lf 88520954912905)) (node (lf 828761849185206420) (lf 15704965174) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 136903761928345) (lf 12349472816) (lf 136903761928345) (lf 136903761928345)) (node (lf 3457353) (lf 855785095410728998) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1597603) (lf 1116976279532273688) (lf 1597603) (lf 1597603)) (node (lf 106113677910173) (lf 9150395794262824747036) (lf 106113677910173) (lf 106113677910173)) (node (lf 1581121) (lf 1026940574693621824) (lf 1581121) (lf 1581121)) (node (lf 1974473) (lf 7969885227341442498568) (lf 1974473) (lf 1974473))) (node (node (lf 112711552966797) (lf 100064618528822) (lf 112711552966797) (lf 112711552966797)) (node (lf 1368201) (lf 9150395803058917769260) (lf 1368201) (lf 1368201)) (node (lf 48933703852041) (lf 1144050658485141580) (lf 48933703852041) (lf 48933703852041)) (node (lf 25233924184) (lf 7305703368091958116372) (lf 25233924184) (lf 25233924184))) (node (node (lf 29139004497941) (lf 2080775) (lf 29139004497941) (lf 29139004497941)) (node (lf 1450033) (lf 105565196386356) (lf 1450033) (lf 1450033)) (node (lf 1712209) (lf 1144046262049177700) (lf 1712209) (lf 1712209)) (node (lf 3227941) (lf 7305703371390492999706) (lf 3227941) (lf 3227941))) (node (node (lf 1270031589404983306) (lf 105563317338136) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 135802505322647) (lf 1116998273187381312) (lf 135802505322647) (lf 135802505322647)) (node (lf 1794253) (lf 114362497499206) (lf 1794253) (lf 1794253)) (node (lf 3408225) (lf 7305703380186586021930) (lf 3408225) (lf 3408225)))) (node (node (node (lf 10000375941) (lf 1080949681536499740) (lf 10000375941) (lf 10000375941)) (node (lf 11476983971) (lf 1053947876390469660) (lf 11476983971) (lf 11476983971)) (node (lf 5033746499) (lf 9150503904843137646664) (lf 5033746499) (lf 5033746499)) (node (lf 132507192090855) (lf 828747003226963980) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1302667) (lf 125356808634379) (lf 1302667) (lf 1302667)) (node (lf 129204361732267) (lf 981890283426283564) (lf 129204361732267) (lf 129204361732267)) (node (lf 129206375243971) (lf 1917024) (lf 129206375243971) (lf 129206375243971)) (node (lf 3195139) (lf 7674737328758622568468) (lf 3195139) (lf 3195139))) (node (node (lf 47832447000599) (lf 17047437447) (lf 47832447000599) (lf 47832447000599)) (node (lf 16174686383) (lf 12080382004) (lf 16174686383) (lf 16174686383)) (node (lf 132505178595533) (lf 12349177868) (lf 132505178595533) (lf 132505178595533)) (node (lf 3522861) (lf 7969741125347505913888) (lf 3522861) (lf 3522861))) (node (node (lf 10477894764999764770828) (lf 1053954473191899160) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 136901614297241) (lf 15302344804) (lf 136901614297241) (lf 136901614297241)) (node (lf 139652943691934) (lf 6493920521460625080328) (lf 139652943691934) (lf 139652943691934)) (node (lf 3309935) (lf 7969876242132420296752) (lf 3309935) (lf 3309935)))) (node (node (node (lf 40133852274697) (lf 119858310512651) (lf 40133852274697) (lf 40133852274697)) (node (lf 15369281699) (lf 14631010332) (lf 15369281699) (lf 15369281699)) (node (lf 125907840311491) (lf 139652608098376) (lf 125907840311491) (lf 125907840311491)) (node (lf 8855513644349823500462) (lf 7674638245168773726220) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 3288473609) (lf 119860190306376) (lf 3288473609) (lf 3288473609)) (node (lf 26941055082509) (lf 11543511084) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912724082885) (lf 136355548954736) (lf 114912724082885) (lf 114912724082885)) (node (lf 3326217) (lf 7305658333195195957270) (lf 3326217) (lf 3326217))) (node (node (lf 13745439023113) (lf 139653412872294) (lf 13745439023113) (lf 13745439023113)) (node (lf 12148170899) (lf 9150611980239078457396) (lf 12148170899) (lf 12148170899)) (node (lf 48934106488855) (lf 130851950936086) (lf 48934106488855) (lf 48934106488855)) (node (lf 3277119) (lf 828753601907441700) (lf 3277119) (lf 3277119))) (node (node (lf 2214846491) (lf 139648177979416) (lf 2214846491) (lf 2214846491)) (node (lf 104466155454634) (lf 15704997984) (lf 104466155454634) (lf 104466155454634)) (node (lf 15772442787) (lf 7969669054559328321544) (lf 15772442787) (lf 15772442787)) (node (lf 3187075) (lf 999907981276201030) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1138821) (lf 918817895927611416) (lf 8781623065464292442182) (lf 1138821)) (node (lf 1318945) (lf 981879287236100124) (lf 1318945) (lf 1318945)) (node (lf 105015911309471) (lf 8855355995265201438784) (lf 105015911309471) (lf 105015911309471)) (node (lf 135805726941383) (lf 891813890416492552) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1400971) (lf 1026919680147488820) (lf 1400971) (lf 1400971)) (node (lf 12282290339) (lf 8486529180390187106332) (lf 12282290339) (lf 12282290339)) (node (lf 1035941177416278150) (lf 1026940575498928204) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1728691) (lf 7305631310497920057364) (lf 1728691) (lf 1728691))) (node (node (lf 10134659219) (lf 1138784) (lf 10134659219) (lf 10134659219)) (node (lf 4228243495) (lf 981884786404933684) (lf 4228243495) (lf 4228243495)) (node (lf 7449731143) (lf 136355147104376) (lf 7449731143) (lf 7449731143)) (node (lf 3244315) (lf 7969885235038023893014) (lf 3244315) (lf 3244315))) (node (node (lf 119309428007061) (lf 774702705234247704) (lf 119309428007061) (lf 119309428007061)) (node (lf 34638307581975) (lf 119858982027318) (lf 34638307581975) (lf 34638307581975)) (node (lf 136354006106264) (lf 118759067680816) (lf 136354006106264) (lf 136354006106264)) (node (lf 3244363) (lf 972878685722574886) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1409359877) (lf 810733698323546123) (lf 1409359877) (lf 1409359877)) (node (lf 106113677893777) (lf 8855256896282189807644) (lf 106113677893777) (lf 106113677893777)) (node (lf 175926222913568) (lf 1026926274868412480) (lf 175926222913568) (lf 175926222913568)) (node (lf 131407411765419) (lf 8191291192222633558024) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 7527046286980976582794) (lf 1035927978913873974) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12416491657) (lf 1144014372453400620) (lf 12416491657) (lf 12416491657)) (node (lf 14564270277) (lf 1917014) (lf 14564270277) (lf 14564270277)) (node (lf 136905708208312) (lf 909828289731313684) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 99516339658901) (lf 9060483158) (lf 99516339658901) (lf 99516339658901)) (node (lf 35737416605713) (lf 900818887292551220) (lf 35737416605713) (lf 35737416605713)) (node (lf 62128917192783) (lf 82472499068936) (lf 62128917192783) (lf 62128917192783)) (node (lf 3227943) (lf 972878684917268506) (lf 3227943) (lf 3227943))) (node (node (lf 102815008776339) (lf 1053947876122034200) (lf 102815008776339) (lf 102815008776339)) (node (lf 9076626847213796245654) (lf 139651400024136) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1826911) (lf 122059347443786) (lf 1826911) (lf 1826911)) (node (lf 3514795) (lf 972878685991010346) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13221666949) (lf 810742494416699403) (lf 13221666949) (lf 13221666949)) (node (lf 1351717) (lf 7527172387765978988572) (lf 1351717) (lf 1351717)) (node (lf 15235326147) (lf 125357748158536) (lf 15235326147) (lf 15235326147)) (node (lf 140203907735783) (lf 7305631306099873546252) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1433735) (lf 136351925198968) (lf 1433735) (lf 1433735)) (node (lf 129204361715875) (lf 1053952275510788140) (lf 129204361715875) (lf 129204361715875)) (node (lf 129207314800843) (lf 126459138850916) (lf 129207314800843) (lf 129207314800843)) (node (lf 3318163) (lf 7969930269934786052116) (lf 3318163) (lf 3318163))) (node (node (lf 84023517438318590189256710) (lf 131948912312331) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 16174686381) (lf 131953475846196) (lf 16174686381) (lf 16174686381)) (node (lf 132505178546321) (lf 87970862596116) (lf 132505178546321) (lf 132505178546321)) (node (lf 3260721) (lf 7969786161343779700768) (lf 3260721) (lf 3260721))) (node (node (lf 1279039888305586188) (lf 14630977560) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 12416622745) (lf 16644522104) (lf 12416622745) (lf 12416622745)) (node (lf 1585320401457315920) (lf 7305577260705321746440) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3457393) (lf 8191327243009885143088) (lf 3457393) (lf 3457393)))) (node (node (node (lf 9740205143286557491204) (lf 1080958477629521964) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 12148121765) (lf 15704752156) (lf 12148121765) (lf 12148121765)) (node (lf 918844288368394372) (lf 1080992566852059208) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1974385) (lf 891813890684928012) (lf 1974385) (lf 1974385))) (node (node (lf 5436219409) (lf 128656283328584) (lf 5436219409) (lf 5436219409)) (node (lf 1351106279510409228) (lf 131952938975276) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 112713566560397) (lf 17047437398) (lf 112713566560397) (lf 112713566560397)) (node (lf 3162383) (lf 7305703369191469744150) (lf 3162383) (lf 3162383))) (node (node (lf 48929945346057) (lf 17047568395) (lf 48929945346057) (lf 48929945346057)) (node (lf 12550824099) (lf 1116994974384062518) (lf 12550824099) (lf 12550824099)) (node (lf 1540279456911376406) (lf 12349341728) (lf 1540279456911376406) (lf 1540279456911376406)) (node (lf 3440961) (lf 7969759141945038684196) (lf 3440961) (lf 3440961))) (node (node (lf 2080595991) (lf 139652607705112) (lf 2080595991) (lf 2080595991)) (node (lf 1564735) (lf 1080989267377651812) (lf 1564735) (lf 1564735)) (node (lf 195719848296484) (lf 828750301493461000) (lf 195719848296484) (lf 195719848296484)) (node (lf 83571943604235) (lf 972891881070067792) (lf 83571943604235) (lf 83571943604235))))) (node (node (node (node (lf 1204359) (lf 119856969080856) (lf 1204359) (lf 1204359)) (node (lf 53328528777241) (lf 9150359765465805717532) (lf 53328528777241) (lf 53328528777241)) (node (lf 140200551833775) (lf 125357211287616) (lf 140200551833775) (lf 140200551833775)) (node (lf 2040039) (lf 999900281473581064) (lf 2040039) (lf 2040039))) (node (node (lf 42334217805837) (lf 139650057429044) (lf 42334217805837) (lf 42334217805837)) (node (lf 15503646887) (lf 1080992563899269148) (lf 15503646887) (lf 15503646887)) (node (lf 48933166964805) (lf 139652608131148) (lf 48933166964805) (lf 48933166964805)) (node (lf 16712130743) (lf 828753600833699860) (lf 16712130743) (lf 16712130743))) (node (node (lf 10403111059) (lf 1916935) (lf 10403111059) (lf 10403111059)) (node (lf 12819243183) (lf 918836590645182516) (lf 12819243183) (lf 12819243183)) (node (lf 14966989007) (lf 128658162090080) (lf 14966989007) (lf 14966989007)) (node (lf 3391773) (lf 8781623039076013375510) (lf 3391773) (lf 3391773))) (node (node (lf 6789122479188201341064) (lf 98966247473176) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 170427993604118) (lf 1035927976699232310) (lf 170427993604118) (lf 170427993604118)) (node (lf 14967070875) (lf 13960151120) (lf 14967070875) (lf 14967070875)) (node (lf 3391821) (lf 7305793449980110340134) (lf 3391821) (lf 3391821)))) (node (node (node (lf 2483134469) (lf 900805696441352220) (lf 2483134469) (lf 2483134469)) (node (lf 864779649745649808) (lf 102265051152412) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 106115624272048) (lf 139650862415936) (lf 106115624272048) (lf 106115624272048)) (node (lf 129207784521898) (lf 7305577262904345001996) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 385035) (lf 105565599621184) (lf 385035) (lf 385035)) (node (lf 1450121) (lf 119859251085356) (lf 1450121) (lf 1450121)) (node (lf 7969930299079227113608) (lf 1785952) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 140203773386943) (lf 7305766418486741418004) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 702645114753925252) (lf 17046757462) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 11215908654132681342992) (lf 918833285802065972) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 53331750395921) (lf 108860778528776) (lf 53331750395921) (lf 53331750395921)) (node (lf 3162411) (lf 7969876230037792391194) (lf 3162411) (lf 3162411))) (node (node (lf 8043492070650799079562) (lf 109961363914776) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12416639157) (lf 112162669068364) (lf 12416639157) (lf 12416639157)) (node (lf 12913153249393488019486) (lf 5460866824533992112136) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3424613) (lf 8191327239711350259754) (lf 3424613) (lf 3424613)))) (node (node (node (lf 188423) (lf 918828891043889196) (lf 188423) (lf 188423)) (node (lf 55528894341157) (lf 1053952274437046300) (lf 55528894341157) (lf 55528894341157)) (node (lf 14161633475) (lf 17047289928) (lf 14161633475) (lf 14161633475)) (node (lf 131407411994831) (lf 7969732107153134878732) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1695919) (lf 17047175307) (lf 1695919) (lf 1695919)) (node (lf 8633859947400709554314) (lf 112161729380396) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1679437) (lf 17047519332) (lf 1679437) (lf 1679437)) (node (lf 3482023) (lf 6493974572352735019030) (lf 3482023) (lf 3482023))) (node (node (lf 100615985504407) (lf 1035953267681312868) (lf 100615985504407) (lf 100615985504407)) (node (lf 12953460881) (lf 98962489655348) (lf 12953460881) (lf 12953460881)) (node (lf 1080978823360118928) (lf 118757188632596) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 3473717) (lf 972878685319921696) (lf 3473717) (lf 3473717))) (node (node (lf 86322065875085) (lf 15704719384) (lf 86322065875085) (lf 86322065875085)) (node (lf 16711688377) (lf 136351925076054) (lf 16711688377) (lf 16711688377)) (node (lf 1585320401054597152) (lf 8191020976244990836744) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3252619) (lf 891820490707484740) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13490004101) (lf 102266662084660) (lf 13490004101) (lf 13490004101)) (node (lf 15369412773) (lf 1080949679992782876) (lf 15369412773) (lf 15369412773)) (node (lf 1026932878649892996) (lf 1144046260170129480) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1657386792661942320) (lf 7969876222341210996748) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 14026940557) (lf 13691314252) (lf 14026940557) (lf 14026940557)) (node (lf 97318390243469) (lf 1116987273641639980) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027432077) (lf 1117018059967332438) (lf 14027432077) (lf 14027432077)) (node (lf 3293455) (lf 909828289865531414) (lf 3293455) (lf 3293455))) (node (node (lf 10330573015638421454868) (lf 6346382606463792283672) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 20669964324) (lf 109963377180726) (lf 20669964324) (lf 20669964324)) (node (lf 53332287348761) (lf 12349374500) (lf 53332287348761) (lf 53332287348761)) (node (lf 3547567) (lf 855785095276511268) (lf 3547567) (lf 3547567))) (node (node (lf 6375596055) (lf 1080947480969609240) (lf 6375596055) (lf 6375596055)) (node (lf 1432179870104207390) (lf 131957100331120) (lf 1432179870104207390) (lf 1432179870104207390)) (node (lf 1892455) (lf 828752500516749320) (lf 1892455) (lf 1892455)) (node (lf 1105931) (lf 7305793463174249873470) (lf 1105931) (lf 1105931)))))) (node (node (node (node (node (lf 155659) (lf 702645113813434392) (lf 7674737355146901635140) (lf 155659)) (node (lf 14966595743) (lf 1080992563630833688) (lf 14966595743) (lf 14966595743)) (node (lf 106115691405471) (lf 139654621249656) (lf 106115691405471) (lf 106115691405471)) (node (lf 16040911075) (lf 7969741112153366380552) (lf 16040911075) (lf 16040911075))) (node (node (lf 1138699) (lf 12080701492) (lf 1138699) (lf 1138699)) (node (lf 8412526040113556504708) (lf 1080983767806246940) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 98530627489893313900199942) (lf 126457528238156) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16174948529) (lf 6124994653782087483412) (lf 16174948529) (lf 16174948529))) (node (node (lf 14027071633) (lf 1117004867103031372) (lf 14027071633) (lf 14027071633)) (node (lf 96768634421388) (lf 1026915279752134700) (lf 96768634421388) (lf 96768634421388)) (node (lf 5436465223) (lf 131956025983072) (lf 5436465223) (lf 5436465223)) (node (lf 3227927) (lf 7305766419586253045782) (lf 3227927) (lf 3227927))) (node (node (lf 88520954929289) (lf 1053928084912439320) (lf 88520954929289) (lf 88520954929289)) (node (lf 101716973625493) (lf 9150503894947532996662) (lf 101716973625493) (lf 101716973625493)) (node (lf 53332287234073) (lf 108862791794726) (lf 53332287234073) (lf 53332287234073)) (node (lf 3293511) (lf 7969885242734605287460) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1597579) (lf 128653062103064) (lf 1597579) (lf 1597579)) (node (lf 87046200935750735069642768) (lf 810733700605444124) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 9371810785588751483038) (lf 17047224384) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 2040037) (lf 7674728314962298044424) (lf 2040037) (lf 2040037))) (node (node (lf 112711552868493) (lf 900819990092513334) (lf 112711552868493) (lf 112711552868493)) (node (lf 1368229) (lf 98967589650476) (lf 1368229) (lf 1368229)) (node (lf 48933703852101) (lf 1117021364139524172) (lf 48933703852101) (lf 48933703852101)) (node (lf 2039929) (lf 828755799856988180) (lf 2039929) (lf 2039929))) (node (node (lf 7748434236364146507923) (lf 16644104312) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12819226791) (lf 1026922981702271028) (lf 12819226791) (lf 12819226791)) (node (lf 14966972615) (lf 1117024657037197408) (lf 14966972615) (lf 14966972615)) (node (lf 3244321) (lf 7305658335394219212826) (lf 3244321) (lf 3244321))) (node (node (lf 7969822190145161560200) (lf 1116994972370796568) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 105015642841239) (lf 12886425664) (lf 105015642841239) (lf 105015642841239)) (node (lf 122610245001371) (lf 108864805060676) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293535) (lf 7969930279830390702118) (lf 3293535) (lf 3293535)))) (node (node (node (lf 10000343173) (lf 1026906483658555399) (lf 10000343173) (lf 10000343173)) (node (lf 11476967587) (lf 105563585773596) (lf 11476967587) (lf 11476967587)) (node (lf 1597507) (lf 112163608428616) (lf 1597507) (lf 1597507)) (node (lf 13503521126143398363182) (lf 7305586270103599759372) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 1302673) (lf 1523851) (lf 1302673) (lf 1302673)) (node (lf 10994466657705893576714) (lf 1116994973712973868) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 113813212455107) (lf 16644784248) (lf 113813212455107) (lf 113813212455107)) (node (lf 1148553160883421374) (lf 7969876226739257507860) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 1237015) (lf 126458468032614) (lf 1237015) (lf 1237015)) (node (lf 106114751783085) (lf 1144026467618357300) (lf 106114751783085) (lf 106114751783085)) (node (lf 101553310987325458780586000) (lf 87970325725196) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3440941) (lf 828752502127362080) (lf 3440941) (lf 3440941))) (node (node (lf 18143888236557) (lf 1144024266716020760) (lf 18143888236557) (lf 18143888236557)) (node (lf 136902151184567) (lf 1523798) (lf 136902151184567) (lf 136902151184567)) (node (lf 122610177917086) (lf 5534689829625983565832) (lf 122610177917086) (lf 122610177917086)) (node (lf 3457383) (lf 999900284157935664) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1368199) (lf 11543085067) (lf 1368199) (lf 1368199)) (node (lf 10773348927598900822020) (lf 1053954473460334620) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 55530505183301) (lf 128657491820616) (lf 55530505183301) (lf 55530505183301)) (node (lf 140203773452463) (lf 7969759128750899150860) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 3288473613) (lf 139650862735424) (lf 3288473613) (lf 3288473613)) (node (lf 26941055131685) (lf 1144026467081486380) (lf 26941055131685) (lf 26941055131685)) (node (lf 1495239061920104516) (lf 16108044400) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 3227913) (lf 828752501456273430) (lf 3227913) (lf 3227913))) (node (node (lf 819742003734659206) (lf 139653278367755) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12282405043) (lf 1080983769416859700) (lf 12282405043) (lf 12282405043)) (node (lf 119860928987282) (lf 107762206408726) (lf 119860928987282) (lf 119860928987282)) (node (lf 3522871) (lf 8191246169420499304480) (lf 3522871) (lf 3522871))) (node (node (lf 10805813389) (lf 1026904284635775000) (lf 10805813389) (lf 10805813389)) (node (lf 105015911276699) (lf 136354073100408) (lf 105015911276699) (lf 105015911276699)) (node (lf 15504007363) (lf 7010438362724686807048) (lf 15504007363) (lf 15504007363)) (node (lf 3473785) (lf 909835988728627270) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 548899) (lf 102264783036440) (lf 7969930297422576746566) (lf 548899)) (node (lf 12819095703) (lf 7379472334386467536924) (lf 12819095703) (lf 12819095703)) (node (lf 140200686117047) (lf 8855337980866691924032) (lf 140200686117047) (lf 140200686117047)) (node (lf 16577781959) (lf 7969786148149640167432) (lf 16577781959) (lf 16577781959))) (node (node (lf 614411) (lf 119858848129076) (lf 614411) (lf 614411)) (node (lf 10847144912192639614982) (lf 1080949679992864796) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 927851487757353094) (lf 17047322700) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 2023603) (lf 7969669061156398088212) (lf 2023603) (lf 2023603))) (node (node (lf 1543675923) (lf 1785867) (lf 1543675923) (lf 1543675923)) (node (lf 7449485359) (lf 9150666019036560490540) (lf 7449485359) (lf 7449485359)) (node (lf 6375989323) (lf 1117018066544164964) (lf 6375989323) (lf 6375989323)) (node (lf 3490073) (lf 7969876227838769135638) (lf 3490073) (lf 3490073))) (node (node (lf 101715631349909) (lf 7084324427007554584600) (lf 101715631349909) (lf 101715631349909)) (node (lf 99517749035156) (lf 131953610063926) (lf 99517749035156) (lf 99517749035156)) (node (lf 16644776136) (lf 107763951239216) (lf 16644776136) (lf 16644776136)) (node (lf 3490121) (lf 882806693175001126) (lf 3490121) (lf 3490121)))) (node (node (node (lf 7158066364012550996100) (lf 139648178380824) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 106113677910169) (lf 100066027552796) (lf 106113677910169) (lf 106113677910169)) (node (lf 35738356162593) (lf 128657491755072) (lf 35738356162593) (lf 35738356162593)) (node (lf 2040009) (lf 8191246156226359771144) (lf 2040009) (lf 2040009))) (node (node (lf 6346382602072256233604) (lf 119858982346806) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12416589989) (lf 7084369473998944649260) (lf 12416589989) (lf 12416589989)) (node (lf 12101460473106039095364) (lf 1785942) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 25233924184) (lf 7969786154746709934100) (lf 25233924184) (lf 25233924184))) (node (node (lf 10182728842672787832836) (lf 2080903) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 35737416622125) (lf 981890283963154484) (lf 35737416622125) (lf 35737416622125)) (node (lf 44535523156041) (lf 139654084771952) (lf 44535523156041) (lf 44535523156041)) (node (lf 3309861) (lf 891813891624452122) (lf 3309861) (lf 3309861))) (node (node (lf 102815008792731) (lf 981890282084106264) (lf 102815008792731) (lf 102815008792731)) (node (lf 7010591510958326464662) (lf 918844287629230152) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1794205) (lf 118760544075846) (lf 1794205) (lf 1794205)) (node (lf 3440993) (lf 7969786166841337839658) (lf 3440993) (lf 3440993)))) (node (node (node (lf 11074117765) (lf 1080949679992307723) (lf 11074117765) (lf 11074117765)) (node (lf 12013887651) (lf 8855301932278463594524) (lf 12013887651) (lf 12013887651)) (node (lf 13356277955) (lf 13422477384) (lf 13356277955) (lf 13356277955)) (node (lf 140203907735787) (lf 7010456379322219577356) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1433739) (lf 15704997899) (lf 1433739) (lf 1433739)) (node (lf 102815948431523) (lf 8855301941074556616748) (lf 102815948431523) (lf 102815948431523)) (node (lf 129207314784459) (lf 16107044960) (lf 129207314784459) (lf 129207314784459)) (node (lf 3227907) (lf 7969885233938512265236) (lf 3227907) (lf 3227907))) (node (node (lf 47832446984211) (lf 125353386082400) (lf 47832446984211) (lf 47832446984211)) (node (lf 132504104607919) (lf 125356405981236) (lf 132504104607919) (lf 132504104607919)) (node (lf 132505178595529) (lf 108861046964236) (lf 132505178595529) (lf 132505178595529)) (node (lf 3178801) (lf 8191102054232423186464) (lf 3178801) (lf 3178801))) (node (node (lf 1279039888305635348) (lf 8855355973274968883224) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 12953526453) (lf 15436562534) (lf 12953526453) (lf 12953526453)) (node (lf 53332690018337) (lf 828743704423596040) (lf 53332690018337) (lf 53332690018337)) (node (lf 3342703) (lf 7674737344151785357360) (lf 3342703) (lf 3342703)))) (node (node (node (lf 9739988966106397196292) (lf 94564442800139) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 99517413499043) (lf 10469769244) (lf 99517413499043) (lf 99517413499043)) (node (lf 125907840344261) (lf 128656283009096) (lf 125907840344261) (lf 125907840344261)) (node (lf 9372026984762365821102) (lf 7969786150348663422988) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 5435957257) (lf 109960223260744) (lf 5435957257) (lf 5435957257)) (node (lf 1351106279510458404) (lf 125355869110316) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14027432139) (lf 17047617648) (lf 14027432139) (lf 14027432139)) (node (lf 3195149) (lf 7969741119849947774998) (lf 3195149) (lf 3195149))) (node (node (lf 48929945346069) (lf 131957099724811) (lf 48929945346069) (lf 48929945346069)) (node (lf 12550856883) (lf 1144039661758087220) (lf 12550856883) (lf 12550856883)) (node (lf 52232641372183) (lf 12349292570) (lf 52232641372183) (lf 52232641372183)) (node (lf 3309887) (lf 7305658340891777351716) (lf 3309887) (lf 3309887))) (node (node (lf 2214846487) (lf 119856968761368) (lf 2214846487) (lf 2214846487)) (node (lf 104466155454618) (lf 131953878499424) (lf 104466155454618) (lf 104466155454618)) (node (lf 1876069) (lf 8191029983444245594120) (lf 1876069) (lf 1876069)) (node (lf 3219847) (lf 1071965575314260038) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1204357) (lf 10201653272) (lf 8191327260602071187536) (lf 1204357)) (node (lf 53328528793629) (lf 774704904257503260) (lf 53328528793629) (lf 53328528793629)) (node (lf 140200551866551) (lf 12885606464) (lf 140200551866551) (lf 140200551866551)) (node (lf 9076870067985174806694) (lf 909828288926007304) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1663115) (lf 1026919677798285323) (lf 1663115) (lf 1663115)) (node (lf 15503515811) (lf 1053967667600064540) (lf 15503515811) (lf 15503515811)) (node (lf 1035941177349128326) (lf 128657491853388) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 135255098540210) (lf 7969714097152671875092) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 10403094675) (lf 15301927012) (lf 10403094675) (lf 10403094675)) (node (lf 7449468967) (lf 819754094670823476) (lf 7449468967) (lf 7449468967)) (node (lf 7449862223) (lf 1117024663613931632) (lf 7449862223) (lf 7449862223)) (node (lf 3277083) (lf 8191246163922941165590) (lf 3277083) (lf 3277083))) (node (node (lf 119307817394313) (lf 9150359763266782461976) (lf 119307817394313) (lf 119307817394313)) (node (lf 1396149973036613654) (lf 1026940574022533174) (lf 1396149973036613654) (lf 1396149973036613654)) (node (lf 136354006106264) (lf 13154844740) (lf 136354006106264) (lf 136354006106264)) (node (lf 3260747) (lf 999900283486847014) (lf 3260747) (lf 3260747)))) (node (node (node (lf 2483101701) (lf 819740903148535836) (lf 2483101701) (lf 2483101701)) (node (lf 106113677861009) (lf 918836589034569756) (lf 106113677861009) (lf 106113677861009)) (node (lf 106115691389089) (lf 128655746138176) (lf 106115691389089) (lf 106115691389089)) (node (lf 130857656139978) (lf 8191327221019652587528) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 7527046286980775231620) (lf 1080963975187660854) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1515685) (lf 918836590108311596) (lf 1515685) (lf 1515685)) (node (lf 13490495625) (lf 16107044950) (lf 13490495625) (lf 13490495625)) (node (lf 140204310388959) (lf 936849887495585812) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 99516071190661) (lf 126452897726550) (lf 99516071190661) (lf 99516071190661)) (node (lf 62126769446957) (lf 981894682009731124) (lf 62126769446957) (lf 62126769446957)) (node (lf 53331750395977) (lf 87970057289736) (lf 53331750395977) (lf 53331750395977)) (node (lf 3260711) (lf 999900282681540634) (lf 3260711) (lf 3260711))) (node (node (lf 120409073901723) (lf 8855301930079440338968) (lf 120409073901723) (lf 120409073901723)) (node (lf 9076653869361651826838) (lf 13691732044) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332690001999) (lf 118761215164496) (lf 53332690001999) (lf 53332690001999)) (node (lf 3539297) (lf 1071957877793341482) (lf 3539297) (lf 3539297)))) (node (node (node (lf 13221798021) (lf 102266124468235) (lf 13221798021) (lf 13221798021)) (node (lf 29140078338083) (lf 109961632350236) (lf 29140078338083) (lf 29140078338083)) (node (lf 13624729795) (lf 15705112648) (lf 13624729795) (lf 13624729795)) (node (lf 140203907735759) (lf 7674566187574735667212) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1695879) (lf 136351925231736) (lf 1695879) (lf 1695879)) (node (lf 129205167055019) (lf 8855337969871575646252) (lf 129205167055019) (lf 129205167055019)) (node (lf 129207314768067) (lf 15705342052) (lf 129207314768067) (lf 129207314768067)) (node (lf 3326211) (lf 8781623037976501747732) (lf 3326211) (lf 3326211))) (node (node (lf 84023517546408279848181766) (lf 136348502524000) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 106114751766673) (lf 136351522422836) (lf 106114751766673) (lf 106114751766673)) (node (lf 1080978823360118984) (lf 12349243412) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 3309873) (lf 8191147090228696973344) (lf 3309873) (lf 3309873))) (node (node (lf 88521223397525) (lf 10201333784) (lf 88521223397525) (lf 88521223397525)) (node (lf 16711622837) (lf 2080954) (lf 16711622837) (lf 16711622837)) (node (lf 1585320401457315872) (lf 7453151213295266594824) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3482023) (lf 891817192172601406) (lf 3482023) (lf 3482023)))) (node (node (node (lf 9740205143287027277830) (lf 1080958476085461003) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 11611185285) (lf 131951865233436) (lf 11611185285) (lf 11611185285)) (node (lf 8412634141899923931268) (lf 1117021363871088712) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 62129856716849) (lf 909828289194442764) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 9731940489) (lf 1080973870792310856) (lf 9731940489) (lf 9731940489)) (node (lf 97318390292645) (lf 136350985551916) (lf 97318390292645) (lf 97318390292645)) (node (lf 13758980237) (lf 15704260694) (lf 13758980237) (lf 13758980237)) (node (lf 3211535) (lf 7969786155846221561878) (lf 3211535) (lf 3211535))) (node (node (lf 18143619751945) (lf 1117024658043895920) (lf 18143619751945) (lf 18143619751945)) (node (lf 12550824083) (lf 7379562420672666271798) (lf 12550824083) (lf 12550824083)) (node (lf 1777753) (lf 108862389141536) (lf 1777753) (lf 1777753)) (node (lf 3473729) (lf 828759099465662500) (lf 3473729) (lf 3473729))) (node (node (lf 4228112411) (lf 1026904284635856920) (lf 4228112411) (lf 4228112411)) (node (lf 35738356211759) (lf 1117018064396681316) (lf 35738356211759) (lf 35738356211759)) (node (lf 15369789637) (lf 7305631303900850290696) (lf 15369789637) (lf 15369789637)) (node (lf 85770966892555) (lf 1071971072872398928) (lf 85770966892555) (lf 85770966892555))))) (node (node (node (node (lf 1335431) (lf 83571944194072) (lf 1335431) (lf 1335431)) (node (lf 53330676293661) (lf 1144008873821437980) (lf 53330676293661) (lf 53330676293661)) (node (lf 140200551833759) (lf 126456722931776) (lf 140200551833759) (lf 140200551833759)) (node (lf 1892553) (lf 1071957875511640072) (lf 1892553) (lf 1892553))) (node (node (lf 80999653353768227677749252) (lf 139650056749067) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8486322024707295297670) (lf 9150666010240467468316) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 40136939708425) (lf 1026932871938179148) (lf 40136939708425) (lf 40136939708425)) (node (lf 17114783975) (lf 7231871355800711905300) (lf 17114783975) (lf 17114783975))) (node (node (lf 12013723795) (lf 1917063) (lf 12013723795) (lf 12013723795)) (node (lf 16040468655) (lf 12483723316) (lf 16040468655) (lf 16040468655)) (node (lf 16040730831) (lf 1080989262411497568) (lf 16040730831) (lf 16040730831)) (node (lf 3440925) (lf 7305631313796454940698) (lf 3440925) (lf 3440925))) (node (node (lf 7969714099905612644488) (lf 810731501582188568) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1396149973036613654) (lf 1116992771199860790) (lf 1396149973036613654) (lf 1396149973036613654)) (node (lf 14698569931) (lf 14497022040) (lf 14698569931) (lf 14698569931)) (node (lf 3440973) (lf 7969876236634862157862) (lf 3440973) (lf 3440973)))) (node (node (node (lf 4630618117) (lf 918820094950866972) (lf 4630618117) (lf 4630618117)) (node (lf 864779649745617040) (lf 1026922980091658268) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 106115624272032) (lf 8855464081656258527296) (lf 106115624272032) (lf 106115624272032)) (node (lf 1071985919098699946) (lf 7453151215494289850380) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 647199) (lf 109963646132296) (lf 647199) (lf 647199)) (node (lf 1515657) (lf 102266124894252) (lf 1515657) (lf 1515657)) (node (lf 1663051) (lf 15302606948) (lf 1663051) (lf 1663051)) (node (lf 140204243271902) (lf 7969849205141493235732) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 810733705035423890) (lf 14630518791) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 11216124826914795126800) (lf 981896881033019444) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 62127843418129) (lf 114358336749576) (lf 62127843418129) (lf 62127843418129)) (node (lf 3195179) (lf 7453376403172240179226) (lf 3195179) (lf 3195179))) (node (node (lf 8043618172539944263818) (lf 900803494129762328) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 101717107974297) (lf 1026932877709574220) (lf 101717107974297) (lf 101717107974297)) (node (lf 1576312102153994270) (lf 5903588682303826657288) (lf 1576312102153994270) (lf 1576312102153994270)) (node (lf 3457381) (lf 882806693846089776) (lf 3457381) (lf 3457381)))) (node (node (node (lf 319495) (lf 918828887084204043) (lf 319495) (lf 319495)) (node (lf 55528357404677) (lf 8855337961075482624028) (lf 55528357404677) (lf 55528357404677)) (node (lf 15235375299) (lf 109957605933128) (lf 15235375299) (lf 15235375299)) (node (lf 131407411994799) (lf 7305658327697637818380) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 7600842271574581133446) (lf 900825487650652224) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 8633913991695816810634) (lf 981896880496148524) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 44535388921925) (lf 15705358438) (lf 44535388921925) (lf 44535388921925)) (node (lf 3514795) (lf 828750302432985110) (lf 3514795) (lf 3514795))) (node (node (lf 6715326495144419672198) (lf 128658162089995) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 16174817457) (lf 1080962874132316212) (lf 16174817457) (lf 16174817457)) (node (lf 1080978823360086160) (lf 87970996813846) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 3506485) (lf 999900283084193824) (lf 3506485) (lf 3506485))) (node (node (lf 10537361557) (lf 131951596797976) (lf 10537361557) (lf 10537361557)) (node (lf 136902151184537) (lf 14631256160) (lf 136902151184537) (lf 136902151184537)) (node (lf 15772459235) (lf 8781316786604770230280) (lf 15772459235) (lf 15772459235)) (node (lf 3375481) (lf 909834889216999492) (lf 3375481) (lf 3375481)))) (node (node (node (lf 10268844169) (lf 102266661404683) (lf 10268844169) (lf 10268844169)) (node (lf 15369281669) (lf 1116978477548617756) (lf 15369281669) (lf 15369281669)) (node (lf 47834058006599) (lf 13690912844) (lf 47834058006599) (lf 47834058006599)) (node (lf 202317723467824) (lf 7674737324360576057356) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 10805715081) (lf 13690830859) (lf 10805715081) (lf 10805715081)) (node (lf 96768634470564) (lf 139649520156716) (lf 96768634470564) (lf 96768634470564)) (node (lf 13758931085) (lf 136355146301526) (lf 13758931085) (lf 13758931085)) (node (lf 3326223) (lf 936849887629803542) (lf 3326223) (lf 3326223))) (node (node (lf 10330573015638421454856) (lf 7084252369413516525592) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 20669964308) (lf 900819986804178998) (lf 20669964308) (lf 20669964308)) (node (lf 66526426882121) (lf 108862657576996) (lf 66526426882121) (lf 66526426882121)) (node (lf 3162439) (lf 936849888569327652) (lf 3162439) (lf 3162439))) (node (node (lf 6375858207) (lf 1116976278525444120) (lf 6375858207) (lf 6375858207)) (node (lf 1432179870104141854) (lf 136355146842232) (lf 1432179870104141854) (lf 1432179870104141854)) (node (lf 61029808136231) (lf 7674584199774221926408) (lf 61029808136231) (lf 61029808136231)) (node (lf 9060401163) (lf 7969876249829001691198) (lf 9060401163) (lf 9060401163)))))))
set_option maxRecDepth 524288 in
private def p28009 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1e723a2c7f10e891c763f8871c8d9b1f74366472d8fba1cb237ac7ed0de90fee3f683fa8f231fb43e4477d8fda1e423bdc77d0ef51d863be87608e9b1df43a647238efa1c8a388c77d0e211ece3da87b28f1f1ed43c747218f6a1c823dfc7d70f8d1e363eb878c8f571f5c3df47a98fe61f123b8c7710f9d1e8e3b887aa8e5f1dc43d1472b8f521f32394c7a90e5d1b5e3e587288d931fbc36446d38fde1caa008c6d700211b4636980108d9f1b4400846cd8d9e0042364c6cd00210fee3648010844b03ac02d8224862707dc18983faa1d3016c0f680ed02ee00d40e28224a173017c8745071812a41c2835c09520d541b604a906c89b3025c26c40b7812202da059c09101650a7e033829e85c7025417142db812a0b6a16ec09505b90b7e04a82dea05f025481742e1812a0b82248c0690921057e032815e82cf01940b3408580c60212058c091016102be04880ae816b024405a416180ca0582092c093024906f604981bc8377024c0dd449380d2124a24ac0690929060e0c190b8a09b115c826502380ce408a882c18322010896112806ea20717ac0175101822a058e0328162a1ff1d743a4c7d70e911cce0768732a1fb080c0b2c06502c943ee1038238892f01a424b50f9893243de3598596a193193c362476f8f521dba84bc31500be07dc1fd90970e6b1cd43ee876aa14307ec850479b8ee21e6a39cc01121921ce2818c15b024d1bee04a9030851b017c14640c18df6030287ac10921e7147406f50f18696037a877c34d01bd43b63bf86e2a1d71f6c3be877b08691c4e3898780a0b7016c82d50e98622425a873c7810f271fbc3c950e5812a0c6c06f44db812e136a871c35b01bd43860828238a15f03048578154a1bf0eac215415983ee022c0ac50dd872a42820acc113072a056286dc03301451d063738740a0b70d0482d90968dff1bfc06050d980b605c40aa46f58dea030284dd09b05191b6636c8738a1ab016c86a50d78dce1d4a03bc05b00ed435601b806ea16f05c4075830b2143016c85b87a90e720a2c0058003214142de02d86eb0e1642da3b6c7cb0ed91c1e3838714a147004406090a30d991d0e3d48742a1a701941088160a173045485c47898ee21e2237bc6f7018143468678434844b1c9c11246f38dce1bc2162c08d05891b663d486f285fb024407d82fd0db1433e3f187748d971b2c3d150cd96a6432e4ee812d14e943263d486d2a18f15842eb47e38fca1f8a37ec6fd01810a8615083b0a18b082c21550c385761102860c2b3087942ae22280f9215542fe28f80dea17b14ac2e54767818e03343b350b980ca083c1d1815e8e7b1fb439e50938fba1cd2393c7270dcf1f74373473380be1cca0acc05d018242bc0ac508f81b610aa82ac37d0f0f423c355473f808e4152399c03500dd1bbe3f786ee8e63424c19f46d9809e02ba163c08d00be091485c82c70e661fbc39f46d581ce0bb419f46cb81821b6437f40058e621ce436586d50dc61e1c00246f98df20302002c00500e51e0e3ee8782a177083c03283a302c942e6122828ca16f01bc0008152a16b027c19e90b38dde1fbc3a850b1812e146406f50ada15a0302383c7dd0e0d42be38387dd0df142b637d905302a51d5e36a8756800b001424450ab8122078c3b347038fda1c0a854c05d006e03ac0b890a780de1f5606087d50dc51c5e3e58716a13f427c39850a58fda1cc2389c7ef0e251dfe3f6877ea1471fbc37b472581e2089406087d50e4906fe04981be8e131c243e58736a143054c0378703213f1fb4371509d81e2425284cc0952131426e39c80c10daa1bf284cc32305bd070604981c0a12f091414541c1823a070284ac33d212703043a787d58fda1bd23b3c04d015d1b7636e87d4884b024c0e04423884a036421146558caa1b02370c6e10ecd424610e85d6a11f1f843acc7f10eb11b6e3f186db0eea10c2846c32d0861422e083823ca113120c2b8508786ce0e2a842c69d078e1ad2125c24b005d1b7e3d986df0ef210ca841c13520fd420611084328ec71fcc3b1507f86d20f641c5507d843e10ca83dc14d073541e61ee86b4a0ef1a643605075820e1112387c6df0e1d1e963f987a4a0e70fbc1f8837505b91d6e38f83638fca1d6a1a7c363069e037a838c251064a0b72837c57d029a15ca836c32305b541ae19082dca0d31aa42ea85618fc61f943d745578aae032c2b05067802e00ac23a42498492091c1f9506587de0fcc831c095048e0c8c16e506188120fba82fc23b0472081421e45c988ae172282ec3cf0711416e39887ed0e9d416606380cb0b8d1da63f68768a0af032c06d8238891f01a4247505580c603fc0c68084a0a71f2c384505186d20e22827c0d101ae00ba125c24904961a5a826c0690a42123a2e2c6990b89412e35981990b31412608d8566a08f081c2e350458056114c22a8143070a1a5a821c0ff0406061c11c5041822a04f2120c0c501a608f211dc241018e08ea81fc6990d6940f628e855ea077036411e5039820a0d9281bc6990d3e18c281ac31f0ce1172604b852109b117162e480db0b8940ce2c486aca0630c9416f502f849a0b6a816c6ab205717cc3f087bb8fe21eea814c5830d59049609281bca04f333c2bd8cb6a04b0cdc33f5023849a0c8414f50218af214dc80d501f866e0bba80ec5390a82328a80dc483095d) (q (ReplayFast.packedGroup 6 0x1562927c16d1dfd1f2e06280d70abe156434387ca9bbb01940318def1bf605ac6ee524d80d23fb291fc6b3247d492e45882211145237e47788130442237a3d7c3630f5d49262d88474a48f10242205245a442205a921c06700ca105c1b783b8a47f18bc91f524180d201940318efb1c2a05c47ad5191a3220e2291fc62b01ae03142af8d9ca47b189c23c520581ae0314902523b80ce019420783ae800b0014146523986de0fba91bc243246b0c5c1465233808a03dc04252318a521242917c5e50c7d437e19390dea45b13d4915c45109b11e6635086c08e571304323872b0f3148a605785b10165489e0ff83190801117e22f8696830306040b0473b83ba0512163c5ff011e09143ee828d058e1cec19c87710c8d48961109172a4472d3c538812d13b14886420812d110d487e8c587e0a43b1a7c35f521b8d3a0f2c35a5219877e421a90bc6a1081e1b0a8fdc4670be10e068fd875d070146fe10291bea42b014405b5123812e02548914fe59fca387c24f8feea4271ed43e951938be6464c3e152118eb20e02907c36306f94836048809505060c12905c2750721234646e91ed11a1195634f8654a4130bb473252078a7219e2902c6810abd480e2da86410d8948062e386c4a3ff0dfc3b091fd8fd61aa28fdc7ab0be547e63f086aaa3ef024404a8359060547d6096837ea3e71444727c6490e561bf2725c25d2059390e7218e4b072a393a303c6070d2d47c636e8678831310f40c48440a3d7025404891eaa3df1b7433e51ed812e025489951eb86a20c0a8f4c2750609479e1cd86a90dc21faa8f2c64f0d1140ae81586a8849f093c1288696a3c704242ae43fb80be090c1fd51e1822642ba287c08f0a1e1bd271ac31503fe1be26dfc0e701e236fa2e9c5cf0ba638d2131c24304c5477e09b8390a3bb082c1f481baa3b7081406f51d9820a475e10380dea3ab3f8c2548ff4a3a714a424a51d1848e0b6a8e7c205063a10e421051cd887610dc7e451cb809202128e4d1bf01be024c1f94e3b89c2137c71d51c78cf6471636e87e6a38705b40bc8ef69d4b0c2c1878ea48e0f05b438341ab83ea044c0d551c1863a1082822d0450de11bce379809ea37f025419180dea37b079c11e50af80ba42ba383c10f039207d438342c5848a0b128ddc5e70d461a5a8dcc357014e0c0a8dbc677068146d6104811d02cd11f6290847ca3670fa483651b18d3a0f0435a51af88060dbc1f651ad863a10aa8d5c4d70b551ee63d487b8a3531eec2f951a786a211128d2c3d9234704d41c551a1857206928cfc2750711051608b81ba827f051400b813ea33b0f041d9519b864610a28ccc0fd0ab911f622b849088e711cc00d847ca32f03f4059519580a213d42288474a3271d841be51918d2617ea8c7c3e10d6946361b483f2a3171eec2f8518986d20e3a8c3c3d10721461613e838ca3070b4c1f951818fc61aaa8bfc5df0c6d15862b086a8a2fb0d7c222517b8fc21aa28bcc5e30bc200ba8bbc57b0d51438e1a490e2a2eb196406f51738d5245c68678432a2df0cdc178516d85a618e28b5c2d307d945a612382dca2cf023c0449162a2cb0d4421e515fa2be1c7a8b1c53b09d14586045808903a3087c0e8515f8fc61aa2862c32307d243128aec08f0a221bd28adc09101f2037a8acc05101611e0637787809cdb03bc07180ed1cd943b624490ed00e5455e103810721e545562f28636807f039c271803f01453f2e8a98fd109563f2a8a9c49f094a3f328a8c0450161453e104811d037516960c38160824b1694092514d82460da40dd514b8792059a8a4c1fb072a054a8a3c0e9007e139405151458dc601ca8a1c20f02c1440e2f69102a283116c22c8696a17313f40f380b08e130e5408790b90e12054a89fc45508e90c4e3b68312a27b195c35f513b8486435484f828aa2730d9c1c442efa1fe0bba89bc0330952139403886f3014144d633086bea267193c31d513181c600cc037512f81ba1562896c213084144ae0fb81aaa253101c06f50f5863a084c87a5127827a051408c8388a24b19c433791238bca18f2890c449090d447e32880dea23b04540b3511b88aa11e21d6c3ad074e1a5a293c527092d446629384948e4f177c31e42278e4e089a88bc37d0eb21dcc218511581fa07a427e80b0a22700b423b5111865619c2887c13304d600ba383c1550e0e06aa886c2130b8d436686c8420a1b7091486d47418e820b12885c20f02c944262949107889e124286dc73d0591436619586bea16f083c85ac11502bd42a622784b108f11e863d08546a1371af41958428a0bf00a408f838b050d416e2fc8478a08b1b9c03747f3820e08e222ac45508a61a5a3f8c30b0fdf039c01e82ed0fc91fb60838558876f04540b043af875e1a3c1db47e5811242d23eec05f21351f5e02a90448f9f0c2c82d400580c200123e6c1ef2151056618a81588f9716c482f47c983de43623e3c1ef216d1f1604490da858f0c44163407380b601ca037c05b00dd01d602d807480e3016c038428b80be0a2a051c089014506ae04581aa835b022c0d6448980c2122204fc089013d121e030848689170184245428f80be0a3a148c05f0521055602e815482af01740ab415380ba054a260c08f0981130e04784c28143022405047bd8a76139a164c08d0591131604784c48f6b1f943de479d8fe2) (ReplayFast.packedGroup 6 0x8400984749b97071c72a4d5980c6019c6e5830b1a7f0aec6e6494f9bb612846ec478588c617dc2f8894e8e571264031872b090247cc69f858f1bb5002603280631b8e07bc06b80c50abe019c6e580691baa016434392051b9a377c75280f10a2a17fc3c2848b0012003485747858f0a1e0c82986f9000e055269fd1f309021cac24c806900c634fc70a926b1c5934fe24092771c5e3564482872b1a7e12640318fbb056e37fa7ddc0d7018a3ac42ac4e2f9ab21204395849900c6165c70d4d5989022414395849901ae031403380631c5e3864701855f240a356470f4e2f832a34fc3958063056e380269fc49901ae03143958d3f0abe12043438e2f24d60954033806305813ac600e80130b6204f2717c0d7018a12643958d3f0abe4814482848124ee019c0318e391c0e35662ff861b1d6134fe48280631a7d1cae24c872b1ab238bc240926a9c5f24147dd84a520d238ba934c31521b93c6e15d8fd29c5f3eec2528d590e56241424c848101ae031403392691e36157c7d382b71f1200dc12182bb1fa603b4185926d105a01bc89d83db07921b8c71790a5051949b60338fa70616019478c80d3018a05a40b88f69047208fc0e181e3085a1fbc74152699f76120430d896b090624ea86dd00b240a40327ddc48124ee1cac6ac89050932120406b80d3018a01a4807855f240a1a1c80a8fd120d20adc3128f871f76063c7b24fbb806e01a40338fa501da0c5c0328f1501aa034c0b881ef0f8e20b486e806f07260f6c1ea90030dc625c486d887908420b4c7dd515d87aa050a758d06912d5356675880691ab13f9e2788e3c9d6324147584ec981a603149344eb1894a126424f8e9d24da3b5274ec0d7018a15642af920509f2019c74f8ec90bfe0c5c28a84dd0cea13bc9378ec28e57241424c80d7018a01a40338fe71d6e3acc74e855f0ab2127c33a84dd1d6213b49028eb51d76143422683170bfe1caa7f3cfe724e206448ae5271920a126406b80c500d2019c8f98f951fd63fd424f855f0ab248147f1867509ba3fec2768515062e17fc7f9926f889a1caa8f9c48124ed457624c92709fcf126424080651fce05a42c3859922b93d660b88f58a2bb3c040b88f5c9fcf241424c848101ae0314034806700ca018c02c926f034a20b43fa85851fd63c047ca8ff51eba127c0f7855f0ab203ac7f186750d0213b47fd8ff3062e17fc8f94e7589ba01a4033806500b2127c01c8f911df63d6c7e0831701d607bc03786e30dca1bac8ae86ef0eae3f9c1a084f1043e028473a505b9fd23c7e24f8fe09d0f0084009905a9cab00cc82280a0920b126424085410a6e497c93a858f120939467288f1f03923952728c1cb038a3942482c4a9095a126406b80d300d23a1c80485c70b5a24120c7c18f03ca08e2482c0210026241493ec62508ed49ee2d69264a4f3133c31b52778b0a15e449d5275a4be34f603180691a79497e2a0925f124549ce21b823ea4e312042cb526f893249b6240858ea4d3066411f50c7a18e1aba92fc48124be49a2935c1950b2d49a6031849b0946128471492678932163a8f0c1f523c14996069801d0b6206f292ec0210026497292fc0210026126492ec62508f1393e03380631c0e016471c9005062e393a92ac2bb0d1121e643c889b04ba258a91ec7e121db1d641be509b81a603140b4823f20211fee0318089011e1fec6e084f51c2d237e3ff90ae8d070c5c1858e1f0d06382a240c48111be1acc876849900d2018c01080132136385491e88eaa137126403180210026128c24d909aa49b23ac70a50ed8c5e23a2001c00f000643b2925c3590889426e91e8e129d83018c7094dd380d2374c25184a91d81374e03480631baa126c6e9501180ca018c92a49398c5624e2475c4a309523f7246fd24d2022120446f8e8724ba0f741e588ea9d0f01a40318e370946404a475c0d3018a08fc03280630c3a18ac4758e8724b637b46fc924b029a0e54710909b200a24da92dc06900ca128c78a81711ec923ae40f85411051237e317924d2022034c06280651026496c1ee83cb047e237c4538ee3029a23aa926d01107c2497a91fd0d50dc60a2437a5011890240441f0925d0d6a18bc34c923f1bde12b447d523f91d6128492650118c5e23ba702c06900ce018c25084ad1c09120680883e10901401603480631c7217fc7164e2f81a601a40328f19201e0e542ff900521364062240d23f1c5e404406b80d3018a01a4033806500c608fc31782bb056e1874315855f11de38cc78c8fa7201e3e247b48fd302e2237c18587f5104a12043e652639dd638040b88f489d0f019c03280631c0e3bbc0b88f4c9bc3019c032806324c637840bc8e86a4c7019c031817502de372a477d26311de24d42c388ea91df15f42c088eea4c7207c4098579103538be1ee90109bdf01a403280631c6e37bc2b68e2ea4c318bc9025011a47e018c92e8e1d247e49749304f1b80ca01a406b80c50abe405c78d9011094a15b4475526180ca01a47fc8fed1e0612942b6862f11d5497606b80d324b9496e06b80d300ca496c92f817524ba3c0a92fc0d701a63fe492ec6b50d32173292dc0d701a6018c35a86990b9a387292cce1b02e6379292ad25324aa373c032806324af05ac6f2525580ca494c0318df4a4a7494c0b881771d11494e749816d1dbd494606b80c50b5a))) (q (q (ReplayFast.packedGroup 6 0x126406b80c504521562133c267095a12ac8034267a01212a4807422981a603142d8823c844f07ec93440bf817e01a46bb40bf801234f401a849900d2019c03280eb02ee16f4162872b044e02fc0f78eed1e263bd425483d90e663c3437286e90dda1b4c36b872f0452019403480671dda00840098e8708ea11e477484dd0bde090c2a4833704c9089e69e800902ee1264034806700ca089c7f48fa31e263f3c08787330dc61c0c3e482670ba6403a113cd3d001205dc075803507b2089a395c2c51a7a03ac004803500d2019439e83d905761cac77d422583de089239ec5bd00d20aec7f442c58b7a34f4004817701d60314034806700ca004c0e181cb038a1f347d18f131cfe3d040f780af05ca0b1417e82f91f0a3ee486a824306221d02162c01d00ca01a478980671f463f3c3ea873321ba1b8c800873d23ba0b147dc47cd8012070c69e84a90f9a072c0348d4f01a600740de80c5002624162d680b08fab01a400e830b062a0c447e491dd1f591f360e281c302ee03ac03480c500ce019402c80131ca23c9c7978edb1e7602c40f784f51e7e0aec04785051e5a1ccc18587d48e5707bc3e645bd8012126406b80d3018a01a400e85590b7a16c42d681bd1ca221022dec0d7018a126427e855887b3174448240e58396039405042678ad6063e2bc857f0902255a004c49900d2018c395818f07b216f4133800924723752004c49900ca018c359904b2472371c6e4856f001205a42cb426781ae031424c85bd0abe0f64133872b00d2019c032806300b2004c6e78e151c063794709851303fa15bc22492050d0e3f9470585ff09161e244a791151b8116f61ec826700d2018c2de8e151c26126c70c45bd84ce0f642de818f032a43e24a7c0890616039c37f45bd80c6374c6ec43d9831e1264034806707b216f47c892391d41200e00e8013028516f64a783d9031e12642de880300d2412c91c8e9490070f640c7849900d23acc7ad81910f9516f606b894f018a12642af86750ab216f401c83d9031e1cac0348059042a03ac0f98d3f24824814343806f1fde39d43718517062e200c37a4d3f83e603ac06b80c50ab201a4032805924723a340b88de9240a3b4428b806f0dc6143c37a8ecb01123f9a4a7c5bd09520f640c7849900d23fa491c8ecc8f9b05c4113c22700dd1b2e17680a28b7b099c1ec80691b4d0f661ec81690946127c133818f093243dc0b4849900d2019482d8ef90f963d621ecc49f04ce365c395818f04ce127c1ec80670b7a065474f82bb00023aaa2dec72b04ce127c1ec856f10350f660328d6684cf1264009802108ea0f640c78499247216f4133849908c63a746ad45bd8e56099c28983d9031e126403280630946371c2b785bd0ba2412c6e445bd80c61f346ac80651b8e07f426e80590b7a1b2c07a8d3e8d971b2c2a445bd8a8616f23e6c089011e36f427a8dd68b7b018c6ac80651b8e07f402c85bd0dfd099e1ec8499031e1cac0348941129e3b3413385d120963a52133c06900c637546f486b300ca3a340fe850901de019c750849900b200840098ddf1b961be437f86e70e5a424c397826708ee13742a486750c6217f415b828d04863a6a133c5ef0bf23a6c01b824321aa099c3e6828b02d20dec74a8393072a0f8c21b8ebc9bbf16b46ef4de980ce01a4750830b05763ab26e5c0d700d202240478e3d245a3b2a4a7c3d9031e12640ca8ea49283126492145d38b1e0f842c845bd8f4616f21ecc499031e1cac0348021002611d427c85ad0ba60f647598fe91d4a06444a085d11eb5174e0318021002611d42d684f91c32373c7528191128217446fa43d98932008400984750b5a13e4395806509463bfc2b78932831f126406b80c50042004c2e9818f07b2253c27c9044929f01a403188ef91de38542558fdc91df129424e8e1287b3063c2e9849900d2018c70d8feb2486127c7f1418f8ba6126406b80c500ca018c2ac84f90b62063c1ec88ef1b96067c1ef824087b301a40318ddb1d9e127c763418f8932174c06b80c50ab2494493284fd0b6213e426e872b00ca018c00e8013031e3ac40a1816907b2372c4a789090ade37b424f8f0e9b97397c484494f80d2018c7168f651d023d0c0758dca8ba71cac24c806900420074009926d129e063c6f485d31e36403c7b284a924b61744804881f08ea16c48ae4f1b80d201942568f130ad624226f4c18f1bd215a44844de980ce01946f484a31f4e3c647b4817100023c6a0c7c0d3018a063a3ffc4a31b6d0006289805903fa15bc3ff80ed06161bd485786e3000201ba49cc49901ae03142af89350cea161449c893a929f01a44a7927f1d9e12b4766527f894a49f62518ed4929f01a4031894f1ba949b6034926d24ef49dc25284a31fe949de7f59271895a3fa26f4c06500c637e47198ded0ba21f762b789348ba716d4034806500c637dc71685d31bd215ac49a4245848a1f72822d27d0ab53dbe47083371245397e2bf89268f8b03b403480671ede397c01b82ed208a1f12937c1fb21b93a9601080131d4949b603480631c2a386c2508e188e630bb4398526ba1260a323c3c78706fd490e010801309f211d291cc19521ed47ce0d992389f771a849214ea59d6211d2395c72b12213956257878d1c5f1f9c3544e0580d2019c7d28e051f4537fe7c384ad1f09377e6e984991b9b) (ReplayFast.packedGroup 6 0xa360f7806301ae031415d8e0f01e2157c90286751c9d06ae036800b051a1524004810f02aa018c7198507058a035c06a80d3018a016411e81c307b2174c71085bd0c8e0e4c2108683018242bc38b856f1bde06ac82381b31be51a0e031828d1c66191c0fe815124ea24d2323c06d00160a340318e330012043c0aa8507058a16f406980c5047a0f6411f854900b242b40fe9275079222c22a4c06700c6381c18585488b7b018c2de45d380c6034c06282c5047a0f640338e0700b20c541ca81fb215a16f607a85498576383a1ecc0890116370c0ec8df2858b019c0318e0700b210ec21b8e0f1c420c2c07a839503f642b43fa83c50ff10a3603180671c0e01b424c82c5086e38841468395078a22aa19fc4350bba1ecc3bc415580c6002c004849902d205ac6fc81551c52126c719828d81ae034c06285bc82ab018c004816b1bf205a424c80d3018a00840099249047102fe3468695077101b6004806d00c6002c24c8065017e379424f84a31df2490c92740bf801201b40b680bf00c60024094806d202205a400584991d82126c3e58e18817f1264010801308ea01b40048129202205a406980c50b6208e2036c00b00120194031806d1bca043c05f8e190a0e0a340fe856f07b2382c0aa85d30a92018c0368499001201946f2810f017e3864005849b1c260cfc38280671c0601647438dfd04861b2422684f31c2d174e031806d093202fc70c800b09363734709454980da018c00580bf1c32126c70984990ff613746e643d980c601946f280671c060c2c07a88de851b01b4031800b017e386424d8e1324da15dc0338e0300d2019470e925f051a22c41d7895b0d7a1aec70f83b50bfe1a4c30b8950851b12044ab80631c3a01946f280671c0601a41ca828d1c210cfe0368063001602fc70c849b1c2649b42bb800900ca379408780671c0601a48a48e110146387492f848112ae0a364ad86bd0d76387c2ff89510c2e1e14133c7ab1c5d07261ec881e82ab01041598dfc817f126406b80c50ab2018c03684fd1b8213bc005806300da385c286808f09ba2504709844900ca37940338e030932035c0628059017e157c341868724f6382c6f880e703ea1bda05fc7930981028606b80c509f61562036c0a101d603b4071800b094602fc7e18e6900da3d4205fc49901ae031405f86870abd02fe05080e30016128c24c806920b60cfc73c40a1801200d403780a1017e055424c8021002613cc23a41558012002c25180651dfe043c0338f930dc600d424c8ff1011e11341fd8e871efd02fe4a080a0814707f42b781548143002c24f80671f1e128c7f086e30f22126406b80c500d2018c2af92050cea1a1c7f28fbf0a2a17fc18786468017002424c80d7018a01a403380651a7a02fc0058f911df605b405088eb1fd215642af92050cea1a1c7f78fc1061e03b439986eb0eae0d042168228814312640508021002611e4313858e814334f4004806500d2002c05f80630252126493b81a30f95002e05f8d3d0012126406b80c500d2019401080130576099c005828d23863f442568fcf208a01a40368e6b01c600d426e80a10dca01ba050c0e300d2019477a80671f1600d400e86ef0142028c15b81c303923de479682eb0faa3eb489d91dd072a3f22146c00b0932099c05f80091a7a0a3419fc4ff1b990a36146816d01da00d424c80692486381439986e30dca1c0c37786d3056e37fc19f8e7f095a3a0219fc2430042004c19f82ed09ba09942f78476867f01a400f80a10146072436582e505d21bb479291b31ee50a36076803500d212640328f15095a05e4789806f0dca1bac377875700da391c14684dd01460bb415b8ee8851b019403480671dda0c2c06b80c50042004c2ad84770cea17e419f82ed1dd101b606280132171002e24c8267001234f405f82bb00d201940cc85d30d660adc005816d00da3c4c77a8ee9051a3c1c3788e470dd215240ec81111db51bc6032806900ce05b47768199006a031402c808905da14bc0e1812d21f6098c78b872d0a1238d2297c2ed04860c2c3f7852f085a1bc4396909304c60a2c1bd839307c51526032806900ce3bb418584990ba63c4c0cc80c500b2004c37481d90a923b6c38c8717011607dc3ab80c10a66141419f8f1105ca13d405946e981a6031411c454980ca01a40e181d922563b6a297c2ed013d002e69e8009017e0aec03482670d6606642bb803500ca1524077806f0dc61c0c297800b1dea043c8a491cd1d9114be03482b7057600d40338f8b00ca01a40338eed01de06643fa805900de1b8c1468f99061a07ec37a852f0a0a20543e284f51f410a3621b8ec8801703bc416821502520c2c39986e30dd61c0c8528757056e002c1c986a90fce1fac3df877b0dd21bb4121828d0e56180421991b68e5742941858243051a1fd402c8601236e142c1fc86f48ddb01a40328ee91f06043c8a446e981aa034c21b842123120f8a005c06900ca203489d828b07863ba40058811229245ca2a4c0bf04ce1acc0cc882d0aee118c72a4267817e34f424c80690a92412c13346d7866e10d22a4c2bb058a10dc2a445d381ae034c06281990b7b08e42d885588a9301a424c80d701a6031403380650ab216c411c904b02d23f2c07685bd09563c347ce85491ff916f6076806900ce019478a8fa520061526185926e858b)) (q (ReplayFast.packedGroup 6 0x3e6629d8f988fb31ecc3ec456787e6466c1f74335805a159a197c335065e0302846c0cb0b993efe2048fbea0e716bc66150718b6a1b0a835c68f0d81417e1ed81a6a0b7088421a504b803200b423a5003866e1b6a7ffc46d0bf53e86669858518b937368018dcd1ffd159e01485671f4141161ba83eca05f400c4f289e12037063c65c5003996233442bf8c52a0033c047ca8e1b1f8a3ae47ec8315072a05b407690a09fff32e42bc8c5a966b15ec59a44db89b63ff629185251db53fbe1f783f1012a0dd27f3c093012a0fc27f2c52b208d27962c4857b0b0a26fa4e0c9c10b06162c62f49c1938215fc4f2437586ea0ddc0174fbf87e20fbc04a868f1f7d3a7e74f8fa29f9f102421f4fc98a8240927e0c33708613efe204907307e23ee619286c09f5b03742e3463387da18cc34b4fa388121b0a7d0c3750bc61a5a7cec53b0a6e31a27ccc53715ad3e4e15985fa9f2308d42204f8f8fce14e48f84f8b86de105c1f74f598a763d627c2c21f0e653e0e320867a9eff14ec04e84e89ef30cdc33d4d49813a35227b9c54120353d6604e8d509e1f0a9c3794005800a3c3a7a8c25520a93d0e0eb81bc9e83087c2eb4f3f843a073a79dc57b0b0a31822f4c6a30bd21a5a797c221218d3cb62de83ec9e4f0fcc1f7832305b93c9629b85d49b8f087c6e34f1d8d260fb278dc57b19693c5e12e8cca8db71b6c3554f1388520fb275dc05708f12bfe14e8eba956b2ad457f814d13313c460de802905b93c3e204872a9e1b1a741e383b09e0f120c2bf8f070d511ea63d487de9e0f1f9c3df86009df70fd48464e0b9c16332a77cc35f08792d262bd8b489deb1a8c1da4eed8b521a5a774c35f0d110d861b090ee9db71a6435f4ed184ba464a766c04f016d3b2e12e837c88bf117422f4ec18a4a037a75ec36f08060fba75dc6a30de53ace3158d309d6317ec31184749d5b013c0584eaba43e1aa2752c0fd01613a8612a837c9acf14646b34e9f8d1e418274ec4171d371a843614e8784f20bfa73ac451129d1cae39586c29cd718b42c74e5f81560c0a4fbc21f043627da6e5cdcb0d5124ee49d8a4a9cab036c2144987843e261a728c3c3075d393e10f85410bb933de2c2857f19ed391e00488fa9c7b002447c4e35825224d2717c0290849385e094837e8aa3154406f4e0b8af632ca702d0d10d5137fe11580de9bdf1a7c30b4deb876637a6104811d0379377e083855e9bb309546ebd23d0d5d0016204800492830d444a04dd39d7619dc75b47078ade1c1a6e6c57b0b0a313a6e5d2110fc1372634783ee8e671ccc0ea4dc7886a36fe86786aa9b7b475470d4da786b235de15b843c9acf149434446e98dd206926adc357060d35662b085dc9a7f0d441834d3d88de17ea4adc21f22e5255e23882850bf525461ac8688929f09e42fd48838012220a4a0c279060d24ee10e89b2927300244744935843e073a190c24d06420b8a002c6c50d861a7c00248f58d321b0a472c1170285237e10f8c42916315ec4e9481f825a269240ac20104791fee1a983068ff30c9433747f5801223d2163c309058d1f962c492248fbb09ec88747d5822a417a3e7c0e70fc9169610185a48e1307ec38446cb81da1f3a01ec03d0d95098e01b82628f9b081c8de464981d244da114c5050c9103961068228807700ec0724181840606023e5c20f21bd1f260768dbe8f8b081c845479386d20fb23c8c1352431049610681248c6718cc8384785864240ba3adc04f050d000e2ff80028e8314ac39ec32501bd1cce3ad837e8e5b14ec2ea4381825a0e02395c68f07d91c6612e902a8e0b483c3a346f386de0ec2378c40f0f311bb61b483ee8dd3059488e81a68db303f405a40058a4a0c9431a866c8007000c00246878a56084c35e85ca8d07014c0a1454980661522145c243062a0a2a335c0f722a119a62f4802e8c93112c26f84c08c8f0fcc21545d38c1648c22dec24d20d5152607186f300dd11fe2f584cd0c6d0f6633480dd0cd50b1616982fe8357022c08981f52145063e2be858319a1055602584b701090286488857b121101b690f86aa801717fc91a400981ae0314033806509320024005806d02aa06ac0c784a5006a127c2518eef1e1e3c6405082bb1c923bdc0718559240a137478e85ff056e3bac36586d9246d063e03280631bda12846f589390ad2063a146c1c90fd108a62d381bc82ab05540d5c06d0d66499a0aac00902aa05b4005806d051a08a42b781aa8453002c14682c502aa1294004816d0946043c036812900ce01940318481105a067c10a85db0f6e1dec1148fa707b6239415d8fd30e661b8c3819149086508a62408499094a127c06b80c50ab2019c11484f9086e0f147cf8fff072a22e2162c9570fba1202146c0d7018a1264146855f0cea00240aa816d0016128c24f84a500ce1a1c16291531f3e436c399830b0a2a17fc37187910c910b1624c80d7018a0a3492e855e851b002c0aa84a3094a127c80584990042004c14684830ade1aa43f487b308f2175430c8950851b00240aa816d0016128c252812900ca018c49a881b0d5e067c3f4821503931ecc2ee41ab92760f8440d415582aa002c2b6890882ab0024005812900ca018c0aa81ab033e072423f881a839305540318009025201940d5819f0fea37e40368499051a018c004812900ca067c6fc81c91c65) (ReplayFast.packedGroup 6 0x37ec7028149090a05b407683fb1b95085e10b81c5018a034c11f86a71222035c1f1853111ce1734417873584423d7a298c911038a1aa43f487b3018a034c11f853110223d042dfc5af100d14c635386a90fbe1e941f1868f003a004c808813b1b421aec83791d511410a2e0328881237a21ea10bc1c501a6244435380d70b8e085c35083e31b41085e4738f2f105d0716497828b110e4b0448880d701a6028410b85c70d6e1aec2d7859d0d4216b435487e90f66031400980b10baa175c296853123fe071441f853b1dd22132298c8a90a7614dc45b862d114d07160338065038a072c7214217921a1a84145888712224b042d785ad01421aa43f087e90eb21ecc39a85d71082085c2ea85d701e6004c06280b100ce018c3fe8841115623f4848837f039614c46eb8e63234a3712145c88712224b04145892f0b7e242239ac69f123516fe2b787350b7d1fde2d787f68f4f16bc41b473580d24b0a2dfc5bf0af6162440d45bf8d521f843ac85bf248a0dfa2dfc6a10b5e22bc2d78933029a20721fec58925390a2e443891125820a2c4a683fd256a16fc1ed882e8b7f15ec35487e90e1e16fc09685748b7f05f410e85758b5e214a1fec93d05174b0414580a10d4222b434f89370b6a10b435491e70fce1f7c1fa87bf0ec61b141ce86410c020a240ff85130b7e0ffc3b787a685171a8434f888712224b042bd85b9051622d435491e70fc21f7c3ac8763073a10b418a837d07fe090c935876a851724442dc92c10af6221c216806500c61aa43ef87e90ec61e943d9857509060a2c1ce91e7051234d48ff83ff006a1dac373807500e605dc07785dc851715ec35487df0f4a15d43f08759085a358403285ff1ada01946b2837d07fa1cd414552c387b636626b0c06700ca35826b6c6b91ad94b0695e8926a57f118c29684bca57b1a64723c62f1c8d4aee30f86a4a57301b444a514584660f6c0d24e039c0617fc70a43fb806e0fec8a252b782521e1a95ac0651ac54ace0588306a563166c31b52afa2da0b4c78e523f8142249a39cc2430e720a2a01ec0e700791f3607c87cc830304540c0452f81c614ba8d2c05f247d01c6254803900e10d5e93791a4868f0d5c1a380dea55b0154833813ca5571a6435f832b11e94aa60238084a54f1a7c33386c0a54b46043e952a382ce4a861b6838aa53f041c85f4fb98d820c947dc83f1024606f28b8d1710d554a7609691fea2eb195c8ba529b887a4a6618f91d8a52f104c20880dea52b3ae470d816d1e01356e0528d5a8e0f3fac7808e7b1c363cd475c87071ff14a4e06480cb0cdd4a4631c87850c2d1fc67e28f811cf61fc47ca528f82b60ed207bc0f701654a36349868b07654a2e2f1826d25130a54129527b83d646d40ce4eb18bc63ac292bc02f03623fba8ddc3672375494e32992870d1148269298df524ae373a7d7c093012a0fca7bdcfab24123dc2717ce2f05b53dd67da8fc505d239ea737c09724f5399e10983ee9cbb39747d78e6f05d63dea72ece5d05ce0bb47334e5d9cba0ba47ba528786360c7c31c528586360b6a86ec0c721b94a0e1048160a5030da41c5527f841204740af44258416109293dc451005d48de93d8bca9d6300640168eb0a1d3037416d4e97a1d23a5c6ed81711d1d47861ac8306a1d343a46f681771dc543a60b5816d1bf13cf67b18e291f9a3b1c8748f3ca2870c8c171445d88ba13627eac3b522860ec27dec6950d2648da75fc56f23c1388671b8fbd1faa1b2c7d449e59c423afa4e0c9e5138149ee2c28bb0a4ef18f432982daa4eb04cc017526f86d60db40174fc786e20dcc0174f978a3a1562706ce0d0ade378a70ecf971c3a3f1c78187c71ebd49b629b85dca4d33e8467845499c36152473d5267826a0e42784c695076138867108f08a4cb3f647e2842f1eb938860b68e20a4bf1a9434b46878d0e08441d741198232046c34b525d8196036c11f4dff86e60ec2118c2311bfd496e3598fe0989715047ce8c4a9ceb16bc2d882d30bbe18f431c85251cea1362894c405225149460d783f0a49f305c2c189aca49332d42c189dc99ef33dc62b5243995e15fc6285241996a27742c08c5684cf099c8fd48598012216291ec0c9018e10a291cc255058148de2308374a46b113c2495225879e45f290cc14d1e01445e8db83889f070cdc12e8ecb222e1d741fa86dd1f051d363a682f4a4230f4c21f520f883219643604fb988323ee41f65205829a358a8f8c7bb23f547761a784448cd3179c33445e98bd200ba8eac1b307dd47362bd8ae8a387105c3508f2ca37b08840a68edea36f09ac13d802ea36715ec65d519b87b645f28aec27b071d454e2da86410d8d454612a85f2a293119c036513b8cb20d3c7c880de9e5b0dbc79686f2a15f1f0c3dd877b0fa210c4857867aa26f23d487b85c68f83120c78a478f8f1e1f02895c2a707691d363a687c2a22b4094887d1a90fa143ee110833ea1f30cdc875d0eb0cfd3e0e7c190768e1b1d6438650f7a0ee14ac47a45518a46171a2a5c54b0aa1229620c9077064a1e4a1cfc05f073e2292273c53909cd43be3d890df8dba40924e9c9d3189e15f44de50dd81b6156286dd1e3021203741b250d581ba0c9490050d18c32307a867c52b0b8d42e606d855ca15f19041fa9076a15b002447b50a587aa468a850c2210bad274e2bc858713a5)))) (q (q (ReplayFast.packedGroup 6 0x19fa453c52b2531228e24c89c081ef08347334045808a03da450ceed07e5039616983f107da1a4c09180e50c79223e1de9138911719348aa4881812a0c9494f4315862a0a4243ec68d1e11000e28a80028dff07c407986fe90f70f64336852b0d85214e19282e2909b146c24a484ba52e1b0a422d2a50cfd05ee92c817b02e23c0241fc83f02f605c477b483f9bc605cc707409f8066027a41ec24f05b520de291922a9067093c836482f802e20ba108c21102c920be0158476903b00b4015837908a9206e1848340902718bc9194811823a4a0a406c047028114862908457092d201e4038c3d137608745294807900e2a4c10d8a00900f088410f898c900b145c28585d4873b017402f839c900348cc16047fd87b63be23fcd1290f26439421e47f78466466a3e3d26f005e04c41c547a78a4613623b2c9910b122bb239ac6790e03484c2f846439ace194431b45cf845e103422145bf86a20b122dcc3bb210d15d61dd91388ae70d64220456d80ae39ba2b4c4f1233114c616b9072885f08040dd43998206018c10990f284a30b7c16d82510c6d0a2e31a87f884333d5c7a9856f1db907162ef863882ef120c6d6414f8c9e18e20a4c215087241c42eb412f921224bc02c891100d201940bb8149025e120481f85b50d861afc0a781c5029e12040048911085e174410c814d0c5e204a10cc06524c23c620a7c0d3018a49ca097c177001224bc02c8911073204bc71e8813205205343ef91e70f4a14c2097c91107320a2c10c891102ee05341cc81490726035c06980c500d208fc1f188111eba04bc0a7821f0b7e171a10cc91102ee0e64145814d04320524497805900ce203c20486c10ad215ae7ca83951fb115a641680d701aa0adc30f86290c5a0aec3368823058a1c6440443998af615f4416428b829205dc1c98009018a019c0328063002637b47778f0107c610b415b82bb1dd63bdc01b830b01da01cc3758757067a0b9417692291c9108660a48177072624bc02c891100ca220c405857d029a3c04317889b07c640a43ef87a5073105260bb8393125e01642c984810b6a1b0c1fa82190ad6223c43e80591222034c0628fa3047e220414585af0ad205222b5c219029a016424085b50d860fd41cd87650eb224341bf85af2441086602c84810b6a002440982190ad63e8c407456b9222207406980c500d2019411f88110b5e201c922821f1d2a15bc742453187ea1b0c2da857287330e647d1887c874b0fd483843998b6a41ba0bbc0d302ee16d42408911125e0e94062823f0b260e642be85311f7623542be90290fd21ecc85088bc8a630f8c45182211eb90e9649788ab078648ea0bbc92f00b214c449783a5122205dc11088a31f7622f20bbc177018a034c11f83a500d2018c00e80130ad615bc6fb816d02823a522b5c0c501a608fc0328d5e8ad31dd43f190290d66226a298cfa3242e2282217c06900ca3b8c2b78f64874b0e644974177925e05dc1ccc80d1f76203a0bbc481125e05dc45c8fbb11a905de1cc89110afa01643548177074a3e8c45043a58902244406980c507c6228c11f873482ef1f843ac80d3018a485c11f8e1702ed0e6643d8fbb10f9088e2f2916c84330074009858d028105de0328ddd02ee3a640b88e9082ef05b40bb8ee4838b15ac2b485cf1dc1053e7fc856d1fd9016695e923f257a0164493412f80d201947f5856f1e0101660e288e1029e04bc488888700120e9440e894d0d3e086435487eb0ef61fa43d987df0ec61f843ac81c50d1e01a4032806300b224cc457894711da20042dc85b706fa47fc12a81290a62190c0cf87010ba2088c1cc842f07ee1bd437180770ae91c06400800900c6016421984350bba0fdc07a86f50dc601dc69b464381a6031410a823d100a10ca298c06700ca018c0ce82150a610e960a782191222221c35487eb0ef61a9c0e2806700c605a41108435065a0f8c84d81292472372a10cc6a11299085e2c98e96829f244410b821f0432085c4888221043e16fc488812f0b6e221c10b81f30442088c10f83a523fe04a435487e10eb20df402085d1042a1c740a787df0ec60024034806500c601640ce819f0b5e214c41e869f1096190c1ccc06900c60e648f391a50ade12e47154643885e0fdc37a86e300e615d615d8e0c874b1e9c3508574842f04bc44381c5042d08662d78844842f244435487eb0ef610cc21a830d03fe1f8438e814f0fd21ecc004806300b2177428480f50dea1b8c6eb91ff008201cc69b8d3b1d9235020a7d1610fed052683e8832825f05240e280d701a604bc35085cd11ce0e4c35487eb0ef6019c0328063029e10cc2188215065a38741d28f9b1c461f1c785414f80ce01941fa83c9075d04be097869f0012187c47d412f92221aa43f487b302921a9c0328063025e220c8ff81290bae163c10a819e825f221c48d88ab1222242410b81490d521fa43d98f4123fe1f843ac837d00821f7c3b187e70dba05a434780590ffa21042eb8219044620141cc839b0512053c09787010c5a1bd449186430a6a19e2402c3f511860fbc0d9890c8a6310d419682c0842f071447041498d4e07140a4821707c614c484d881a8a63052409491ff1115085e350893c8293071406280d3047e244406b806900ce019403182170d461a844b688e70b9a2274402882f044200247728f4f1ece) (q (ReplayFast.packedGroup 6 0x19ac1604e87a0460a7c19481c49d0b1a3c34a8fba9897312c6ce411f823e083a715c1071d0d389e7428e628e7b036439e40a38212028a283c5071fd9388e1ea8e2291fb0f0c47e4e2586b20bfa2b4c5190ad10a2e292828a8b9f0f142e741e383c648b2104c1d7245d070610481c089f703f427d47d588323ee2289c5131d7d0e7e02e839e835701740d5473d88224352163c515058d1cc600b87d48aa318dc31e85290e7912ae07c915885d3169c2a8424b80a6092a04fc2e9013d11de028845109ea11da253c0e70e611276192863522d1122e2458f57094a128424e8e268917122c71284ab094e38aa712d007095a3892245c48b201129369268fe8936b1a2c3498c98930f261c10e82211499261e4c389b4a5cb16242b090909e4b161479291f10f590cfe10f833e8f1f1e3c81050efa1de1772971c3e1207d48661e192cca227053488951c7829a3c6289ec35d046a111272fc3eb1cbe0dd2853c5c1227937ae3508f8b06de105c6f550a18c823c368e386aa9d6f0a747284e878a3e42823bfc58324311c0e2398ec68d0b3adc1d7448b9e1a403a144c3511d0d055e193902307d9028e28f8684801b038c019806f0dc61c0c3bf808900b607f428980a30ade429c00681570512122a1dfc3bf0f8e04dc84352e181be17043309070a5bf170489a52dd8cb6455249ec6a1076224f41da4cb18c7a18dc192867093a7274c2c0cc5313ae160465852db87920ef409f470d829a1c3296cc2d904a54b5e1608327864e0a7a96ac20b08514b4e1e9838925a31a3c35a52cf881e0a82966d29b0d854b2e204929b1f454b2611b92b4a58f4b1c569862f239a2bda952d2a50cf14b1e2bc8ae8a1db0974876417f80ba016c0bf52c5a20618f2961d2650fe14b067b68f7d072a3b9a95ecc5908ce322a95ac35d08894aa625c855682e705c40b98dc2844b05c4112529f825a291a94dc43f087a229c360529981320ba47bd5295a282123a941c019005204f2334c139026619a25a8c0552235276e53989db025a2d42939c0f9016949ae32786f0a4c30f441c4525b8d3e1b0a86cd0d90d85496628c84d8a3770f5c8cf45e986ce46ec2f4523b822e06f2752c04d1d4948be08b8201037948b607c8f9d809a02c2386c12d02fa1c341bf43c18782421a64cd14109251e7e3cf87b523f5312e6258f9d1931488631e83050a4a48b2909c02d05b60b84192847ea3d3133c89951db87aa499a3a6c74d0be5475e1698304a37b14ec33c51a5827246228ccc64f0d81447e329911ea31b49bc1c7514b86ce0efc09b838ca243086c8b951138d5e05f438787e88093014c02481a2a1ef09d444742a186ce15d41dd82a10879406e015801b02753b06536812d16952b965878b0b0a762b920c7c18f203616246584eb7812e019c1948ec09d13025c29191d69bcb3bfc75b816d1c3122c645889e08aa308342a84dcfa52a373c74481791bc9373e0ba816f1b9d22c645889d6a1e70aa42214f9986b210f2786cf57095238b2762cef90c6134d62f285df0c612b4669a8f0c86233e64568400f8622003a0bdc17b1d89439632081c48b9b084c2e650bf85a618f27a1c4cf0c7938be1008e2f2502045c7a150af8d261a2c1d850a18656476a087c10f072a1ce2394c0511cdd1bae1ec86710a4a18f2304c57b182d099601c84a90489090e1218037048a099439486ea851f0a3c01b8608a13f177c2fd4f9b820e1a0428f8f9a8a1f07cc287505f8212417a84dc63510a541c635f868b0c6d41be28583190df112262ff8488a0bf0c7c85f4fed89364482342c6850abd3eee12782e29f3712e42af47838a52125a107c20f02cd182684f8072848b03bc039400f811a0912005c5ff0a2a1e0c8498489001e002a303c6090c0d3d9e06f9175227a14743444f5f8d42105c360864f1e593d5e7ab8e290946402a7abc49b093e38ca769c389210e014c09e47a986aa378a302c6ab0f521812762cf5d1bea05d476f47658eca2bda720c991142604b45534e3b9c763b1271fce3f1da6138c7204e3f89ca137c71f4f53840605827a7c05708f53cbe02681429e1701540a14f0987e6082c1f64ef781fa13f47cb4eed86aa3bae12a82c48e1305b43844123824606ea081c103255120de279859b106d067e0d3914b033d242e485857b12293b9629d85dc9dc7024404a91e89dc3024404a83049dbb10dc7314ec99c86231a74cc097012a48ba74ac091012a0c0a748d1250c753a1620488c69ccf025c04a863c9cc7025404983f1118d390e04a80932319388e13a92669c3b0be418e83f30416037a70bc5df00560b4c1bb916d0e4e0fcc29281b909b1383604a80970e4d37ee16982c5060a03ec0584df787d61a5a6f1c27505fd3776095837e9b9714948884dc581fe472a6d0c4c90c6d35b686b8340851f090c1474d6583663af24fcc91b13f1358627880fd0a32156a69bc2d3235d34d6154843c89f713ec8ac407181de01c261ec19f057e0682549c5851995294e119905e93df0f3c77c498d840e080474f496d881243dc47a896d20ed18ce1f581250c6525b694d8fce929b196c31c4947866e42ba49ec41f02c124ce08c802e923727ec32d91550d3e1afc2cd89ee91fb103c8b248ed881210f2473c41715fd22f692d900a916f006488948b5809a02da457c255205922b632d86f0915703fc11c48a98a72) (ReplayFast.packedGroup 6 0x356471e43fb82ea0194031880303390566000823302b105d61ed800082b311140004009800201940318009228a0284097400981421214296806900ca018c00e80130fb6214444d83fb027620b409680091c7a0564369862d23ea25ac4bb875d0dba19e42ff8dd51d9e05d474643fb80020f6c1fd47db81421f6c9228787110d1f6e000806507b63fb22edc283060d12162ed80a1890a24e4000806700c60f3c16082550c52245c050902a8bb7121449c80010bb61f6c3fa83db0b251fd60348063097a118c31492b88fb7019c03182c10c52095481688948ec340b445947099fd63e542ff8ffa8bb712142ed86ab0fc21d643dd89171d9617cc43282550ec114f676585ad10d5121624285db12c614f412a887911aa0b144b845db8c5224e229ec4852326226a1fdc3fb0001121600083cf07f725ec47688d48677163c0d142f587a24a040c88fce8297052c0ff91e6851f14f48514263813a0bd20acc0671bc23a8a077c36925f1035e10f86a922e61f840ac871d1269031615b9188808712141fd4001808603bc000812f07ae164a039c0b303d5010e00480d7018a010c039828f11e61b4c2af8262851f23840008009008601cc38480ef0c5e0adc30f882512d6098c29689372052160c42287e70fd20ccc19d86dd0f6619e414785db0fb50a3e034806500c60a3c716856f1bd90a3e034806700ca1fd47d28f151f0e053414747f580ce0194001856f1ddd1f6e034806700c638dc7d480032025176e29680ef104a23842da89110442176a384c8f70c3e25a2369c61d0c3e23e2131c0090086098c30c862911e5098e034806304c612f423186ab0fc21eec021861f102d098e353807300121f6a039c0430012186c31688f28087010c493862f008603bc0008e3d07ae04ba021c9390c52245c0218073124509062c1821b222501ce31689388087238400086ab0fc21eec2f786a70bfa03bc03480630cea17cc2f882550086118c3fa83e306f60904196833b066e18c425e852d254a01cc3848809104e0b1440740738c820024033884100e61b9436982631b1121060338063200a381a120c6750bde1a9c2fe82410c611fd600083bd025e03be00480ef11d11f6e31888fb261e1fd23e1c57b218d03be00082b70c5a1f6c00088e107c2210407787c2902f17c44ae47c3924e238435587eb11861dec21a832d0f860b1448f47db8b5e24323e1cf6f10c91d8648f82c5118502b6056830689030aec6ca424180d2018c03692bf108903be10f891081a70fd4864400181a6205c47082411222242405091770fd21ecc07784811082087c0008f408903244448491770fc21d64032806309020674094813506fe221a240c21503221204443928111851206488890922ee1fac3bd80a100ce018c21a832d2472375a077c241122224248bb87eb0ef61fa43d980a111c2034c034806700ca018c0d28feb1e02386c7ca82150ade176c07782270865090624089268003034c470806900ce019403182411dbe3d6c7a58df5000238122b5c56b1e01034e24080d302d20194031823f8b2605ea069c0d3018a05a411f47098b062422240c4811c8d1a6e34d86b489031874313862b0c5e238406a80c500ce018c00490ad11e21d84160832d06ca1f0c44188590d321c2435f85b509011c2606b80d500ce019403186410cda19ec16987d10fb61d643bd837f1ac634ec6c28d8b0e1210c242cc62f001222fa3e1c62b11c218bc85680090c4e23c43b09051117d1d8612a85f30f861d841be888304ea251c42c530f80d2019c2f2865b1bdd4c3634a856305b20fca985c4091fce4b2a984c5250d7d4c1e94b92cca5930f6c96453058c6e18f4192883c9d0b0c8c74251cd81ba4c0a5d7d1cd175e14ec5d951cd8a6e15045e04fc3882e46623eed1cd15d903d6015801d25d21f7444740e981d239e407a8e6881d3039c0748fc29cb70b9c72d53038d7e10aa2d1c5a30a461172282c5d10a09109e0668e43084d22c60c788b08a27022c28953018d2e158e2b28563005d4bfe1e884429e17177c8038cb08d071a0c78585faa28f42fc292916c9dd70cb477550278bbe253a607c21d1485090e6db8d891a82360c29c824294bf409c67647a1981e297c10f8c708f030b4c18147418372159409345078a0e1e048a3450f812a1d02282c50501e6143c3d043e784160f9c09152fd81c6000a97dc0c701b6157a97cc40907d924ce031804712650eae1d58326a5ef1a2c31c52f5a502421c21152f3810618c2978c0470572449a453c6c1114e1b0a977c6a1076907060e081ea884b07ac2d78424a5db18bc2c941c18b5e0702084c1090abd4bae4e08c730afa271294dd2c715d90eee90b840f07764a6a974c3bd210d4a264e089eb18ca161c67d42d185a217b494452e780fe0b02749c3cb1d2549364ce8b4d0b0e2cca859c53b0cfd00f601e90b30da9420636187b30b6a3d021d2c7ad0ee6088484083a50bad48be237909e9d17081486c4dd19ba205d4745522d81220c0286ac9e314f604b45ac4fed802600740318feca00f197c8aa4fed8286068a7ddc26904ee00ba760d0671e15266e76089d4903f3eec40f899a9f7704b458f4fb993c229e40968b56947b088410d8a3c903f207c51c4f5785520c841804a5b843e45c2522c9fd136e087c4c448df9a4e237c54f4981930229141108a5a9d7f))) (q (q (ReplayFast.packedGroup 6 0x177c6288bb10b1e01dc2e191191b5e01840898da500161adc09785af0b5a16742cd906720963e2c6b886ed1b661a0c2fc81671d0e022c2268d5d1b0635ac6c48041021d002e000858f1762314406b80770226369488c8daf00c2170c2e08e0d0bbe45fc0e28dbb24f2169c16c82d7063214542ab8d7101be36dc04581f701c241bc060800b0eda36242008393053d04be0008e0d0bbe17ec136827f26020dd426b8fbc82271af4088c59b22fd01de5d880771d3a1b0c362872b204637248e991b5025d01de0cd8077189d035e6288bb10222035c2e1858f1b9a16b42ce859b08e63e2c6b88db31b5644742258d6b022607d40d6871b0f3608a42618db709c63bdc6a940d79b9a0004088812918a2010c5d885af01423a74318864f23da1b1435f90710b1e106420d868f09aa11f42d08db91b76037c88e83f31b5e145c0708d6b204615bc6c48c0b18ca296406b8c5e822331445d885ad08e604442ce859b0b1e37347c58db31b56112c188864f111644cc6dd9119204614446d78d89098a439c24441119b9a2ec474e80a118a216b4239839f0c9e1afc838858f0d1611f42d08d5d1b5636e46dd814f1b5e35c428b9023089204440fc8d8909121c4c0d643118b1e31445d886310d3e179432d916d24f2155c6db86c100e22ccc6298c5b18aa1c64188439f814218c2199c0012205066e2d78c5080ef141c1fa807708661dd43f186ab18b501de6e68c5b0a0e2ec420b83f50d521f8c5be91fd0eea479c2188077073e15bc2c78db880ef03c435487df0f4a010c5d8841700e214f41f18169066636e46da8571033611342868d43098a01dc3738794873f41342c78dae86670fd45d884170dc20e7c2838c51008616b42c787a10aae36cc6db83330a0a14ec629453d8b1e143e6e68d9e8a0f010c6044071808601c4604418382620e52038c50f00e209f481b40718a1e1ae45d88c510b5e141c35d9071209a16b403886a706d2010c828838f07aa060c4e085970476155c6b58db91b5e35ec6db856f0ba2317a287c0710a0e2ec4287905107aa2ec4038850707ea27048fe877b08620cb41628c59066e2b4a287c0010d4e2ec4721836918a209ac13d8d35260101c62838bb118a2143c34c83d7207e01c42c8450f8a0e2ec463d850f065a0cdc56c82d31bc5143e1fa84310eee1b7463d8c5118e619fc29d85ad1899092e32d822280e300041b4838b0712014c81f85ad1c8605a409881930aae44fc69d8d9d1b2e01c4371877d0452366c26b824b0b524c32283cc75008630341fa8c510a1e31dc29e89c307aa141a29ec53d0866086c2d78a5c8a7b1dd43f1902918c1143e1eb850797620da41c4919f05662b5419b8d8c872b000488b434f800209ac8db85eb260105d611e86e882934664864868f0d1605241f741418832198c36040d58bd61e9a021c04318ce05045d880d50d1e1a2c35b906102930ba431b40d5808603546358c6702822ec420486c1233219042958c691e1a0cb4823844081ab00045d884091fce0f744b6404382822ec42e080d502920f740214149800210247f3930b11da3f3c34791d905ae4be2021cbb108123f9c0a085c10b8603540a485b507b6165c0ba8d35069e00040a085c3176210242d7859d0b360fc47c586ed1ae218dc19282d902ca04fc045865b23a6143c14f8d6b056e0afc6ae8daf01c236240898d831a82010c4ed434f82ea317c63189bf18ca41a4972853b14b216c46244175a5d64a220b8c2c321c90526000834f0c9e466422086890d1649e43f640d58282170c2da8bb118de052463b8f3b218e085406a8fce829300046308bb108123f9c4b683df138615f41e389c318c22e040b2814d0d6635aa06acc6107ba0f0c1ed8b810b2e059497580d482832ec474e840924b61cac8118e9f236a1b148e988f5025f37342c78db91b4a36246d78d6b0ade0e545bf40d5938605346b540a18cb64872033c6a9238a46f2032c7d92379018e2c8903e80b31b7c2ee40218bca253200fc56f0a0d0076000813924e9004e7c786a8800300043178938801316449694001800224e40108013001218a423d40098b6204ba000c0090576002400e80a100b20acc000812f00120d4421680d500ce0194031801f072241447738f6d1bfa0b6c0b88f711e8e10e40eb8f7d2582425c7914059803a002415980588143050405085928283007412a805900c604bc1c8806500d307940bd4059a0a20284407401d927200240008351014201a42bb8629003a2024411880b04ba05d200ec069127212e43148009056615dc00980a1003a0504000835100ca018c8088de51222016436988790d521f843f487590f6614f40a4889c8a7b0024000835106be245c12e88750a7614f442e46d380ca019c00080090026028400e8141202210e41d792c10ec222e20bac0a1105a375c40540698026028400e814112720024000835106be0cb4034806500c612f46e7852d0c5220a44048823101619fc12e910e825f0284097800900020f3c0ba82b307211216159857487f70c5c97e417581420074009813c82b3160c88940a19222249c004800100ca018c15d82b3014248fc35487e90f6605640ce918700b205244974159803a004c0a190511185028600482bb000208cc4978fcf118500262428009097216642428009097215dc050852d02ea05641fd82151222) (ReplayFast.packedGroup 6 0x2f8a6ddc987079e1a9c30f8597001636d46cf4c3784f601541c849878c3e2f441b48e430d3e1a9c4c383d503064a04828858f005a006c2f39065110646d410491a0930f36e483986a70b2e246e11d8d7b130e30dc48d4db98d4e37326dac5850b16246a370c41b08321b8248fc91f20a135c674586c2852f0f543ca8d7084a70a5c1294d838b62360a6d9c215248d369635388b09b0708cc93d92c9016535c63e3802907291bb60d286ed041d060e1ea81832501358e28e851f24390b3e13d8137230d094e16782529a87102492d4b4996922d3269ac21d0bb931de28e851f26051e4e10f8ee48ddb069c08a81a48a631bb43c981af0a62037a63ad02305fd25ee0db897a98df006413492b2986f2a3410d8c368e83263487043e786ee1d02105c3e7041605160a2838a98d3319c13d826b18c5319e1c4839102721e52631c01d0f2a0e2a630c36920a2318496a906498c30da4828916907d90c6e1b5831a94ab295417f4c5f81f20c0a629c27d23b5314609f8d44832b06440ca843e989f03647d64c49838a1c9c33084d8988f046409e4c0d82420eca605c41d0cb21e625c0c27d111d2dfe13f826d005d2df620583ae8753032406e855c87430e841d481a295ff478c83a855c882b05ec4fa415d82ba10541d74ad9878a10340ae83ae95ab2f1c2bd8bca94bb46cc66946098c12306a52cc21f24d906860d081a300fe205252bd0dd211529567568302941f154c2a680de93d3032c06d823c928f251c65949db86aa0b124e1c6ed250206a471a49bf8b26367a4bdc5630b5525de31b863909b225c601682da92db08b421f425184a218ea1d1c3a307691556063908c8a9f107c20e81998a9e155406f418b8332062c1da496b883a037a1d1c3670746058408a838a92d332ec2c189e292c7485c29586f092bb257467c858313f925762c4857b13d125361e1835d0885251e2c189d892730dcc9474937882e47ca333c6670cca037a46ac40f11a924be20183c315fd22763508417113a37aa493c27b2295248e1b4905d079e247e13d9065122f4a04488c1170279243610e8ee48b7f09542df490986d20f3c8cf48fb89ae18da32fc3cf2415197632e865f01bd12262449154877337a41dc4571882e15c447cc8110dd923de10f88f3813a351a06ac64f01aa4662478c5c721b10526327814886233e5c413907081ab0c4406a470d843a15f438648e987ba2202412c40f0de20f14412844291c30f6c8b248d58d420f1442c48c38da60c0245fc87b0d8122e634f888091674b2400048a7865a0b1244ec34f1e59226e10d86d6912b108444a90768843084c7d68420912b1a6435e887b01b244da43cc34506a6037a271c0c920750d1e0d7834689c310e443c44df89c6225427084df1ce522567ef84e51ced138e73c8ff109c63f82443c6c31fca1b02432c6991db64aac43290d8907f20fc7aa486b899e4b72115c1a7034608ac0b3486581b619b23ecc3dd10c90c6e941838e85ef16bc2048fe708823e4411687d905ea4804345864320e50bd62048fa3219e1b02024c2f5009103be1ed8880809310247f3836903ee03bc37683d124c246d44768fcf25020bdc0248247063608bc11b8131041200bc16e84d710d5202e1ae880a816b03ec05a400180024c1a441c0012601158e00085629103000498548798002229a43ac0011f751546000855090d700049704865800225b242ec0011c550efe00083be90b30004966485180024b2a425c0011cbd0d86000836090830004962483380024632416c0011d1119a600086688bd300042f448298002447a413c00121611ca600087288adb00042b648258002417a411c0011ecd205e0008e1c901f00048bc480b800243c2404c0011095200e00088808ff30004822434780020d1a3fac001252d0d5e00083568fc700043fc47db800247723e3c0010f8d1f6600091748f5b000492b4231800208c23d0c0011cdd1e6e00091288f2b0004937477580023f1a3b0c0012275152e000854a8e3700048db437580020dd238cc0011fdd1c4e00091be8dc300048e446df8002438a369c00122b51a0e00091568c67000487a40df8002037a017c001005d1746327916d05a61a4c345913307e60ba435f45a985661a222d3c25500e115c61b48699082e46722b7c21f0dad14361b4841b01ee23d2283c36907aa467a282c33322d9131632784cf23d249e4128868b09870c8c8cc4489a09a185a1ddc6a107751176347869306d6112e8cc906d029d0b8e171885306461b02224c5e525210eee000840f24310e7e35092ce86230c8c128819b1065035689980d5029d07de00086a10775066e346845d0b4644d2097c1e71a7d044e1698f1d217d035e05b9215009e427a03bc5ad18d901c61ea90508087087c877400b98ba315c021800b0aee1a6435a83e113a5010e005862b001631445d880d70b6a01c408990770c8216bc07285ad18b2010c6298c0900ee3d046238ad30f6214ec19b91ee80ef283c52a83370a761cb43ec867c80e3035c03885b500862ec40cd807701ca30245998a5718aa314c5698f4104ba46a43d6410fa21e3de203bc19b00ee3142038c00b0d3231445d8836900e247541f783ed20ee039431940d798a2002c47a85af00ef16b428383f514ae31646298c47043e14ec02c400b98ae373406b86250016186406b400b81ae)) (q (ReplayFast.packedGroup 6 0x18ac2c78dcd045e186c312835f07a205a433a842d007224248e9832b06f6122c88d84730d7216b432390bd0726388470d8f011fd6003473d490986be19d4216890880730f440b4842d007133fe8438cfe807319d4340890880673f2c185806f006600e25ccca010b9a1252429cb991c0d16de0068ff886f7381c7d284a31f4d01be076834121ae01ba129c3d110a507de0fb83cf0b6e169c828859125a646441298bfe83ef10b41bd827d03ed33fe95181a298e31bb421f41f784a607da5f6c385026214625d1c02b003604f25cfd12707212e667cf849f1f492c3606480d90471007e7ba8f011ff239ec7f58ff5003e3f8a547c3d125fe163c3764a4d9c860da444142538d4e094c318491b92360d9c38c45f1891e122a2b6c101088914663078273a282413c94a419d8ada11441398478823f0e2c08f819c806b00d40198d44831742141b3869d0315042630e884d059e17c42ab81090d6a034428c868d0d160a5c27c846094834b5c21e485385724b4c0c98390807300e473e45f1a5924bec084903d0a3e3b6c2f882b3227241441c891ad032917c697d86b1088a10f40c8907f078217c2252ca4d10a63c7c70c44a1894a38642508e14894b12949384a098aae122a502c69308c1280688c91d31db5084688582110d85188e3118fe293d727ac67d821d14fd27e60a68b9e9387358c08449578a6e32aa484cffb1c363f147ca8e7b062e03b46b69130821304246ef844480af015c85448eb9a4233e42418c7090a723ac24d8e128b9b037484744478426173406e842a83ef2d4c61081f7088d1fee083855c8e330e241c5805320811c5618f866c83ef0f3c31789730e2a07dc69847158e2a18bc67f8a091746246c90247158c5e2ffc0248d30888f30842db84468cbf3f8c6de82b9109a188e70d849f1fd517c681e855f1f3647322dbcceb00922f42223d2411842111c1e789848747415c6ef42a18d3a0d9c2ba83d30542103415383a28b4f34ac1c8444787a6111c4918bd0888f0d4432f890904ea3794893432f9e0a3bfc33b8ef28653162c2bf89e685cf2c34696889b140909064fc8a00808301045c64151808216bc5cc409986521b02020c04105ce026412081510d561fac3bd8ac314822fb410f86d70c4a2ff2120cbab02a3054404c807104810b9e0a88a8f01310546020809916a61aac3f0875906fa41cc61087df0ec60e743f5877b0fd21ecc38e8af314ea37744908ccd20fa371c0a8862907f206b467b87171e8232d42db832e85bf14ec81241519b8e0bb40e840998132308435587eb0ef61f8438e8041048241cc0a88a971a3a087c21983f517e60f544e1415182a21aac3f5877b0fc246a45618a4117da087c21a83d505ce35d46c584e305bd054635587e10b4e46a204cc04116a6335c7258af280832f444298c210d561fac3bd87e10e3a2d4c82a825502a201042238ccd20fa371c1fa832d17a20c1c04c80ab03a206a41f78e6f0e31111e8398a74808341cc0a88b5318421aac3ef8763073a1fac3bd87e10e3a41543c3804104aa29d4095892119ae333412d907d1b8e0fd41fc832d17a20c1c04c80ab03a206a438c84470d9a1c540d6415182a21fec120415182a241cc147cc2119121aac3f487b314ea333465a821f051e15ec772862319cd0a3e10f8f3b24da002a0a8d07318421aac3f0875916a60dfc82a80410fbe1d8c1ce87eb0ef61fa43d987bb14ea37744908ccd19ae32d410f907d0be2096c2bd81510bae17741fb85b71912119414748058c52002a392c53b237a3b94396867f100a0c3c0f9872485070a0c1c789571cdf1a4c7ff4957850648341c788330d26255a0a2d14d0289397e1ea918480e309f40384e478d260db41b585fb08da11c401748538a0e09021d3c68f10a60e9c360415187f205441cd4e3d86c21a2271ac3d52415315e7528306951f314c120d24904810f9610d83e493ef2edc29d8bca927732248fd8c568b070d544004241971a24ec120827d184232d45e891890252160a120c93b0d521f843dd8cd713ba308465a85f304aa2f44839918914ea04a412049858b2a367a49dc6af0fc21d645a9837f20e6432a101d023058101ce0b291b52202031c101807290030bfc183902310010f965278221151d060e4c289f7127630d2071c3690305027e071809e874f0f94742411f874e047a568d2210c710f1e1e38ad08e73017c39c452f806614ba715c3671da5205e04888168fc7390c3f147d581b21f5270ec32d2531000e18b80028ff33f9c3fc4985949626141108a8a9bfb14e48124d83826a360a3bfcae915621dfc4c84d2b80aa449a48dd1012542058a2c1cccd171a27741108158876326942c18bc684a70ec412987fb8a0e2f42129c3b104ea2f44828825312360aec0564669814e1fea129c3b104ea2f448c483691c86186430f891b234a19a41298d2b0d3e220c661491b87622f44484891b19d52e162338dfd1709246e35388b10b26246a6fec9c9029a31fa6facf091e25379602680471eae0b026f0c4551bab015423d4dc988ce27226ddc467176d34ae428800b0d5234ac3f091f119512146428800a93db2d448ae911a894f02242534427819e109a1d8c3b119d521462bf858b13d90ec642883670d3e0ef414e83b1082e2f424c3c55f0a01214634f8987079e3b244288dbb2592000433286bf0b82) (ReplayFast.packedGroup 6 0x22c46cf44ad9162164c0598e5d0efe2c4224ec009079e18bc224c8b1137d0a068e58085008e0e42137cc6704de0a04631442b83ca4a021e9c9a5043a28e2150c091012e030c0688986844b11cc47c419d833a3a0a0c6ce3f1c763b0a01bcdc50b7100260c683cf006e00241c882b1088a08cc6e2418d879e00dc004813502721cfc95a8084806f002408f8591001200dc1e986b50d1e0e2c96982b303ca0632034c557093900de00485b1001211241e7902f085630dc150855705fa17e483384750aea0e440b1844f00d226f40e1842d070a00347198f19006e08940f28f6880d310ac00484490aea419c0b18069072112867078fd309463f420b9ce4902e6396224ec9c518ca2e0c18d91c6889304d4529442b801216c415080090aae047c817800b079e36f218dcc7b189a14ec63942fd8b6211ca150c2a1001216c431284728543002408f85910541047e1198135023d0a8615080090fee274c1e7861b0cbe002a150c009079e0e440f2922484a7474431e420990220eba0cec4ad09463a02006c00d13fa14e44e5418ba09a067208dd04d23a645fa051c2fd215501de2458c6c801b14dc2a089ce801300241e7807707220e243498047001a1a3c623819304a61cfc2b6919b1d920dac499811b099a134c26b80010ab6002c6e680a28237046c1e7807707121a4c006868f20a21a54982411b879e01dc1c880090e7e469a051cff51a32150466940778572002202bc097099a0a5a00fc79b20da18f2004c3cf001a015c48d8009014648944f7842b040a09f413d826b04ea1fcc2c881090d1218ac30d86510ca6193c8e9902f0da6122c03b89c71b9e04f408b811b004620a42aa85b30b56127400f407781464894004800d00ae0f3c215827513de09ec2c8827d04d6042410287f30c361a248e9848b0c9e01da051c00900ae0f3c00680a3041215d418d85a70316427c3184209879e09f4006805704f609ac13a81090412002a084c47308f2114423f802b0bd618f4192810884130034051844904120a842454449a09a474c4da86368543002402b83cf0b2a0a8421e86b108922e642498369228111261e784a4841309f410443a391de188a104c0a30012015c1d1818d0c61028e0048057079e0034051838920a20e44160868f224e1844306804d1a7e1122051c057001a18641e7827b04d609d410480a3001508262f2847908a218f4015900702130b6c09e92808147028c02b861d0b2a0034245904d0c164552051c0570c3a16541e7891b0746155c4e1817b0b5a27d2004c3cf00ae00341af835105660c6c2d3838920a20e4484f8693250a449c00d81090146002431840a386960d741af861d0b2a002c051848a821341342e9863e81474bec051882722a9015e1e780570aea49841b585b7059e015c2ba8ec924c21e541b583cf001a0424160818b151e08dc11782091d0e18c20c5c61d1481042600682cf00ae4984349836d06d60f3c8288351250a0a6c1078ec90f2a042400586310942062c245904d0c1618fa250c58f0213015c08492d28537427c3d087268213015c8c3819106a20b3c1e7905124c20dac942857506da1a4c00681090c3a48445cc88f9041f1e8431e4057801a015c912822f25920d7c16783cf0c56163c67f81311d920a5c41483331dd211fc32187ec8413197414d915509a6037a0ced1d30c7d062e2ab80a308fd015e135827d059e0f3c00682b300ae18c42c7818b088a08dc1178cff17da3b2414b865d08fe11cc1e8418b879e0acc02b827d0c620b3c006855725f611148918237052e197423f4057879e0acc153827504fa0b3c0b4800d021206340c592c9087a08bc76480af052e00ac107819d20f240fc67f855100ae11cc2d685c50412039c2508c6c81cf31b41bd8909124637cc7168dc31c1e37b471b80e70616144a491c4a31fd524267e98e331e32403c7a29017061639b42894551a07e17ac1178909209a1542484c68d0bd6122c23084d30f362ed20cec00d059e0acc0c682a703163b2414b85eb005609d41e7843d0c3a0424135819120fe2e648368909033a18f2484c3cf11f312940054853a03a33b2215c5750712414421e8693040a1fcc34492530c9e10aa141c2830956176a375c6eb0c711f8e85d88f88c8f0c9416d41f78c7218ec04b8332831b0f4c222400d83ee06340069225079e16e639f8390801b00340c6831b0aea07dc1e785b786be186c52044d18d721a921c2ce011f12128c7c3427380aa11e20c6c00d03ee063415a8dc522f906361e78385001a07dc13a862b04e6063421e82050fe6186c13d82a703ee10f400689230c4a081448d902f1dd20cac8e984d10b72373c005842b09160dec35e847309fe386c7808feb0b6e39ea268c13d005611e41e8c48b00150e1600681f70c561652163c473094909ce1af81f6831b48940fb406f861601ba08fc3d1023e10fa01cc4d10b5500361e881f7001a0ae41c8818d22f900361e881f7244a0d7c30d862b0b1e08bc67f800d0aea00ce1c4836b1481003600581f7244a06041c28131059e4b2413a80af0ffa418c153826b0c56163c6e6822f0c3618941af83d102d219d4216800d0126082c104871b0092100c3f184d10d4a27b41398853091600cc340851d1c1e37b47168e311c72382471b81fd058d00360fb922503020e1416792c904ea02bc3fe9063054e))))) (q (q (q (ReplayFast.packedGroup 6 0x38c07b849106d200ac8a086150a5211640a280d918c219c43158156834b31545498cda81ef08940ba8bd71c86028c071802d20a2141c1b48491003e16dc06c80f712f6132c0d28c608b6f00ac1b485ad0289132e5eb80a3044a05d472180e30a0e007c06c8c610bd6132c346846108d61ac42c744cb97ae390c05180e30a0e05d41128491005a0da407b897b25021d9c2bb905104aa01c422a8501099618bc2db44cb8b1e18ac97d42d785ae0eba112c17517ae390c05180e30056141c1b48491003e015c2658c6101b205120bac1750c5605d43168bd71c86028c071836902ea186c038801f20a20ae411286a52281089600584730b1e122c52b90dd0dd105d60518bd70b8a17c400f862f20a201c472180e306d20ae411291410d62125406580db02e908962ab82248c23135c23045f18b8a007c0518bd70922414472180e300560da42d986a5069e040a2e2c61d0c3e2f5c72180a301c601c4248802b005a41441b484730aae163c00582b90a32122a0d2c2b9034a081437645678b5a2fa2167c2cf19b515463358202898f187c005423f8d2a1a3c11f449184f6477a20ac68b079d04261c88389026e1a543478693021104062f584d70202171431b83250b7104062f284d702010a8613d827d04d6015c18d86930d1617ac1c58b5105421f1a18dc63d0c8e18da167c467191908fe982809709ae0a5a0e3d01d063506d684f87a12609042602b9304815f09542d340a3814618bc057827b003e0ae45eb83692502042408f813d036a0fbc1fa81c71376201c8b88cf0838f08ec11f40af973e028c03e801f038e02bc82889a8815f0e4411d80ae838f4bb405141578666193492f410986d24a0448885668207010469841018c7a401c16d40a38146390c46e40a38202028c8cf836918010406051810106d2247a080c59102020e441c582b906da007c4d4823b02c605ea080d2f1003e0402057d10102f5028e00f80af233e09d4905836901ce028a080d10104760122073c2812466040418340af815e18ac16740af815e09ec08481c7071604f408b85ad00561c64135801f04761644167861d0206159c0ab80c701b603dc97d82530ece472c24889d302f6039a081c61d04f604f4015801f047612742a8810308290b3e00f80af04f604240e387190b5a08ec15c82ce838f0da43ca9213030104260e3862b038e02bc13e827b04d6042400f85570b2218742638795005e124c1c581170aa2159c06391cb07a1154613e827b04d604245da84cd8572122a263c02b027a4b441c5449d892248c423e80dd04a1071e057827b016e09f41358109003e08ec2cc902f099a12742638795005e0e2c08b85511cf63d7479a81c7130115468178599047615442b380c701b643748e585f08aa3108c2a8460f8206188a263c23b005617ac09e928125ea0f3c26384d713e9154615c817b05660a9c1cf44cd8016007c11d80af04fa09ec05b826b0212155c24e84cd0b3218c42f28c470572183c24544cda05e166494092f51352131e1c5868f0d2a4a04904828105620a9406492650ad620f47ba8aae893b1cc40b1448d8ad649945bb43cfa4ee18da1cfd2650ad62682167c5970829094e06c80c706c905160de8566823f49fc85b83ee815f0e448938047003e4144051c23b22021644024c17b135100e624a90e90315007e00f839f00121274041811f093a007c0248253059e3b2414b8009259213341e7848d04ea02bc01c846b028a1a3c34f838b098e037405144c78fea10f41a58610828b21640008411082631dc26385008073007c02492c9059e0a5c246802d079e16cc2b1855101b6051401c4551a5921fd4860448d803e00241e7905d0d2a1a3c34988590002082c24680390aa216ca01cc5c10071028e06d84c7014518463fa80df0e2a10fc10386c4899b3b2400f83cf093a0b3c02492c9052e1844347919f20ba430401684cc8c2317ac00085f58cc2134c31b454b8fea10f2266c6b920da1fd4269854a892f16b45f34485892e12f20c0c693075e1e5200fcceb079e007c8289281090a100c0c04485803e390c24e80e30bd600b416780090c5e332495d8a4c814711ac05141a586d20fb41f782d7236a38bc0d2401f801218b424e83cf003e421c098888f04d600241678485005e0254067861f099a399a2e6c90b1255121600f888f04d60f3c84390f7090a41b40c04485893a0024242861f010617162f583af0c7a1bac22b8451075212f2242c49d079e007c8438191088a121400fc49d059e002404183cf04a6007c7118d8284a718b4004401f803e127476483cf0722482c167829704a600ce26b8be8803f12741678ec9052e17ac016800901060f3c019827525920acc21e844520da17340c883af15fe007c22b8451097900ce004849d01060f3c019844786a2187c0cacc75058100ce82e868f0d2a12741678ec9052e17ac0048083079e4b24019834b032a31c411780df09a64c120cac3cf093a0b3c764829720ba1a540ca8447041646ac5f445b985b61baa0fec1fd1e6d00ce4478009079e187c01945b79a36169e35487e10f7617cc66e456d857212f2266c5eb03ee413c33843af899a18f20c0c181054e0eba0c0c1810566110a2a5c5eb0c7d094e2f586370c7a0c9412940a38a96028c280455b8b5a346a2aac6a90fc21eec2fa8cdc8aa311ac26384608a27) (q (ReplayFast.packedGroup 6 0x6ac0e94159803e0f542d689af02b209546158c2d0b1240aa0acc5ad231204a46158b7b149208740ac8c288503088410d8a908207040c5eb420f8c5a002a081c103003e0d141494103841e189401983d507ae22c4081803307ae33c2081c20f0c5a040c2d785b10501040e1078625041e18b401983d707aa1664081820f056e0afc34091891746077c2e983d085c309ec72183e70e360ccc47d410380660f5c00f83d5041e0b84316862505760adc15582bf0856040a173cf2705ce48ea215c3690d4a32642cb902f2312114c45a823b03be10aa229d1890b2e40bc11d847f0926077c34484fd0857201c001cdf91eaa3dac7a68f651ec61f2424f800288530fcc784923a85cf036416e8f0885c3186c107429380820b84019420f80660f5c00f810317ae00cc1eb820f1a66083c173827d2312007c1b4862903ca00cc1ea8c2318fa28342c582930b5e3462149ca0d00aa2a842159120841f0b9c0f2827d2312015400f85df06d20a4c1a28e0d0c5200cc1eb83d50852114c017820f1745114e2ad906688570fd448883ee8853015470686ab0fce1fac36e877b184e10a43d0802f22fe11b43208f7915b6481c573442986d204cc08b83ef07ea10a2173c01f00660f5c1738102885310c421983371332086c50f42e797ae0d1417384238b5e33221a2c369003e09d416982c5068a37d2149d2d905b20a4c6fa42e780660f541eb801f05760adc8c48369023e08ec40382e7162234cc622839f866e35ca173c80704761aac3f087eb0ef60b9c66485ad116a46a46a38d731abe0bb455a42e795360b9c620436589b218f21abc47d221218da0c5c9b503150b861eb8d308503002c35787e10f7632748fd8d1082e705cc93182ed107d09ce42982cf201506760ce8dc2845711f424e802d0101077e5d1827281474a1c1b2407b93d2377a03bce87036a01ec16040378c56301a019c0a30066390c1b48c6920e617ac01b80770c6e117c30d862b0d4901de01980a306d241cc7218c69006e11fc94091a320a209f400f82b305720a9c0ef862f0c3a11cc2ab859113a608ac13784950b5e01da137c0dd1ca9077e0199051054e0ae415980a306d241cc7218c69006e11fc940813304f609f413591a3003e077c318859311621a9422a9141097a0ea4115923d217210a2115c11f07de075c0bd839e82170da472183ef0a6207740eb810a83bf187c28c84730aae16641e84037806e00cc051928106d2007c316861f04de077c1f74037814600dc315801f0c3a09bc2d8822a84df44441958e548457028c01980370c56155c828827d08e6187403c82a705720acc72183692502468c08f801f07de14c40eb8529094a16444e9848c806f028c0198369234640bc2cc9281023e414413e8e4318d20ae401b86810b6210ac239817b1b7a271a01bc6310c16181c2d8845305c100ce051803318d2025400a8023006e07dc60040498c3601220bac6010f7217ca0a8c54115d9051634a8a0481cf122c63c4033980200dc2f580330c6d00de0518037028a007c0ba8c69004a0054011822b02a2039c30e8972845702540678529224a222c3c14175814600dc0a2802d08b605d4137862b003e08aa137c88b079e012613a8e23009105d601b81750c5e14a430e849482eb028c00f817504570544107c5af1a35079613e909e82eb00dc22d80a3028a14a43058cb0828b025c22b8c6880e7484c1d74037806e16c40514037806e18ac03940e798d2413c067867280e700dc31380730146039c24891a30d2a1a4c1b5836d0c5e11cc2308357209e0254067863d0cdd039e01b862f006e189c05182fd006e187403c82810aae16441e840798192032c3384037803e028c01b91a30d26388c039836b00f20f3c0a88c0680f3028c01b80792346499c1b68135057208aa03cc0a3006e468c349869500e601e430f84b507b211847338c6880f3028c01b926718a60bf422c40498c5a160a01bc037233e1a4c34a82750b2601cc051804901ce12dc15e84611d2a09ba024d20b220207940244037803e028c2c98423006e01e2040c5eb079d00de31686810c4a40bc239800b0916051414083910712032406381330d2a1a3c41e815f006d01e603980a300f2187c1ec808100fa12dc15c83890d2a1a4c1b584611cce318a040c0790c52164c040846311622fe47558c06810312f428f808080f3028c2c980730aae2ed40ba82b905020e441c480c3019201e494981330d2a1a4c1b58c6905b6083c2304175803e122c2399067186e17dc23a904b08a6301c13e804107121a3c0da407380e6028c315809718d218742564073814601cc9338135012e31a42288525099605140ba85590fda01fc0d344cb8146025c634858f0c3e18b4256c03307b111662ab800b044b0ae4252407380e6028c04b8c69005a426c3d4822524150b86504800a844b09d4145815783d20c120a2c56d01ef133400540738146025c634802d028a149407b81570c5e01cc0bac68101030ea430f867080e7028c04b8c69003601cc228856d097a020415e84ac82af028c04b8c69003603dc039802d028a114400f842313a62ed401bc0370d02155a0a2c63505c100de00f848b246600dc15e82ad057249942b58e5d155d03de976859081472f5c72180a301c605d4283801f01ee11fc63080d90b6d03de0ba85ad003e028c5eb85071c86) (ReplayFast.packedGroup 6 0x3d60fb8095066623ec0174003804204041b381cf0d4e007c7af86a11816193c8f691990d7e107c094825504d609ec2d4828d073206643198683141e03d4417822b0016465c15389391146165c0d580028253223c080c6a7003e010409481cf0042007c02081010526040c32785a904f61a9c0b0847f0c5a154c23c800b0456472c81785910c450586170826b0206020606a81610d16020426982a5029d0b8613581030c9e1314170814f22661a2c198c59b0d7d0b8632785a923a241b406482e121910a4e0108103003e01040e7905108ba0e22114d02f13090586327822901aa1a243459285029d04060108103003e01048f681cf02c2073c010801f00820a4c828810323da193c080838d026e04c40fb802f20da4a1416d921321921a2406482e18c5a3e5a149c021003e01040e786a70252040c32785a904d6007c08091a31cd60a4c17080d50d16053c8e8906d01b2432415c87c50dd10b86327854d054a053c3459199221a1afa152d1d120da03642e390c8852709ac14984d701010a4e13d826b23da1f1a114c0d524b210520d0d2e701bd0586014802d06d60e52080c68f0d26112a066c0cd084e399c0b0928c816f0a9c7ea4021820233ac0808021039e470c0d083b1016d068601086a1016e15dc0e78791124e08a412c81a084530d9c09882930719068656a80b6820304040e79051016e008452e86a1082e3c3a080c0b7034225a408081a117d104060108927034202dc0e786a7045209ac84381310202025404b80cf01a244940fb41018aee0efc6e68083020106860d08da5016d06860e78021016e249c35381a1111e09ac843813106ce232c350828c8527056c49c82a503450a36199802f08be18dc31e866305b5068649387910d4215dc1b3801f0b9a223c135834f0ac604c40ad81a12061099681c82c08453223c01040b7816e00841b381cf015e0e2205bc02106ce073c05b838925d204cc3c882a7127902de05b81cf045202bc82840b7839e008405b82291bd63e2c0dc8e2a84532f2400f8228816f008449380b7039e41449408131015e09668288e4306ce2272114c6a90b5a07fe5e98ba70fd21ecc5e58a390f262eda05bc0210d5e007c4938169039e096435387eb0ef602dc6cf8d4d0b1e4aa425d84b51b3a34ec6cb864909ca2ef45e08ab70ade2e92010c1cf003e0104353812903fe008456a82288043040c34f865b0bca3a640108c690c2e115c96e4229803e01043538129039e075e00f80410d4e367c31884b9097612d46ce8d3b1b2e0994371877d0452164c6cd81d70922015a12fc58f1b3d00863c2802083ff007c02086a7025207fc12cc6ab0fd61dec2d68be5157a2ea451d856f17bd07fe00f80410d4e04a40e781d795aa367c9548d9d13ee2f4a0eacdb5098d073e00f83bd00820f5435381291162073c0e9c5af1791073e5d3823b0d4e164c6bd8a3d1349035632780d50d7d060e2d68bc8825304a40c181a98206052420d8e430832193c82885a90332002c9408a0f0c360da400f81cf214a1644817884d0351073e005864f0b52295c2c7884d1b9a06a415c86e8835311cc3074183856e46240818129030616bc72181490832106c0be83d50c9e04cc09c90b5066607dc31b82d90f4222c42c981a9197d060e0818e430252052420c841b02fa0f541fa864f0b661f8c0c182e12311060e1ea85931162007c5d18dd5039e1aa43f5877b086606a40c141cf8b2622c460e81a99ad636ac5c2820e82fb193c507925482530da409490a502fa11220bfc5eb0d3e196c8a082a71bdd05f60628129070e0da4852801f02fa257461181cf0366075c0ee85930d521fa43f58d070e1e1ecc3bd81a913be08847b08e050bae177472c8f4902fe0c340ff8509094d06a61fa81a90865073e4ae836907de0fd42d786a90fd61dec2198d07035308844ef417d82520da4852801f02b205f40d98aeb066e22c42c9848082fb05641b483ef07ea16bc8018aea82b316bc60c412982fa0564828827b003e0da4940812920a209541fa83ed05860fbc0d481cf03a6297c0ea8d9f0322333c53b821f1ae9075652f81d483a709648168e0b22f61c743a2901f14e224d458341cf86d20fd448b83ee82fb0da40ac83f507de0f5400f81d304be03141b483f507de06a4094828d07ca25748fe915f0e22073c0be8a35029a29f2146c98913fa24d44ae915e84bf0da40ac83f507de074c1ea80c506d20fd41f781a90252097c458915f23fa1dec1468a6f0436073a146c93504421b5c509425f916247f43bd8991130615bc4eb41d3803e0f540d481d3249e40ac8af8255231204a44d68c1b1e7e291a0e9c9b303a616b4616415982b2097c8288255205a382c1468d1f12b62a62146ce0b22e647f43bd8431066e2c1c10f8a1884bf05648288255003e096630481d5a05630720d5d02b0305056600f83d502b206ac0ea83e504b106ae0d58a4504b325748b941d58fca45c4801821b142d06ae801899514b625f20acc01f07aa08ec0ac81ab04b2293c5678c39182a08742c4809d22be07546a381291d9a462212cc6ab0fd21ecc60d924f1822243452341d3987e060c61a8c130b1240cc29d828c835726dc4d8898f12fe26cc4d089ab0d5614ec04e902d0fc21f9c3ef921f108a095412f82590e3a1e7436e876308ca0ce419891891efe46f41cd81290a22))) (q (q (ReplayFast.packedGroup 6 0x11cc0058dcd0b1e155c139407780aa482c010801f0c4e09f431485df0c4a079472f904b20ce1a54347858f00ee028c12982bd020a067a03ec23b03ed008602a82170042011e0018bfe80430084115836d027a011c1b3816300aa000c00f823b042e164c0bd89e0804308ac1b6836702c60dac349868f0d2a0154001801f241611741499305012e135c0178173042e18c403e802082e7000c00f862703ca012c0b9429380aa085c006428d98921144393428380aa0e42140c0c7019623c2115c055042e01545e4919f050208ac17082a70e324bba140c055233e000c00f8c2519da08ac38c823b1162164c4f0828115ee05ec19b82b11ea908ae02a8388842f18bc031420ba5060b9a104caf7191a027453c420387d2134431f4099853e0c9c04c41f79372265c4e8898b11ee27fa0ebc8df11e5073e1408d7a80ab000c02a83d719d106ae37d90990d8106662cc902f1d2d06068238d7082e708ec4d3816182c622c410b405587ae0aec15b8161058a000c02a815d8b5e2f9a02ac2bb056e058418383bd0206060475291e503020f540b0815d07ae2e8c6ea82b700a905860b085af077a066488288b5057e0aec15b83d507ae000c00f823b1162164c4f0817315ed06660b085af03030adc1de838f06da0afc1ea83d70006007c0b1802082c30f5c0afc003198d05760f286292559042e00d80190cc6198416d8364804308ec458821713c100365f380038006007c87b8041020600342f2869f0cb6187c01082a9091100860018275003e43dc020800d0c323b8c081861b0c3e002c01083892416196c96e85e50d3e0c1c6b08477009a1e5422b8617055a1292010c003003e43dc0208103001a179434f865b0c3e0aac244400d8006007c87b80411dc609d4353800d0042057c0ae83892416058409b829700ae060408582f90c6211ac0a284b30a01042e0b0815d0042057c00686a725e6042a0b0c15d0d4e164c353851282bf000c00f90f70082040c13a864f06aa1a2427e830682bb000c00f90f70082008413a82bb058a060a085c00321ee09d41018de28043000c08586a7004209d493384488217000c08583550006007c87b804104ea0084905810b07121a4c347869520a23b8c081815f026e0a5c2fa88791792135c0ae415f8006008487b86a704ea414400688b103ad042e010800321ee09d418385511bc5008600f800321ee010413a802102160da48c4918303ba475a085c1d3004102be33086368043000c00f90f70082040c13a8021015e193c1aa8c570d1102be006802107aa2e8c6ea800304ea1a9c02ac5930c620aec15f83071f3a3a9406584848043000c13a838f06da43dc1ea816323121a9c00f82bf116208ec2c98e971349004e89686be801b000c00f90f700823b8c0f2800d08da11c43ca919f057613fc2ed400d800609d400f90f7008218a40f28625001a0154009905107120dac1b68e870f4245fc32080af18a6042c19686a71b9a00820aec5c30d86082c2d5410b84ea3afc2ed40af803e000c87b804103ca09d4006801307120dac02a836d0f4245fc32090510c5218943538801065a40bc010c6a90fce1b7433d8bd28027007c00190f70082079431483d50576176c0f492ac801b000c13a801f21ee010431481e50c4a482c71a82bb05560afc82590670bb61ca400685af0d4e40bc020917f0c824624009400da0ce176c141915909f6031c0af85ef05ca1a9c2ca902f1d2e272412189de8007000c30c80031702000c13e86a7003e010470681e50bbe003423684710f2a0084828918905564b64017811702320fbc26884f30c6d008601085b10019008600f80410006079400684711c1a008423682968043000c006801f0082177c0f28021250613cc18d4021800609f400f80411c1a0794006846d08e220ca006c00304fa007c02086250bbe18a40f28103001a0da4828807123120aec15582bf00aa4b6483392ad227e1e848bf85570cc21ae4085400d800609f400f80410c520794081800d2096419c0108139015d00860f2827d0c52412c2ef838f0d1e008431c906d0d8100861c7868f0d2a4c14228909b0cc216bc1b2400d8006007c020802107aa18a40f292ad0006007c02080d704fa008415f82ab0576177c31481e506ae1894353800c80272f940058013177504a66bf800b1b02128c69c400d87aa007c8338163205e16542ab823b1d2e002c0068385033a0dec2508ed51ed238cc0e5852e82031adc3d386368043000c13e801f008218a40f281032096419c010838d00aa02be14d87a105b6198c8bf4021803e0104001827d0c52079482590670bbe1a543478c370369000e010861b000501fe2d682e68007073c080802100063d7c82882550c5a1a9c6e685a68007000c5e8407384120fba001c07f000604a403986a7205e02ba03fc62d004101ce0b08003020204a412a8021039e1a9c0398e4301c617ac23f82d70ca20a9c0ae8a0f01be01fc31691d31b9a163c2aa846307a101ce13d826b003e0a9c843813100ae01cc1e78427215d058609481010f2209ec1358021033204c40b08e4301c60ccc0fb862d23a611cc0d585b283ef03d42d941618042000c094826b04f607dc32982db033204c45f488d102c107de0cc81310252000c13d826b01ea2fa20d5c5630c21066608081cf210d01ce1998073005d058601784d71081) (ReplayFast.packedGroup 6 0x7e32791330c6e1a2c01b401d80ca3b92006c73d23a1000e00f8003001a0074721836900660ef414e8ef5210e223c473811504d609ec2f482250c3a346a019c00d0c3a040c019800d0d3e00741b48e4307aa141c07190a509224144940802d0bce05fc52682e68067003401980030c3216c430f861b014500ce006861b0066003430c80030c3e16b4051403380660034081869f003a0da40018ba320921a5c2f28d148067018c00ec00d0c3a04f2006c01d07ae00cc1b49051250201dc00690830266011a006c01d00660f5c828826b06d246ec940800d00fe0074019807700aa1a7431583d720a209ec1b491bb2502390c006807d01c6015c2f5847f0fae32c403c851f2452140203ec01d00ee00cc1eb819f20a101562b8879100a901de00e83d700664a0482883692376003408188a500ee45a42d885ad085101de00e83d700664a04081850d223a40fc82882b30c5e189c0058a010c5609541b491bb1c86003400f85b10b5a164489b80e3032211fc32086bd183201dc03e8ce102ea32da03ed1a90fa23de40a8867880ef29c46658cb319b22bbc10f8337043100ce019808100ee01f400e869d06ce0f5c1da8185236101de019801d0c5e01da040c01d078200ca03ec2a7111d00ce019801d001a007c081862b0b5a225443240778b2246c2019c0330ace0032019c00d00ee43dc00e862b07ae18bc019903e80ef003400e83d70c4e007c081862b0c5e40fc34c8a0100fa09d48dd8ee30b5a482c1b5836d0b2204dc0c9809900ae00bc1608145065a118c5e680770c822f94380867a80fb007408183d7207e18bc315800d006716441508108803b00342d88033003a0154001855b00190156447827b077a43dc1b486a1082e3e2c12c811d076500760198055001a16c41b4801d04ea141c316862506aa467c8c485931746002c0ef8307057e124c038c4fd0915007600680330b5a16c41b48e43003a018c173820b005a038a031c0c525010076019810300aa0034721801d029206a420d841902f90156031805500660da4006807104ea141c8eb9183231202ac4884071801a16b400680331c8601f4071847f0c820da41ea838904aa000c038801f1a2e30cc582810f1a1d01f6001800d00660da42c988b100fa047c2d68d6b173633cc0a689f280fb007c11d80032502462415a82af0fc63a5c4cb898b1372282c4ff821f073d01c600e8063800633a200ec03304fa41440068e4300c601c41b481e50bbe11b423882ab25b200744888c4707de1344279917e80c709f4723838e80ab16c400640498c9e47b45078e3c807311c42fd40378356130c0094033801a000c24b400d80aa003401b836920a24a048528133007201240238032809300e40068055006e414413e8369214a000c315862f00c500e600680030b5e331a01bc00d00aa00dc01983670f224ba44478133008e00e201bc037001a01540248275233e482c1b583a702ad01260068055000600e4313862b0c5e01243c8806280d34aac33640498072189c317800d006e0bf42d784db0d32015481f801f0b22280414091a324ce04d424880b306d60db40a282b924f6413c0c0403980062ffc01bc00d00aa000c00f8049006643dc1b38b810f224ba44478139026609ac0668333006e00e43178c06807311cc2ab8591007213340238c5a8093003402a806923da16bc634802d009211740408388809343dc0244069801a0154001806900fa388c05b407d80d2003402a800300fa1e44031862f02b901f6001807d001a015407b91a30d261a3c34a8491026a499c0348003003e028c15c85af260a0a0403b80971ffa02cc331823124f503de0348055000602de03e806380c6028a03ec62f17a901a600680550006189c13e8b810c52314c458859718060e442ab910100d240747fa40478d3a02da006c047000601f4759800d00aa41441b4919f00fa419413d92811222390c0af81b90e36011c019827d000634c434e862f1bc2450410b855701ed01f602a804700660034828827b1c86057c940836900fa1a741a78131033d01f6023800319e1011e02a800d20a209f4023800319d20154006905104fa0da48cf807d1ebe06a203ec00d02be0154828827b1c860da48cf928100fa038c09885eb09ae09641a781f70586007c0018055001a4a041b4919f20a2095413e8ecd00fa073c6128d9f14be075c101d2c71615073e6128191039e075c57b41f787e6080c1f641d7a03e1d1c3da85f319b5073e54f8cab03ae2c3a03ec01f000601540069051184a0da48cf8ecd0b2608ec45881cf00f9057e664800d00aa41440af827d008f18ac317903f14020ae423980470015003602a800d006608ac11f81f7111e00ca11fc055001a421c019422b801a000c6034175890605d2112c563084e21f210bc185225507de0cf82a70d3a0d9c1da81852435067e34e83670e3244aa0bdc2cf001505ce14a82990b7100862e484a48027193c0099198801b04f4313862f0016015481f862b00424aa4500800d08e6064c252413d80062f52023d2a909490036006801f00aa482c09e80470c5618bc005847305060acc5f98dbb17562bcc5fe83371b1d011e0068046827b09f41c840779db6108483b400d80aa421c02a800d207e01dc317800b08e618ac9548a01044a0a0a006c055241600840068391071609ec349823e8147)) (q (ReplayFast.packedGroup 6 0x37fc869424f940e47d454e42438e26230a11fc3511a7e31bc3358a408457488c8ff8b4e844b0d741a58e2701bd08667258b6a842f267c4c98e4b13cd082e2f585f483ff17ac1d741f78cae1d820f2c0dd1e15077e0e1881e83af070c4cd41cf8126212a0e5c0fb102d06d63dd81cb21da06d20e5cb4723f6002a0dacadb23f62b9a0d5c2d301ca1caa0d4c409059615cc4c686d30cae03dc4a841a7858a475c6ad80910152064c3cd91470d260ccc0d89182833f229c859419da4963e6482b80f90e25064e169811307e24abc292834683230fd432092ae830b392c57c416188ce002a02ac619009718a402a9073009501560c2909f0bbe0d5c35380550322155c0a28dcd02c21a9c28741918bbe1a843278637106e1afa0c2c4230095057620b8799117e0c941f6410b852a4b6207ac57f15f5012e039828f00e6012c07a862515aa07fc35740f5826a427a025c0f50096000c3538593116204fc8668d5c81eb18a4353858f1b9a01541e48d9e809718a4353804b0c4a03d42ef909f00aa0d5c82590670aae40bc2cc810b083a105c16d81850535042e001807300961a9c3128599205e155c84f85df06ae04fc11d80d7023a35ec6a98d5d055a0af415f81cb2585012e02a80030d4e057407a8629213e105c20e85df1d82412c833810b05b60f2431e829b0096167c1d6833a82bb18a40ae41878c6e168c363415d8d4e01cc07a80550d42466484f85df00060d5c760904b20ce155c1e48dcd0b1e05740c38695036a012c0d383a109c609920c3c0550d4244fc0c2c04b0239057602a86f3055a047207ac0730c4a18a407a411f833618da07acfa10d521f9c36e811e816308cc22240738c5202c467b861900e602c402a815d016201cc07a832d0d521f9c36e8ca9001622a4697415d881e1a84378831f06be21ea07ac35f00e7186403940e788060f0c21e4073816241cc05880550d4e163c03982ff060e19ac1e180f50aae23f416083210806110c25585fb136a039a07aceb11f32100c8a14073816201540ae8bd106de100c8d785bd00e603d4160415d8786015207ac3c50886061c72840b18d4e18a46e680551c1a02c41dd84228163427c31485df0c320d5c31285b301620af42ab86a70b1e0472058d09f0c52419c82586190c4a015407a8d3f11fa02c207ad09f0c52419c825805507860574156804b053603d419282db080639442d2844282bb1a9c314909f0bbe189430c858f06ae057209ec40f0d42216202ac19300aa04f473a8191213e18942318be5030a1aaa09ec13d032741cc02a413d8322064c31286290d561f9c36e813d1989064e7068055032616bc314810b02be102411a822d03b603348359060832733240c8c5af00a906165ef8bbb02671f9c36e87e10f3a04ca0c0cb1d16a62d1c0a4c409029105d620480b280ab1894314817519ee05d402a80030aae339c5a98185001606042a08ca0830b002c29c8181a3fe36741ed90ca82ff2d8c2c28b3682fb2d4c53391f5139905d60ba86290d4e14f20bac6250c52427c30c86a71b9a163c2ab85df06ae058615f811c82a305442c28b34821f08bc11b810e82bf10248618fce82bb155c08ec00b1a821ffc6d7405580aa16b4020909f00aa11bc921811c82af0b4c568411d823a010484f805508de1a9c12f411d8082047402a909f0576055627f830681630144058807901e90156020909f023a04d45eb86291b72010484f811d026a18a402a41359bf601448eb40558c3218942ab8041213e118c35787e70f1a04d4020909f0d4e000c70685df023a0b940ab904b1d0e0154025858f176e17bc12140558b1e412c83383791d82158c3d080f51106015435b85ab037608040638c3d22b205541f181611cf6152475c81cb1eb9055e08e8041213e0a341698bc882a32d742bf8b38823b1864312811c827b002c6408aeb1bfa306208ec11d0d4e04a63148dcc823b04a402085df213e0474237835708c61abc3f3878d0dba054409e8dae82a301042ef815702ba19040e29279204605420aecf790cf230242a08c1a82a3002c6c48daf195e0544660415795da2ba45698f7315e104a6020909f023a11bc353858e823b18a43538041213e051423192150bbe0d5c8258e87023a04a4645411d823a002c6c48daf18fe321c0a8c5ff1e0d051625a858e827b338465b848318b104e66708cb718b204de2418d98823b1aa43f087e70f3a1b7402081370c8245fc25f84e70015042e84f85df2096419c08e866302160b6c14d41298d521fa43d98557027204f415d82bf0016128409482ed033904ce3de91bd097e04ca09ec557001636646ce853711d504e650d8b09159e296456b4137a40e002a09acbc117de2f6c5fd9021176504ce320917e82630ee41f7411f984e33bc57c8c8f1bfa317208ec1c522fe0b6c06e922a822b031c85c410f9c1a0332084c41f12d5040e3278331226503de28f851d0d89038e174800481a7132406f40cd8cc6198406f40c5a37a480c39640b78aae3fd2059c24f05c5028e20892a68103087c2a085850bb901fe06483490646295418184fd0d1101f634f865b06624b7203bc69f0cb64b7405086c10a46104c2e340658a464b72031c64f2332432434592b080af2edc5e98bcb07a63b9202ad14f02ce170c2d5404795fa02746494037816a1b6434440339e82087c2da80d30865) (ReplayFast.packedGroup 6 0x26e02b8c1080c3015c0208b2b16822d0c511821f0d562c743f5877b086a1b5c19682c51549004602b807700060104036902d08d2119400886ab0fce1f7c36e8763073a0184725825b02a205f40ca86ab0fd61dec3f487b30fce1b743f087590e3a37746e3821f22c241f436886cf0d9a0fe41fb87570e2e06b40e8809b0daa139437c91bd0a2e17620caca131472067c53b417d9c961aac3f087591796333c537891315da377416286cd065a3c3442286db0a7e0fe483741519836308c5d3819f1595018602b86ab0fd61dec0208b2d163e2d34512821f086a0cb41628b550dae2a9a008c07700ae01b4233800b205a11942348b7902a21e1c0088a2f00c2087c30f8ba104e615ec5c940618c3e2e72008c25b0d561f843f387eb0e3a1efc3bd8b89145e087c095916120fa1ce4302860300c2145436880110ede1e2491387c3090d05460018b19162e288410f815104e501de02b8077000605f47258195191e083c02b86ab0fd61dec3f487b3008206744ed81a9146d0676570819d142106a635587eb0ef61fa43d98041177a06762c28032832b015c0208ac913b62e920c0c7e90b0a07220bec04116562d0451186ab0fd21fac3d9877b168e00cc2bd8b3c82a315ec58940778c5a452400540678b0a099a02bc06700ae015403b861f03a901de13580670d3e05441ed888100aa015c051807706a2238496484450826090c332921d0b822f8203bc26b00ce054402a80570c360672033c05500ae09ac0a883db00ee1a84440806702fa15ec5ec417d8d4222045f540678de219041ed86a1110205f45f58bf500ce2efa0bec3db0d4222040be407780aa015c0a8826b00ee06042bb83db03c606542c2857b0016020c0d48bd883c7015402b8003169d0756549800a83030154135815100ee015c0c0819d87b61aa43f387e90dba1ecc0ca819d08123f9c4768fcf25920cb41a58215045e037c2eb85b50d8a1904330867b1a5106765fa827b177d06565458c9f160e2fac04e88ed016a35320c0c05504d6054403b805707b60d7c4768bf315822efc51f864f013a00dc6a6417da4d62fca0a8c05500ae251c001822a80fb1aa43f0875906fe000c9114077a5920f6c11f405784d601dc34f805700fa0f6c30f8881246d01f602b807703aa09aa03bc6a704d6015c03b819d00aa23f40ca88b080ef015c135817d00ee0f6c03e857b02a20604350888117721bc432083db0d4222040f1825d158a14ec95241e3a3521f448de8bda8303054403b826b00ae01f42c2800b010615dc0c081a987b622043479061236a4adc0d1418180fa054402b857b1c962aea0a8c00300ee09ac02b807d0af605f459e80030af60f6c0a8840911da3f9c7e792c9069602d411780df15522d7c51380f71eb10546001857b164101f602b826b00ee05441ed81810d42220403e418184ea01f420488ed110202d4347906125f246d481187dd04ba4b041268a3282a30f6c0018b5302a21a844408b2482a3000c44983db0aee2c9420488ed11023f3c964868f045e41840a88225019a46d404186c50346170491d407780aa01dc02b407d9c962afa03bc00300fa01dc5a6417d82fa060402b862d001615fc2c28e4b15f5060602b826b0c5a002c2c2829282fb078c02b407d8b1215ec001821680ef1a9c725876480af06041a8826b0482015c051807d07b6187c96488e1088a002c20982430cca48742da85c11e4a01dc64b407d80fa06041208351000606a435787e10eb205f20d4c28300ad01f6001826b0302015c1a88b5300fa0b145914057848206041a8826b11fa000c02a86a703520a040ca86af0fc21d6402b817d82fa0b1451b83fd1345015e12086a700aa09ac0c088fd050206540d483510eb21aa43f487b300ae10241628441049e0854139428183020d4413588fd000638948f090230cd618b4160800b07b61abc3f0875923e205f432791e5059a03f486e8310835309040c0826b11fa000c02a86a70d521f840d48195050106a6001818104d638948f081a90c5a002c8f88b1c848306041a8826b051e17f414b829914ca4a7412083db11da2ef214cc283051f06041a8826b11fa01543538297051e0a640cac6310106065214cd1ff17960b144fd812d15190a3e14b826b030223f41a88e2523c2408c335862d0582002c1ed86a90fc21eec3ac837f23f6272c0968a648507099c263418185320a0c1358181051e0f6c815825d0542218455b8adf053e2b8a150d02b04ba1aa415087e711da1b7419690b315e90a8613d8ac4851f000c1ed86a916a60a3c4428b1d167e0a7e4768fcf25920d2c11780df019a0a6e2e084d520e10a3e3f386dd163e23b419690b316a9060614183db04d60d7c316818111da002c133828e85330a5c815825d15d90a5e0018b4c8527000c1ed835f11da2c9212cc40f04b2485a147d02b04ba2ada141c28320560974509929d13210a0e0018181169a0a065aa8a25167609cc10e899c8303000c354921f0c5a002c233818084f714ec13d419586a20f6c0ca424d84ba35220cec577033a0f6c0f1c62d138106768f0866b1c4a0d7c9258f99033a0b040f1861b049a0eac0d1427d861e427213dcd9d2552367a13ace4b15c109ce2b08ee484d709ac02a8cdc84d709cc1a8826a84e70614132426b99d60b145eb426580062d6212fcdc9137909661e1829d1d6e)))) (q (q (q (ReplayFast.packedGroup 6 0x99e817859904cd0936378840f049a2534066426782f61c0a130c36f08060f1a121d21712c6103c37890470486171a12dc0df1052359c128424f92c6171c90b424d8b86485a0fbc37103ed090e8798686848310344b6423f84be36a2115c4670f1e47ea10cc36f22d505761b781f902b9085e12e911483fb002c2338c8e835b1a840d641c7838e349c4ab8c7a83f30dbc20b916a83ef09a416841f39926120c65241e3846e25320eac4c904a1042e1b7810a83a30a7435184431d6e37fc7a941b58c9e47948cc86bf0426283a0d6c4170de5069e04a922c833f00a41b882951fa9064e15d8d9e80bf000c02f41919e3633320bfc53b08c61cd20a5c5b100ad04be416930880bf015c2d8805e81e303c40fe8ed881e307d40fc8f02818b064c3c040b18b9642f46d0405f80be031402b835101623692062c0c500be392c3ee40c59692017e02b805f02fe0d440628bb70812491c73185af1f2208b40c28c96818b04bc02f86af0fce1b7407887e90f66015c0a584090b5e33140628cbc830b0334957414b8d5e1f843f386dd0fbe1d8c87687e90f6610b402b81c316e60e745e98bcb118a052a0bfc6af0fc203c402b817f21da16bc56f417f825e03c435787e121da1fa43d987e70dba10b402b81c315ea2ac4431886702962bb20b0c539001503c6097805f0d5e1fa43d987e70dba2d545a68b3b21663b9458f832d1b65017e0bf805f00ae05844b4405f82fe015c35787e10f76017c5e281851951017e09786af0fd21ecc3ef87630fce1b743f0879d02fe0b942168191033e069c3968ee52166459c8de851703e60c3c078833d212a1d3c02e805f11761da41ff8396834f015c35787e10f760614692419f825e05fc0c886af0fd21ecc3f386dd0fc21e74172842d17e21cb477290b322ce46f428b81f3061e03c446c909483231abc3f087bb00ae30146978185a2a2069a0a5c72d1dca42cc8de87250a2e052c13e416186a202c61ed80b0825f18b40b0812f00ae0d7c17b88c70fee1a9c2f7800b08e616640c881850d4e40bc35487e10f7624ea0c2c35f030a060e20984110fea208c345864282c318b43538057025e060c3fb800b205e1aa43f087bb16a643b40b0419186be195477c8f91088208b40fb86c51f2e446415f848a83070d7c17b85af0c9e479431690dd0306104406a868b0c8625da0c1c0f7240105868fd8ae2825f18b402b87f702c21a9c81789e317221aa43ef8763025e0fd483d8182830b44f415b8d5a830716bc67a412f9df215cc15b812e82c318b402b87f702c105fe0c28b5882c306d4428917a81eb03346d04057800601840c88041035a015c0c1905504aa029c0cf405782fe064407a81ad00c201040b081c90b5a2d9c35587eb0ef61f7c3d287e70dba13748168255014e2cbc448888d1556400c7bc90250dae0fdc1fc850b01e6087c37f872f0f461dc42a385bb0c96015c5ad41cb86ee21d20e4c0610b5a28a20bfc1910392392c0d6804100c22dcc82a825502fe2acc053c2d323ae02ac05381ff01220dd43fc8f090dc20334264863a839301842d68b14835b06440208061035a05f4725905504aa2be40cec2d3058a475c0ff809101560dd43fc826f039503d60308191008203d40ce81c905a606ac899841b0832132402441c980c20644020819d0b5a2f7c35587e90fd61ecc3bd81c914762b5401941c9832201842d68ba8833b03d40bf8b6b035a06440ce41a9865a3d44162419d80823bb482a417f8b5a018207ac19d02fe18b4355800b0352161407a41a98322018402085ad0fd61dec3f487b3160228540198acc82ff06440208061033a16b43168e4b0d561fa46df87b302fe2cbc5b180331451067603085ad04322be20c8c003033a06440d481c919d610243c388e1219507260ce819117a206a60e481a90307060c03041c9835a16fc82a41ad8ace01820c8c19d16a606440b081a9881206aa0cec061033a067e72585ad15d5067603081958b5a2d2a0c8c06102fb16b45b5416180c216b459141519c962af2095c3db0106111a04dcf5100210186457801080af15fc844401180aa0044642801100aa335c02a80570022054460e8dbf0d561fa43d987e70dba058404d8e0b19960184095409b8d422a2c51f84170136466450c82df1531058602a801119b9054602a801100ae01040a881611c16337466591fd0d5a087c3bd87e90f6600cc7728cd882c301540088a70823f1a4408f415180aa015c0088c1c8257336466e8e0b0066332a04dc36f00e9018610f82728023000c0308c8900c20044647812b06de105c8b5809b167504ae0308bb68137392c56e40778d423f0a03ad16b1df60b12030c00300c101b629d884480c30184008905504b60984725807702a2105c1b7878700da119c2328161013645ac53a812d0256247449080752195026e3c38a1310c6219c720812d0135018603b801102a2015c5968b53144a105c350919916aa05f40308b4c82fb0cb419b82c5154d05460088b5920aa1e1c036826104b64354233846502c205a4498892d14f6026e095807480ef2c7c036846708ca002c008905504b609843c388c1118a28e4096812b03be01d636483c901061b9403a8d3a80c3087c29d90ea8023004403b800300c2015c72580410136320c0a88dc7065a2b741628bb682a329a451b8a11058a0cb478681910db5) (ReplayFast.packedGroup 6 0xa567e488048527376402a40eb879618bc07542918b0e05ca0a4c14920e5042e2f6810a833305a40cc407f865601fa080c68b0201027e1768f8480e309e40388054800b027c002428988120a4a142c41f0dbd09ee8cc8efb0369057634c815c82e3407c0b88f7884e73e4422082070ccd09c641692dc824b04946fb40e786a2039a023c04714fd09be7dc8057244509860668504849b055c02f42438a6e1e7c275413186de04c20ffc8b11d7107de7dc8c50816716c405941f584f204d20f2d22f00a907762ef90bf04e20a1470b84d7005d073e10f91730d5e0fd484087e88277013408b81dd0275069e53f848314c10686016801b050d06260c88ce8830f380c70f417584aa464a0b9c07302ea000c0b98b4c80e7000c5a68cd100e62bb46668bcb02e6332c7a8813480e7061c60d8ccd00e6055c5e54073830e306c48a8cd3179601cc3ec8cd080e7061c60d8cbd00062d3402f9055199609542d68072830f06846688003169a062466783372142061c7258cca830f061c668842d008207141618cbd04ea015412a82ef06f906260018b4d02e606220d0c1a10c56333a0d0c1a10566000c15d86271afa3c5c5a641a1866e36343598d950c5e0f842c041879796061c0d08ccf066e0f2c6c6827319a50686315818799a22f2c1b78ccd19a61a8420b800323322d346678e4b066e332c2ef8697197a061c78641898c4a332a0bac627199505ce6668bcb197a334c48a8ed123262bb412a81f9058a05cc66885af00ad05ce1a985af0356106c43c80cd0b823b6a0adc16913a5055625d9232828b2d245ab41278a56037a089c4a90015043600b84bb010903964eb821f130502ce13c805480e303942ef80710c4e16b468a40718c52189c2c786190c5203942f084930bee177c31385b10c4a01c405983d9021a25042d684fd1b9a40648069015093631b2086c3d90082000c9348ffb07924b6c86a8ed68167186431480e50bc2124c2fb85e30bbe1a2c13c86250166043402081130f3222fc19282fe8167177c34586910b62189430c82890b5a02cc3ea8295080e0bd2038c6190c5203942f084930bee178c2ef868b0d2209e432080710d820434089804102ea0a22089c41722860bfa086c2bd057607d2038c6190c5203942f084930bee177c63c8071057a0aec1d1407184f20c1c13c81a70c3203942ef86290b6231e42f084930bee1a2c34986910156203c03882bf24660ab449c804122ca076414490c50e7e410c09340e584f217ec072815481e30a446ed40e584f217ec31386291b9a05140c940b18576353204fd16b05a64abc08980e503fe1a3c1f891b90a4a202481a81ce800b0b4c957811301ca00142928079206a295202dc12d043a1cca025c0031c1a02dc0b990270c5218644a0805104f207dc47e86271c1a0f0c02d802f08da163c0258dcd013d016e0b983510b9e05a481385df0c5218641ab8289059a250413c88fd0c4e38341e18157072604340ad818909ba016c2d68669016213d40df8dcd0b1e037c7f980f11fd63c04281844d0982054c8298796831305cc813862920cd05ce3148e0d000602dc2ef8e0d0786055c3128619048605cc0c48ad904da0dc494582d503422fa426a85ad03c9068640581a0848738341e186f10486043c12641898786189430c85df02ae09ec2dc840b250e06220f2c1e504dd055e1e18403087e055c1b78faf000608cc05b41578786100c21e82b31d7a100c13080110b5a055a130c36f07863ebc1dd8d3704c2346c2d680b51a9a2a8c588809d1959055e6f482a91ca104d62ef8e7505a6427c0ab8f4302690a5645f82939cea06aa148d27d1d9d091e02f804084833e347088fd71ce20fec7ed41f58746002a0f7c24700060a1a062c409018a06aa0f6d1830d2642fa0f2c72703ca47420ecc3db234d0746258923482f327946e8817902de379a0e0d25d1bbd0326064912e833f374c75440eda232474c35f40eb8b22274c6cf40b7801e18a41e1800f0c4e08a204fc6250ab6071c05b405b86a209e4056400f801e18bc45883c3137d003e1e1813d001d00fe0148017050d003e14983c30b2e40bc14a81c303a21034201803f0c6217f4351829d033e016c007923303823bd41b9880d0849003e1e18f5d013e3e5470d844501d60d44942880b1f6a140c007409f83de07b478088111e69016e1e18f950806102c216839308723f14185829121261d4c02d92331b8a1fc202dcf951f8a0c2c70d82c101da0cf417291d10eb63dd201fc40d0816070c1e1842d06be45f489e8fc501be00fc70d92331b8a39ec7c091e10fde027c1848fb4807f140c7e28675080610b4076805b1f6a027c17285b1068611cc0f38d670ea23f8c73d8ff30dde00fa04fc4030482426202dc0ed00b6070c1c9808d0d960c2440d8f950ea21d3c3e586ef0dea3c0404f81f51cf6076479a41d187860744762429585260f0c2cb902f027e435475c41d187860a747ca86a3033e24bc2fe842d07263f6475b81d1062a20441a892850e6e3cd41898fb485271644842406980d23b6a12dc25b087d0a3e62f8a54850721d41804281981a1a5a137c5df04de427a13ec2b90bf509ee0b98b7d0b71061e320818704eb177c93c4273855206b2137d04b0b7109ae23684710ee9096e870843c84830904222843d046a102c12d41c1876e0702134c30b0f9d)) (q (ReplayFast.packedGroup 6 0x2d2c7c18aea81e7306405dccc90d3223a45e4403b807602ea073c98d248d02ee1078cc480db2bac0be8cbe80772014664803b017607240738d0317c203cc64a8d0b035201b2079cbe11a163d4405340e780ea330c0fc8bc881a707e4682405b8812221c92340058812016c125800481770a84663403b854200ec635862901750316382901e81770a8458281c91da2343a01dccc9017603140e48aeb1c96002c01d86410c5230b419b8f0c807700ec20b87988077392c3148c2d172e001c19b8e4b1286415436d87870d563c34422825706320fe43f087eb0a161d143bd86d701e61bf437b87430dde0b248b7803b00da340a062c2a117ce07240058629157a392c5f040bb83920a840058629199232fc05d805f017b3b4458240bb87861a84440815117cd02e62a090fa815716c402a409f9ef638741758f76811f000c05b859303fd02366eb8b268113044436240879a7a015203cc22102e5016e20480c505a61cac95780a507e208340664053968a28b404e8aac809f2c34341400780b6001c8fc404d814e0672003c00711fe16b448740078f3a1d14490805b000e023c044808d09ba0134029804f00aa21c48b782f112c213a4196852d23ca259a027c7590e8a0954027800306fa2152029c4dd00f20954029407980b6015400885af1289014e26e875900060df44908087112e22440ee887e809b016c03a892100b60b444988e4b118a07e4433400780b61aac4718007009a014c48c807900b6017c467926b11b501e602d824d1241014e02d896112de0934469404d8c4a2492003c7e111c6016c003805f009a014c04f80790512231203cc79d011e02244a485ad00f1027e043895f119a022e20480c505a606ac0f083f080a7016c02f89670006227c029804c80f3254c8b1890280a724843f088c50eb23a8409a404f81120234179404d809a21b43f0879d0b5a217c8b3886e809b1f8448785ad0e8a023404482f304aa016c2d78010800f016c471809f02fa238c003804d02ae35944a4404d8b5e2322003c8e3013e056407383c311c6027c0ac8087027a013402d808b000e2694027807900a602e417d80bb0156004205dc08b011e3cc48a78efc8173022c0468f29229e3bc2055c9a509ee013a03cc67500b6023c0468ea71d6a0be417d828b002213c40cf4053828e05b40b5816f00f2014c6f881551e6901e690481551eb9014e10080f90471013e04580891a8a39348a78e4502da05ac0b78dc11ca639ec07f810d085d001e471809f02b2021c09e83930172001c05d80bd011205a4029914f009e39140a9870b0eae0d4419e8e68809f0d44043813d00a6013c04685cf037e01e405580d30cee045c7d540ab81fa241203cc1bf00b6023c046807901563ec203cc1bb037e1594091914f0cea023408b8fb70c0e01e46e58684822f02ac02d40d380b602347d980ab85f60ac2029c6750116023c044808d1e623ca4726828b05f23ce479586770ad23cca027c05b011602240298e4d009e02ac0084053802e0b5c0dd404d8fc2027c0698053009a34fa069c7bb039a17bc10d83c301a6021c00740d3810e04f409d805b011602240a181171c9a0be417d85cf002225d433482cd01a504ee0458089011a46bc7328f290e7604ec16bc3510b9d086e0e6808b011e02241e18f311cee045c79741cda2a215d20acc05b10e6093442b409f813e056402588ce82b3021c0ab83bb12e9027e466815712bd016e174892900b60b9c0ac886f22c21c8c3db821f0c5618bc43b885b0a8217742bc886880b70564044808d00b645bc3a5872122c205ca02dc92905ee056410f8929013e0f84170805b011602246ba8d4d1ade03e440a409f92520bbc04f862b1055027e001892905ae056410d89290116022409681cd0e3e1c841b1877907060bdc04f905a85ef18ac4aa42ef82b20224046916f0e961d24390877722c2226c410415985c2000c41a82e7106224a40ac82e1000620d4044805b10760b9c418808d125218ac427870522dd056612e815885cf0b9c48742e980b6238a173c2d100b6238c1738173125224c402d808b011e458410f871f0e420d8c3bc837d086a10cc12a832d07ea23d4183859d0b361f3479042e790860b862d7890e85bf460c169837707e2106c13042d78c56226202dc90f126205cc494805b05a3000c444405b8b5e0b44044805b118a1a6444083df10310b4634c88e910710566313884880eb01d402b805f02b1091e0018b2c80eb091c02b817d205a36fc12a82d100ea16bc57540758b5e01d466442d183a6015a03ac2d3058a475c03a8ee1065a03ec05483770db609841fa925082fb392c0be42cf8cf2454c2ea417d82fa07260018b4a82fb16bc001817d03910b2e12a82b18b5a00420bec1c300ae392c8168255002205f400181731b7e16b45a98b2300ee055c5aa856f165d05f600181c302fa0042114c405161a1102067c62d02d218ac1144095812a025c06780d11d210a3e1ac828f24950abe68e8a0325ca2a5a156c22d088107fe13781fe824f081c09342ab840e22aa154c70d02e50a962c382a4853b0f7414e42a58a8234d2028c47900a20c1a150c62f00150a7614e869b207e339214ec29d207e32ea14ed03f053a0a7e2d68cc8853b189c317903f02e6317466e822b191d02fe15580be85330adc00840e581ca26b214bc00307c5) (ReplayFast.packedGroup 6 0x18c43278ee9001e03dc3f64051801a189402586270c52338c028810f0aae071c0e2917f1fee408c2908d850bfe3fa2028c627001a18a431285970aae071c8178ff480571e14011cf7b013e396c734400fa3da49ac20491cf03050036011807100561024006800f110e057a015c00f17910036011805100fa003420886b922fe07148e8805509e6427a006c05f000601f401180510d421a7c345800f0d4e031c0718055001a09b43148c49038a0a34743802b021e3e4c13e82b7203627042cb81632001038e3458051018e038c011869f0c52046c353858f1b9a039c083811c81cf1a9c011868b00a218a46e6858f018e038c34f811b0c4a3834073855f0239039e06d80f481c7008c3148e0d001e03fc13e8471010a043c11780f52401031e06382bf057a110a063c43f004618a435383db0b2e031c011862501c603dc2af40e38046014434f811b0d4e0f6c458811c818f008c15d83db00be01f435080c702ca18a40cc407d80460144706805f0c4a1a3c83080e322fe198403e92f90d3e1a9c0af83db131a18a445588030b2e270408d811c80fb3f3c47681550e81017e02f80230b620154028800f001a071435c82b31aed017e347906103b6057a028c00303222d4c8ff800f00062f8c8398051150a0f6c0eb40238046017c1168413087e0aec156405f801e01f402f8be101ce01f402f8023001e2f8401d8149093240da073c00f05e9030e36086c524020226105810080fb1aac3f386dd0de21904207800f07860eec77c843d065a19ec4a54023801e008c02dc499007501467df88ed11023f3c1a5868f131a3c4497c40279d760142011c0230d3e01f412c80230d3e003c04482bb00b6009a044c05f0046003c044407d80fa017c011800f07b6022645c8be080fb008c00786f10c1a2b641274023801e1a9c318835f00fa008c2e7824e8047003c1af83db11da008a03ec00b001e000c04483c300be0ca45b2805f00f90226353863106be23b406789a4804f003c011c05f17c1003e00780e70046193c5e84023811216bc2d68011001e067c2e185c10b6a039c378805f118e382c0b990c7042a0adc3ed400f81ce231c01185af01121a9c0018027001e4b24137400f8006003c20781e2804f000c2d7802301121a9c013800f04dd009e0cf85c30b821fd440583db0879008e0cf85c30b82008c40581ab07b64b242a540238b5e16b4008819f0b8202240018025002a008c0138091012e030c14381430aba11ec47e818d00be24020d5c5af033e16d407380890006003c02f89470d521f843f487590f6605cc4d2837f212228aa0cfc5af000602242d6801101ce095490b805f011b382c04640e78812039c0cf907303561cac362832522d20ac20d5c0e7033e16747df419f8812067c36086c50d1e1674830419f88123f9c330819f101603347c888ed0b5a0a620cfc5c3036e3a7a0aac3db02aa26347e740e788120d4422082151fce0eec02f808911c2251c07386c50b6a067a073c4091fce039c327800481cf10241a8844101ce23840d585af0452415c369866d1b4e47820d5c089081223847f383bb00be0d446a182730b6a0aba0cfd0c702e505561ed880b11d90226044819f07b616b402a82b311da2f42044c155033e095404480030353415458f4089881202240af419f8d4e164c6d28155056e367a0ccc6a7000604fc22182bf033226920cec5df1a7a09540b8416f8b863a6a0b6c799050a1a22044c10f011105ae12e83cd1af905562d6805482a7054c611816b1822056461286ab0fce1b740ab8155183e05cc8de8641174e088c610416b8b5a30620acc1550c3a307a0abc155183e18740ab8c1d15963094725824682af43440aac155183a05ac0ab8003165a19040aa8c1d18423d4402a82751831055e0ab81591849055e0aa815682b3055460e862918123c1c60b4155984e000c596815102aa30947258acb184207e45d34155984e000c59681530bfa05445d3815d1da22b2a0a8cc1702a20554604817302da30740ac8c1f045616c46084151829630940a88c2682db052c0b5c6271849052e03a8c1d029601040fa8ba68297091c020816b029630740a98c230bbe05b4786864124f230620b6c04102d6052c60e815302aa30246118159183e415412a909f15961aac3f386dd05da05b42a0817282db177c1ab86790c8245fc0e2919509da408c73085ff1cfd05ae0aa8c090d561f843dd8c1123f6307400180551ea22cb20acc619183a0554604861d184a052c8a48c1082ab18a43178c2500ea30720a9c625183a30643158c250d561f843dd862d181247ec2d68c1082a3000c0a88153135905469718173148e000c596815502a226b20aac58d02a9055e3138c1c82ab305c604869907c2187460f813781da04da0a9c173148e2cb40b48151a53e087409f823b1aa9036606c80dd082219649004039807201520a3c58f141104f62c2817282771004060c76f0275001e00380c08277001c37e4135975e05ca096c9e1025a070c4f5873282472bf46808cfb024629fc10f86d70ee61ddc3ac86dd06fa097414a8cfc824716bc67941179666119c59d41118c5602e2086c62713e103ce05c86271a1902e666280f3199200ec24c8173017227541f08caf0c3a33045008136817300ec664810d0d320a441d280b92352330c1968255058a2f22086ccc90006))) (q (q (ReplayFast.packedGroup 6 0x3409e801502e6054c538821f006617742a08cd8804b009400a80570c3e002c09e8dd704aa00444358cbe804b000c00a8057169d0086816808c802b16c403680690bf200d400e80690bbe009400a862904161a9c13e8619001612540a34015800e00d400e805b0006019403680150042092403485df04fe16bc0a0800d0d4e1eb45bf83750836046434b81210336047c96e8661019a1e0c35e806f008a465c15b86290bf223e2037c1eb01fe08c414b859311621c1a036c05500d316bc0344021804216c4036827f00a901b602d81b300d100862d8806d006a0074049805b03620ccc0d98025000e01a43148b7f0aae002c037827d056e02141f580210e4d021601286a7000e45040a3406f88aa0fac146406d80b606cc0558069806a01d465f4065803a017e1698065060a1e041a9827700be07b404b82de80bf0b4c032830504ee1e041a9809300bd019604880a501520b7c02fc1b1035e098202dc5af00be02cc02d405f80be04f401d405f82e6009435787e70dba003401a814b00bb331401d8fc915d5016e01a807517c1014631680c8804b16bc2d88625004900d60e98051126e00d40fc806c80a316c402a82a7056e06b2027cbd3001a054c0b986ab0fce1b743f0874515723f240ce8bb0808719840ea403597a224dc6614031800e05cc015c541059d00a61aa8822804b1aac3f087bb197e00ec8fd8c808047284c7bc8a76802b009400a8e0d050d00760068040800b00140af4017a0aa2a9c0b88b54800f1a8400b80750046001c2d68cbe800f001c00b86a90fc21d64350801d00ea008c1be8255002216bc65f4023802e007400382930d42005c0068625000e052c0b985ad198a1aa43f487b30046177410f85b114d9008e2a0803a803b001c00b800d0d521a840a5817300ea01043458003169e18945aa801d032a2cea00ec7e70dba14ec099902508c6253c553401b84fa0adc1d14017803616b40b98699002e007434f8c8d19c618b462d822b0c4a336a00bc0230d32005c66d80291da22bda014c69919d22f54007c68b0d1e003a011c0070d3218a42c78557038e36da00ec6991971006e34c8cc6803300ec5828c331512150402140178d32000c5ab400fa2d61ae48b640078d32001c00b8203001e336c00181450b9a464c12a818917aa1a2c34782c505a63c248a38878802f1a64003800f19b6000c7688144801f1a6409440078d32000c0a28dcd0d42064403a8e0b1ea20792002c00701de003400284091fce001c007823311aa000410a80030d1e4be483083db0ffa055447091b511da03742e082dd0d8a006432088e5057a068c2bb8d2319da0074653400f8812001c11b8233131a0004007868f25f2418439e81bd0052238416e400f88123f9c7d186c10faa049a003c0071d3e076c20480070d8a1cac1928d43000a0004006800320ae04fc7dc866d0c4a18b4133400788123f9c00180b7000a000483990fd001a27840c7859308123f9c4c68003085a43841558239009e04fc7dc80e101f205e47478eaf1bb63b5402e81fb061a00d41ff876b0eda1b9c3aa8007048a14cc1a040058d3223a414e861d000a0f7431586270c5e4aa488c800b001e18bc2c8829c801f065c16340059db60a7447a84371f36485c8e7861d000218ac0348529000a003c14e81971349003e76d829d11ea10dc7cd9217239e187434c800102d218ac317806901a2032c294800510260ae40428019002e006c171828300462b0a002c6990c4e18bc0058003094a22dc40e8f4f14810006002861d000a003c11b800d00022782007c0a1014609c2000c0050d3e196c360843708123a6427080a101461a0c456800d0006000411a8b29001e0144649400fa3ca300c0b490fd17ba0cbc01889f880031a7c32d8e99014201940004005805616bc007802b086e001476e822d019a030a01fc0bd1a1d00ae002800f07b60f0c87e83dd001a278421b80030472415c4c6820721921fec5948173007e2f72002c00f07b60f0c87e83dd001a278421d8003020e47940028b6116aa05cc58d8b450afa14ec0a685931e310016007843b020e479407c823507b60f0c87e83dd001a2784002802b128234fc12a8173007e29fc1c08cfc807f00c4028402b93c200ac0288173006300c45ba4005801e10ec08391e501f208d41ed83dd1dba001401f4051970e328c3868a6a807f0034001820903ed00c60a6870d153e14ec6b4402b94fe011c096400f801e00c40158409131a16bc12d402b918e0144007802b0062000c2d7813f011d00c6006800f005601444f080cf00b618c2015c62f053a1644007c051001e18ac14e862f2552065c0058a01058d003e028800f0c5a003411b822f00be00ac32086610cc60334369809712f2241c4b2895902fe137a015c051001e017c006862d010612641198ce3046e00ac15982a71d5a23b40188e9522ca1fd414d8be68063361407488ed0de208dc1178169000610b40d0803f02ce022436086c50d16149c31c8187048207bc11380311de60cbc0374089918e10443fa825123a24bdc097402b8de2020c006812b00562b946ce402b846649cc117808905360894476802a811308cc93986f1045e022406191cf005700ac160408988123f9c440815501121b1204fcbf704ba2ca203ec5ff1b09017e3168237045e0ea43fd851d104e147c838400f846e) (ReplayFast.packedGroup 6 0x3232042c011168902060088a9080eb004450e407180222cc2037c01115ed01b60088b0a80d30044678406780222f0a032c011158d01860088c0280bf00445ea405d8022235a02dc01114a1015e0088a4280ab0044556404f802228b2025c01114f101160088cec8087119c1214035802233a200acb710023004403880348023004400a8ceb002a2be40b986ab0fd61dec01a804b02ae010c53d821f0dae18946774043802a108a008c01104aa41540214035806a005466e4043800600545ac4041836e0fc201fd0bf05a6228201dc10902de037a01ac019003a0182018c00316d900be0ef8a388057303c0b940118022015400ec5ad0019004603a80108037193c35f40198b5e0032008c01900222e2a00cc0150b5e3442006c019001a044465f40198c4e00360178019001a345468d805f17cd00660018b69007e00640068be71cea345200ccbe7003233240028b050c4a345c61983370032326c01d8539093234242ab8c4b0576364a00cc5b1001b0064315800c80330034312802f1a2a00bc6878be7001a006458285d11991006601780031da22da2006c01917ca00640068ba902e6006451d821f003600ec02b8be70c4e2f8200dc0b9043e00ec2a0804f17cd006600d8019006a02e400c401b8032006c0018030803700ac00c8cc9007602e4079801d021a189c00d4031817200c200cc043001a00640208d14808700ac00c8cc5001a054401d8043172a01145cd40578a82013e2c28d58808700ec02780430022343c684821f0a8243ac1968337160a05d4162404f80062da40b980458d56087c2a08180808700ec66480151a12010c2a081f50eee437c58240439a12087c0fa86d7160900ae00c800d149228c45408a8700562a24020801123021f4c0fa8a151f9200ea015c0b900850066664802b003203cc68b4019805600646848111006b189c6814019805600d401d8417001a000c022821f009e2da468a8219003215e4091404f80761504350841706de044483b88f50b6a17643db877b0dae013c7c583ed026205743098124809f189c581404595120444021c627150500e6320867c806b003461981110c4e30b2015c00d199200ac0fc8d13007200d461740399992034c0154035832200ec35587e90f6615042ee821f150900ae664803b0d42105c006802b1862341c5438585039d00ae01d86ab0fd21ecc006802b159a2c040408a14805700ec35086ab0fd21ecc3f386dd006a30ac2c2802a806b00ec35587eb0ef61f9c36e8393204a3de436b8fc11f92142c2a1831903e2100449f80c0801b02ec0068cc68067001c440400d801a3322018c62716c900be00a8cc8802300541c98057053e004412a800320aa2dba012c1050479008e0178023004900be00a8cdb003618ac66c4025802a336c30e81731716276466a8007196608442be814d004a001c005859101da1f02012c0150c5e336a011c01501d6336a00dc01519b60a8400a8cdb000e463c00a8cdb02e6150424c801b02b219d42bb8cb3179a32fc66b802315de16b4169824b0aae062c0bb8cd4804732fc877821f0b5e29c200ed1f50f5e0a9200dc69907be22044638bc917a24b7c4594017802e000c00d813f219a005467483dd1aad006e00a8ce9000e0f7c4408bd0802f005c00d800302a600546748a7502e6087c09f90cd04763a4a00dc00316a629d40b98b8d002e27743868cb4802f0054674800707c232d430e862f19be04dc0054015802e005453a800d002e054c0b980070322073a00bc01702fa009400d807703f2005457a902d0596008a00bc0250d561fac3bd87e70dba006c0fc80770726003400a8017003a00bc54a8a8b1496211c54c8a1900623de47e086d70a8a14d432281f1027500be0b9815319b215bc577402582e6005c006801500ae006c0018025005e307466c8a71169e371c82a833704aa029c57740319496409450c402f802e006c353800723da483c31681b5034a163c0c940258006005c00a805701362d3a00dc015002e006c02b8bcc8043193c8cc80130c5a1afc18e832323ca44cc06484cf189d006e00a80170006006c00882550041006e003801b181646648f681b5083e0d540218360804700c401d401b802e1a9c00e8631093216b401d40178bbe009400d8e0d002a001c00b8255002217ec135846d0d2e008c20b810b005e048405f82808047005400b825500221894038804e802f000c0d4800d02a6006c35587e70dba1f843a28625000607e400b401b8046006c56a4023802a0034001801b0c4a05cc0a586a90fc21f9c3f486dd0f66008c2ef808717a628e47278bb080471d1412a8279002d006e00d82d9002a001c2ef83351e8609b4008401b8c521a9c00686250d561f9c36e801b038a190400a80071b9a07d40a98173039e008a00dc629001600340038015003a189435382d30c52163c6e686a9029605cc3f386dd0bbe009408d8e0d003617e4008846d06ea220c02e401b8bbe006c84f402584fe00e200ec619004a007430f800b027a0034003817302a600c40e780150c3629da012c61f0016009401a817d0d561fac3bd87e90f66196c74c813d002a0034003817302a6019c0188045181609ec0198a62808b2bd40fc8bd2806300340a981730d561fa43d987e70dba04f400a85410062177420b821f147100d635587eb0ef61fa43d9861f0016)) (q (ReplayFast.packedGroup 6 0xc5ac8153043e002c006802915f209747658d7d0ebe35d46cf81a10f6627a40cb848f1d7600842ee4029800200a43158cee8053005400f85dd17ae1ec40148cea8017000400281530c4233bc005833717ae2be40fa8cea8047004c5c881730012278c386826480270014000862b0012054c0b9821f006618bc0178015002633bc00f800b00b20cdc1fa8af9043233aa009c005000218bc0a981730c560f2c00186270c3a06b40118013054e005c57a816b16a900ce0758000805f0014000815302e6087c31580030c5e00140a98bd7002e2f4a005c01f001500260b9800319760014000800902a6087c317801780020014019813f047619d400f90eb1aea35e46aa8337056e00bc00b83cb0aae013472040338002001433a83e10c5e007c6ba807b1b39002665b80071975001600083dd000218bc0008005006a00cc00e81fc800b003c0198cef006632ec0008173003e00cc008829d0aee33940028009006b189c0064033806a001c0198bd2806b0004317861d140205cc00f8033000e0a745e78bc7003636b400e92a8805b045c5a7402b8c5e0002013c627000100960a9807901c9004630e8000801f18ac000400b802a0cfa004d18b0f150006034801d0001001600d800a80030024003800500c2019c03281730a76000404790f90032087c02b40018032001c002806100ce05cc29d800900ca00d400180010db2035c766809f1b010006002800900ae00dc01a8001000e018403381730a7601746a88d47022a155c01580ab07b6209404184b90dd1001600280190012001c001802500aa2d54038805302e6004419b800e804b021c00c8035001200f4013808d010201b419b809d005a097405980d701620092016c02d06f9009e004803d010e0064003853b004e01d402d80391da202ca01cc337006a00ec12a837d018a1d7416186dd0072071201dc035213e18a430c81d10aae029c0548dac804f0024037803d010e009c059825d0076054a01ec007008900ee04e83370e99009e043809d0032002401a800701ae009c044853b00763542013c0350032002406b8087013a001c10f80451a9a351c29d8337057627a43fd8d92804b352c06b8034801300d400380090bbe18a430c902703ea009409a8557220e029c6d6801b0125002602f80190006009c00440298f561b742f98eeb0cfd002600480b323260954162832d005201cc04b80870a7643ac10f804a804f47ac0454025804e02ba010c0251c2600847ee4025804a044c70a401182e600445aa403b8c52155a01bc065013a019a018c25f13b100b687f826280530d54022400f801e364c36c8d4a801712bc00540258936002a010c4a30015007e2a0800a8037120c00540158af2002a009c00702b900360118cdc801300d400a800716aa002400640118a760212007c00704a6000c027805300e2087c05a802521b6395a004c2d300120b148eb8ee101f601a40078185019a106414d80de801f106c02040098012003c0088e67217e00fc26b81ca80230b4c34985eb1f5e0042004c0130cea0022009c675012a0b4c34985eb00230fcc0dc88748013025485f84d70b42072c8c14007803200342d6800900260044003820e802318ac31280108027000c3158084800f000c0048173001a16b400380430c56014a004c6250c56001c004800d0b5a18b400580b30026186c33a80350c9e00c414d8037092a006c15b82bb003e36c46c88d7f1b0e353c18b825d008e00f4115806c803f120c0528091008e010a00dcd9900fa368a009c61b0c56029a004c01f000e302c350864f00ee466400d82510426148c2cd804901a9001e00f8007004246648f6864f0c3600a48538009002605b42a780fd109a0c1c153862b014e37342c782b70e1100a600f80071816008400d9199042647b482c8028800f007c2e8800680431a840078006803f18ac01a40138d42429c605803a80130d6c35090a7021205bc36f40078c5600d40048013000e1a2c2f6919920da040a003c5ad029e001c94282db00a24792003c063029e0b5432786370b5a001c35d85a31079001e003801a8027002401a864f00260354345814f0c6e007c010802d24b21e9c26c86892192036c8e0402185b641b462790c8803f3ba406c897124b1004e01a91ed00260d7c06c80070369004e01a864f003e1a241a680070025007e004803509de007a004c0350012001c01040318c36408c0a7868b0bda0262013c4d50019002631683590c4a10b401880ab0b3240bc00481c30b62028c239802703ce07a40f092331e79009e1ac8fcd019e002c21682e523c239f415a82a31c523e7c0358268801318b400480310156033c817859900160d64312809b027e01fc763847309fe009c22784f923c20ad4078407f803a028a018d1f706b223840ec92c9040a00c43448829006900c601883db0c36029c47081d9040a4b243fb862d23ee189442e807f01be283c28d828f014611cc8118dcd0b1e40247cf85ff201900c6312862d07b647dc1dd8dcd0b1e02842d680a308e63f8a008c011006102ce0088cda80570044015409f8022027a029c01100a502ae00889e0808f004402340a98022069a053c01119c5029600881f2814700440bd40a18022346a04dc0111f71025e0088c24812700445ee4091802233ea047c011175902360088c3a8113004462140878022) (ReplayFast.packedGroup 4 0x3000a0004004800f004e002c0038cd91da2005c0568af4800f0014007802719b20044015802708e6004c0078005257a36aa002c01300020024007802b0022002c0028027001900160138007004605cc00f8217002a08840028991015a11cc2ab8031201500566bd80331b6d004e005800f0056001c009815b13bd004e013800d1da2009c00680010012003c015800702e6056c94d801f002602b42398557047d002e0b9800f0056001c926802700162d542d8801f08e6155c016802e80030adc000401180420002004c2bb0001001e00a8001804e00ac00c8007000200946ce4001805600640008007001233e40b0801d1921002600080190056007c0038cb6800300ac00c80110002006c0044019997600ac011826502e600347688af90052087c00c8a7a801300ac0088035000e05cc670801f1b3a155c2d88008806b00446724025803a155a00dc01b1b3100260048a72800b00140124033800a0702000ca01000100be45e8000804700140a940218d66000200bc00914ed00561f08000802700244c1400b944a0026000862f000a000400580070006054c0b9821f0026002400b8b55171e0aa44ef83e10c3a280409c400b8002008c1f08005001205cc01580150046))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28009 : (runProg 6 (evenMask 217) (s28009,get4 s28009 0) p28009).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1.H1 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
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
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2934 := (m.upC 56 0 [57, 60] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3943 := (m.poolC true [44] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4381 := (m.poolC true [28, 41] [2] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4573 := (m.poolC true [41, 52] [2] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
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
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [60] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 46] [60] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 34] [60] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6175 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6183 := (m.poolC false [10, 18] [60] 0 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6199 := (m.poolC false [10, 30] [60] 0 0 (by decide))
  have Z6203 := (m.poolC false [10, 33] [60] 0 0 (by decide))
  have Z6215 := (m.poolC false [10, 39] [60] 0 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6231 := (m.poolC false [10, 54] [60] 0 0 (by decide))
  have Z6255 := (m.poolC false [12, 27] [60] 0 0 (by decide))
  have Z6279 := (m.poolC false [12, 43] [60] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6323 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6375 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6383 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6387 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6423 := (m.poolC false [18, 34] [60] 0 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6503 := (m.poolC false [23, 33] [60] 0 0 (by decide))
  have Z6507 := (m.poolC false [23, 34] [60] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6539 := (m.poolC false [27, 33] [60] 0 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6547 := (m.poolC false [27, 36] [60] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6567 := (m.poolC false [27, 54] [60] 0 0 (by decide))
  have Z6587 := (m.poolC false [30, 43] [60] 0 0 (by decide))
  have Z6603 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6635 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6651 := (m.poolC false [34, 54] [60] 0 0 (by decide))
  have Z6659 := (m.poolC false [36, 43] [60] 0 0 (by decide))
  have Z6663 := (m.poolC false [36, 46] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6691 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6699 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h42 h46 h54 h61 h64 h84 h106 h107 h110 h112 h116
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u58 := (R u61 (R u57 Z2934 57) 61)
  have u59 := (R u61 (R u57 Z2938 57) 61)
  have u49 := (R u61 (R u57 Z2942 57) 61)
  have u41 := (R u61 (R u57 Z2943 57) 61)
  have u25 := (R u61 (R u57 Z2944 57) 61)
  have u125 := (R u61 Z3124 61)
  have u62 := Z3177
  have u126 := Z3178
  have u128 := (R u126 (R u110 Z3202 110) 126)
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u118 := (R u126 (R u110 Z3207 110) 126)
  have u94 := (R u126 (R u110 Z3209 110) 126)
  have u63 := (R u62 (R u61 (R u57 Z3125 57) 61) 62)
  have u53 := (R u62 (R u61 (R u57 Z3129 57) 61) 62)
  have u45 := (R u62 (R u61 (R u57 Z3130 57) 61) 62)
  have u29 := (R u62 (R u61 (R u57 Z3131 57) 61) 62)
  have good : Claims4 f s28009 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3943 u45 45),Z7777,(R u1 Z5 1)⟩,⟨(R u71 Z733 71),(R (R Z4888 u63 63) u112 112),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R Z1579 u29 29) u63 63),(R (R (R Z5583 u29 29) u53 53) u63 63),(R (R Z1579 u29 29) u63 63),(R (R Z1579 u29 29) u63 63)⟩,⟨(R (R (R Z2634 u49 49) u52 52) u59 59),Z6802,(R (R (R Z2634 u49 49) u52 52) u59 59),(R (R (R Z2634 u49 49) u52 52) u59 59)⟩⟩,⟨⟨(R u84 Z186 84),Z4262,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z907,(R (R Z5029 u45 45) u112 112),Z907,Z907⟩,⟨Z1771,(R (R (R Z5709 u42 42) u45 45) u106 106),Z1771,Z1771⟩,⟨(R u116 Z2910 116),Z7018,(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨(R u71 Z366 71),Z4532,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1125 u118 118),(R (R Z5285 u45 45) u112 112),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R Z1973 u118 118),(R Z5814 u107 107),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z3412,(R Z7253 u28 28),Z3412,Z3412⟩⟩,⟨⟨Z573,Z4739,Z573,Z573⟩,⟨(R (R (R Z1312 u25 25) u28 28) u58 58),(R Z5450 u53 53),(R (R (R Z1312 u25 25) u28 28) u58 58),(R (R (R Z1312 u25 25) u28 28) u58 58)⟩,⟨Z2251,(R u61 Z6383 61),Z2251,Z2251⟩,⟨Z3644,(R Z7527 u28 28),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4023 u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z777,Z4937,Z777,Z777⟩,⟨Z1600,(R (R (R Z5613 u42 42) u53 53) u106 106),Z1600,Z1600⟩,⟨(R u116 Z2703 116),Z6852,(R u116 Z2703 116),(R u116 Z2703 116)⟩⟩,⟨⟨Z269,(R Z4314 u29 29),Z269,Z269⟩,⟨(R u84 Z997 84),(R Z5055 u63 63),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1823,(R (R Z5734 u53 53) u112 112),Z1823,Z1823⟩,⟨(R u121 Z3057 121),Z7100,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4575 u42 42) u53 53) u106 106),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1167 71),(R (R Z5331 u29 29) u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2016 71),(R Z5844 u112 112),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3456,Z7301,Z3456,Z3456⟩⟩,⟨⟨Z595,Z4800,Z595,Z595⟩,⟨Z1369,Z5500,Z1369,Z1369⟩,⟨(R u110 Z2330 110),(R u61 (R Z6559 u28 28) 61),(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨Z3689,Z7612,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4082 u42 42) u106 106),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z810 u112 112),(R (R Z4975 u29 29) u53 53),(R Z810 u112 112),(R Z810 u112 112)⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5642 u63 63),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2825,Z6896,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z317 7),(R (R (R Z4381 u29 29) u42 42) u106 106),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u84 Z1017 84),(R Z5229 u29 29),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1893 u45 45),(R (R (R Z5763 u42 42) u45 45) u106 106),(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R (R Z3259 u125 125) u128 128),Z7145,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R Z490 u106 106),(R (R Z4622 u45 45) u112 112),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R Z1207 u20 20),(R Z5366 u112 112),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2047,(R u61 Z6015 61),Z2047,Z2047⟩,⟨Z3521,Z7378,Z3521,Z3521⟩⟩,⟨⟨Z651,(R Z4842 u112 112),Z651,Z651⟩,⟨Z1424,(R Z5539 u29 29),Z1424,Z1424⟩,⟨Z2441,(R Z6721 u28 28),Z2441,Z2441⟩,⟨Z3782,(R Z7690 u28 28),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4212,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z884,Z5000,Z884,Z884⟩,⟨Z1706,(R (R Z5676 u53 53) u107 107),Z1706,Z1706⟩,⟨Z2865,Z6966,Z2865,Z2865⟩⟩,⟨⟨Z334,(R (R Z4430 u42 42) u106 106),Z334,Z334⟩,⟨Z1074,(R Z5261 u112 112),Z1074,Z1074⟩,⟨Z1928,(R (R Z5780 u42 42) u106 106),Z1928,Z1928⟩,⟨Z3339,Z7195,Z3339,Z3339⟩⟩,⟨⟨(R Z541 u107 107),Z4683,(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R u84 Z1227 84),(R Z5388 u107 107),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R Z2082 u112 112),(R u61 Z6183 61),(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨Z3570,Z7457,Z3570,Z3570⟩⟩,⟨⟨(R u110 Z687 110),(R (R Z4866 u42 42) u106 106),(R u110 Z687 110),(R u110 Z687 110)⟩,⟨(R u84 Z1440 84),(R (R Z5560 u29 29) u45 45),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u121 Z2541 121),Z6751,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3859,(R Z7743 u28 28),Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3982,Z7799,(R u1 Z14 1)⟩,⟨(R u71 Z742 71),(R Z4899 u53 53),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1583,(R (R Z5588 u42 42) u106 106),Z1583,Z1583⟩,⟨(R u116 Z2644 116),Z6825,(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4275 u42 42) u106 106),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z935,(R Z5034 u45 45),Z935,Z935⟩,⟨Z1788,(R (R (R Z5713 u42 42) u53 53) u106 106),Z1788,Z1788⟩,⟨(R (R Z2928 u118 118) u128 128),(R Z7043 u28 28),(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨(R u71 Z370 71),(R (R (R Z4554 u42 42) u106 106) u107 107),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u7 Z1132 7),(R Z5295 u112 112),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1986 7),(R (R Z5821 u45 45) u112 112),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3427,Z7261,Z3427,Z3427⟩⟩,⟨⟨Z578,Z4748,Z578,Z578⟩,⟨(R (R Z1336 u94 94) u122 122),(R (R (R Z5466 u42 42) u106 106) u112 112),(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨Z2261,(R u61 Z6435 61),Z2261,Z2261⟩,⟨Z3651,Z7557,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4038,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z784,(R Z4944 u45 45),Z784,Z784⟩,⟨Z1604,(R (R Z5617 u45 45) u107 107),Z1604,Z1604⟩,⟨(R u116 (R u84 Z2708 84) 116),Z6859,(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩⟩,⟨⟨Z290,Z4326,Z290,Z290⟩,⟨(R u116 (R u84 Z1003 84) 116),(R Z5199 u107 107),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1831,(R (R Z5749 u53 53) u63 63),Z1831,Z1831⟩,⟨(R (R (R (R Z3092 u52 52) u58 58) u59 59) u64 64),(R Z7118 u28 28),(R (R (R (R Z3092 u52 52) u58 58) u59 59) u64 64),(R (R (R (R Z3092 u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨Z440,(R (R Z4583 u42 42) u106 106),Z440,Z440⟩,⟨(R u71 Z1174 71),(R Z5338 u29 29),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2022 71),(R Z5857 u53 53),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3472,(R Z7333 u28 28),Z3472,Z3472⟩⟩,⟨⟨Z599,(R (R Z4825 u29 29) u63 63),Z599,Z599⟩,⟨Z1381,(R (R Z5513 u29 29) u45 45),Z1381,Z1381⟩,⟨Z2339,(R u61 Z6611 61),Z2339,Z2339⟩,⟨Z3756,Z7627,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4099,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u65 Z845 65),(R Z4983 u45 45),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u1 Z1663 1),(R Z5654 u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2850 u63 63),Z6913,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4391 u29 29) u45 45),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1049 u29 29) u53 53),Z5236,(R (R Z1049 u29 29) u53 53),(R (R Z1049 u29 29) u53 53)⟩,⟨Z1900,(R (R (R (R Z5767 u42 42) u45 45) u63 63) u106 106),Z1900,Z1900⟩,⟨Z3317,Z7151,Z3317,Z3317⟩⟩,⟨⟨Z497,(R (R Z4635 u45 45) u53 53),Z497,Z497⟩,⟨Z1212,(R (R (R Z5373 u42 42) u106 106) u107 107),Z1212,Z1212⟩,⟨Z2054,(R u61 Z6047 61),Z2054,Z2054⟩,⟨Z3531,Z7407,Z3531,Z3531⟩⟩,⟨⟨Z657,(R (R Z4849 u42 42) u106 106),Z657,Z657⟩,⟨(R u84 Z1428 84),(R (R (R (R Z5543 u29 29) u42 42) u45 45) u106 106),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R (R Z2450 u107 107) u112 112),Z6733,(R (R Z2450 u107 107) u112 112),(R (R Z2450 u107 107) u112 112)⟩,⟨Z3818,Z7698,Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4219 u107 107),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z891 84),Z5009,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1731,(R Z5684 u45 45),Z1731,Z1731⟩,⟨Z2872,(R Z6982 u28 28),Z2872,Z2872⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4474 u42 42) u106 106),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1079,(R (R (R Z5268 u42 42) u106 106) u107 107),Z1079,Z1079⟩,⟨(R (R Z1948 u46 46) u54 54),(R (R (R Z5784 u42 42) u53 53) u106 106),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z3355,Z7208,Z3355,Z3355⟩⟩,⟨⟨Z546,Z4698,Z546,Z546⟩,⟨(R u121 Z1268 121),(R Z5395 u45 45),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2194,(R u61 Z6215 61),Z2194,Z2194⟩,⟨Z3606,Z7479,Z3606,Z3606⟩⟩,⟨⟨(R u110 Z696 110),(R Z4873 u107 107),(R u110 Z696 110),(R u110 Z696 110)⟩,⟨Z1487,(R (R (R Z5565 u29 29) u45 45) u63 63),Z1487,Z1487⟩,⟨(R u121 Z2548 121),Z6757,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3863,(R Z7749 u28 28),Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3998,Z7824,(R u1 Z18 1)⟩,⟨(R u71 Z749 71),Z4926,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1588,(R (R Z5598 u42 42) u106 106),Z1588,Z1588⟩,⟨(R u116 Z2649 116),(R Z6839 u28 28),(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4283 u45 45),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z942 u20 20),(R Z5040 u112 112),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1814,(R (R Z5718 u107 107) u112 112),Z1814,Z1814⟩,⟨(R u121 Z2961 121),Z7050,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4562 u42 42) u106 106) u112 112),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1141 7),(R Z5312 u63 63),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1993 7),(R (R Z5827 u45 45) u63 63),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3439,Z7272,Z3439,Z3439⟩⟩,⟨⟨Z585,(R (R Z4774 u42 42) u106 106),Z585,Z585⟩,⟨(R (R Z1340 u94 94) u122 122),(R (R (R Z5472 u42 42) u63 63) u106 106),(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,⟨(R (R (R Z2290 u106 106) u107 107) u112 112),(R u61 Z6507 61),(R (R (R Z2290 u106 106) u107 107) u112 112),(R (R (R Z2290 u106 106) u107 107) u112 112)⟩,⟨Z3661,(R Z7590 u28 28),Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z35,Z4055,Z35,Z35⟩,⟨Z795,(R Z4958 u45 45),Z795,Z795⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5629 u45 45),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2713 116),Z6870,(R u116 Z2713 116),(R u116 Z2713 116)⟩⟩,⟨⟨Z295,(R Z4342 u112 112),Z295,Z295⟩,⟨(R u84 Z1008 84),(R (R Z5212 u42 42) u106 106),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u116 Z1847 116),(R (R (R (R Z5754 u42 42) u106 106) u107 107) u112 112),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u116 Z3105 116),(R Z7129 u28 28),(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨Z469,(R (R (R Z4587 u42 42) u63 63) u106 106),Z469,Z469⟩,⟨Z1186,Z5350,Z1186,Z1186⟩,⟨Z2032,(R (R Z5871 u53 53) u63 63),Z2032,Z2032⟩,⟨Z3498,(R Z7356 u28 28),Z3498,Z3498⟩⟩,⟨⟨Z631,(R Z4831 u112 112),Z631,Z631⟩,⟨Z1389,(R (R (R Z5522 u29 29) u42 42) u106 106),Z1389,Z1389⟩,⟨(R u126 (R u110 Z2394 110) 126),(R u61 Z6651 61),(R u126 (R u110 Z2394 110) 126),(R u126 (R u110 Z2394 110) 126)⟩,⟨Z3761,(R Z7646 u28 28),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4114,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u65 Z856 65),Z4989,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1692 65),(R (R (R Z5664 u42 42) u45 45) u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2854,Z6925,Z2854,Z2854⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4408 u29 29) u53 53),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1056,Z5247,Z1056,Z1056⟩,⟨Z1908,(R (R (R Z5772 u42 42) u106 106) u112 112),Z1908,Z1908⟩,⟨Z3323,Z7157,Z3323,Z3323⟩⟩,⟨⟨Z512,(R Z4654 u112 112),Z512,Z512⟩,⟨(R u84 Z1219 84),(R (R Z5377 u42 42) u106 106),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2069,(R u61 Z6083 61),Z2069,Z2069⟩,⟨Z3546,(R Z7434 u28 28),Z3546,Z3546⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4857,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1432,(R (R (R (R Z5547 u29 29) u42 42) u53 53) u106 106),Z1432,Z1432⟩,⟨Z2463,Z6739,Z2463,Z2463⟩,⟨Z3827,Z7714,Z3827,Z3827⟩⟩⟩,⟨⟨⟨Z163,Z4231,Z163,Z163⟩,⟨Z897,(R (R Z5015 u42 42) u106 106),Z897,Z897⟩,⟨Z1757,(R Z5690 u112 112),Z1757,Z1757⟩,⟨Z2876,(R Z6992 u28 28),Z2876,Z2876⟩⟩,⟨⟨(R u7 Z342 7),Z4490,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z5272 u42 42) u106 106),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1954,(R (R (R Z5788 u42 42) u63 63) u106 106),Z1954,Z1954⟩,⟨Z3375,(R Z7228 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z551,(R Z4714 u53 53),Z551,Z551⟩,⟨(R u121 Z1276 121),(R Z5417 u63 63),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2210 u41 41) u59 59),(R u61 Z6279 61),(R (R Z2210 u41 41) u59 59),(R (R Z2210 u41 41) u59 59)⟩,⟨Z3613,(R Z7502 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R u7 Z713 7),(R Z4877 u45 45),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R (R Z5571 u29 29) u63 63) u112 112),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R (R (R (R Z2581 u49 49) u52 52) u54 54) u58 58),(R Z6769 u28 28),(R (R (R (R Z2581 u49 49) u52 52) u54 54) u58 58),(R (R (R (R Z2581 u49 49) u52 52) u54 54) u58 58)⟩,⟨Z3875,(R Z7754 u28 28),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4011 u42 42) u106 106),Z7845,(R u65 Z22 65)⟩,⟨Z768,Z4931,Z768,Z768⟩,⟨Z1594,(R (R (R Z5609 u42 42) u45 45) u106 106),Z1594,Z1594⟩,⟨(R u116 (R u84 Z2696 84) 116),(R Z6843 u28 28),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩⟩,⟨⟨Z247,Z4303,Z247,Z247⟩,⟨(R u84 Z948 84),Z5044,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1818,(R Z5729 u45 45),Z1818,Z1818⟩,⟨(R u121 Z3045 121),Z7079,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4567 u42 42) u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u7 Z1149 7),Z5324,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2007 71),(R (R Z5836 u45 45) u63 63),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3447,Z7283,Z3447,Z3447⟩⟩,⟨⟨Z591,(R Z4783 u63 63),Z591,Z591⟩,⟨(R (R (R Z1363 u25 25) u28 28) u59 59),(R (R Z5484 u45 45) u53 53),(R (R (R Z1363 u25 25) u28 28) u59 59),(R (R (R Z1363 u25 25) u28 28) u59 59)⟩,⟨(R (R Z2294 u106 106) u112 112),(R u61 (R Z6543 u28 28) 61),(R (R Z2294 u106 106) u112 112),(R (R Z2294 u106 106) u112 112)⟩,⟨Z3668,Z7598,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4067 u29 29),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z806 u112 112),(R (R (R Z4969 u29 29) u42 42) u106 106),(R Z806 u112 112),(R Z806 u112 112)⟩,⟨Z1640,(R Z5635 u112 112),Z1640,Z1640⟩,⟨(R (R Z2767 u118 118) u125 125),Z6880,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z302 7),Z4362,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R (R (R Z5225 u29 29) u42 42) u106 106),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R u116 Z1861 116),(R (R (R Z5759 u42 42) u106 106) u107 107),(R u116 Z1861 116),(R u116 Z1861 116)⟩,⟨Z3255,(R Z7133 u28 28),Z3255,Z3255⟩⟩,⟨⟨Z483,(R Z4610 u107 107),Z483,Z483⟩,⟨Z1198,(R Z5356 u112 112),Z1198,Z1198⟩,⟨Z2042,(R u61 Z5975 61),Z2042,Z2042⟩,⟨Z3505,(R Z7361 u28 28),Z3505,Z3505⟩⟩,⟨⟨Z644,Z4836,Z644,Z644⟩,⟨Z1393,(R (R Z5533 u29 29) u107 107),Z1393,Z1393⟩,⟨Z2408,(R u61 Z6691 61),Z2408,Z2408⟩,⟨Z3775,Z7668,Z3775,Z3775⟩⟩⟩,⟨⟨⟨Z88,Z4206,Z88,Z88⟩,⟨Z871,(R Z4993 u107 107),Z871,Z871⟩,⟨(R u65 Z1700 65),(R (R Z5669 u42 42) u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2860,Z6942,Z2860,Z2860⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4417 u29 29) u63 63),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1067,Z5256,Z1067,Z1067⟩,⟨Z1919,(R (R Z5776 u42 42) u106 106),Z1919,Z1919⟩,⟨Z3328,(R Z7178 u28 28),Z3328,Z3328⟩⟩,⟨⟨Z519,(R Z4668 u112 112),Z519,Z519⟩,⟨Z1223,(R (R (R Z5381 u42 42) u63 63) u106 106),Z1223,Z1223⟩,⟨(R Z2078 u112 112),(R u61 Z6143 61),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨Z3564,(R Z7445 u28 28),Z3564,Z3564⟩⟩,⟨⟨Z680,(R (R Z4862 u42 42) u106 106),Z680,Z680⟩,⟨Z1436,(R (R Z5553 u29 29) u107 107),Z1436,Z1436⟩,⟨(R (R Z2478 u46 46) u64 64),Z6743,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3831,(R Z7737 u28 28),Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4246,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u84 Z903 84),(R (R Z5019 u42 42) u106 106),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R Z1762 u106 106),(R (R Z5704 u53 53) u63 63),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z6996 u28 28),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z362 71),Z4506,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1105,(R (R (R Z5276 u42 42) u63 63) u106 106),Z1105,Z1105⟩,⟨(R u110 Z1961 110),(R (R Z5799 u107 107) u112 112),(R u110 Z1961 110),(R u110 Z1961 110)⟩,⟨Z3385,(R Z7249 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z561,Z4724,Z561,Z561⟩,⟨Z1282,(R (R Z5433 u42 42) u106 106),Z1282,Z1282⟩,⟨Z2247,(R u61 Z6331 61),Z2247,Z2247⟩,⟨Z3618,Z7515,Z3618,Z3618⟩⟩,⟨⟨(R u7 Z720 7),(R Z4884 u112 112),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1559,(R (R Z5576 u29 29) u63 63),Z1559,Z1559⟩,⟨(R u116 Z2602 116),Z6789,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3915,(R Z7763 u28 28),Z3915,Z3915⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3947 u112 112),Z7778,(R u1 Z6 1)⟩,⟨(R u71 Z736 71),(R Z4890 u53 53),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1580,(R Z5584 u29 29),Z1580,Z1580⟩,⟨(R (R (R Z2635 u49 49) u52 52) u59 59),(R Z6808 u28 28),(R (R (R Z2635 u49 49) u52 52) u59 59),(R (R (R Z2635 u49 49) u52 52) u59 59)⟩⟩,⟨⟨(R u84 Z187 84),Z4266,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z908,(R Z5030 u45 45),Z908,Z908⟩,⟨Z1773,(R (R (R Z5710 u42 42) u106 106) u112 112),Z1773,Z1773⟩,⟨(R u116 Z2911 116),Z7027,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4539 u53 53),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5286 u45 45),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z1977,(R (R Z5817 u45 45) u112 112),Z1977,Z1977⟩,⟨Z3422,(R Z7254 u28 28),Z3422,Z3422⟩⟩,⟨⟨Z575,(R (R Z4741 u42 42) u106 106),Z575,Z575⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5452,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2252,(R u61 Z6387 61),Z2252,Z2252⟩,⟨Z3645,Z7532,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4026,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z778,Z4941,Z778,Z778⟩,⟨Z1601,(R (R Z5614 u42 42) u106 106),Z1601,Z1601⟩,⟨(R u116 Z2704 116),Z6853,(R u116 Z2704 116),(R u116 Z2704 116)⟩⟩,⟨⟨Z270,Z4318,Z270,Z270⟩,⟨(R u84 Z998 84),(R Z5056 u63 63),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1825,(R Z5736 u112 112),Z1825,Z1825⟩,⟨(R u121 Z3059 121),Z7103,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4578 u42 42) u106 106),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1169 71),(R (R Z5332 u29 29) u45 45),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2018 71),(R (R Z5848 u53 53) u112 112),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3458,(R Z7310 u28 28),Z3458,Z3458⟩⟩,⟨⟨Z596,(R Z4815 u29 29),Z596,Z596⟩,⟨Z1373,(R Z5504 u53 53),Z1373,Z1373⟩,⟨Z2332,(R u61 (R Z6567 u28 28) 61),Z2332,Z2332⟩,⟨Z3696,Z7613,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4083 u42 42) u106 106),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u1 Z814 1),(R Z4977 u29 29),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1657 u128 128),Z5650,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2831,Z6901,Z2831,Z2831⟩⟩,⟨⟨(R u71 Z318 71),(R (R (R Z4382 u29 29) u42 42) u106 106),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1023,(R (R Z5231 u29 29) u53 53),Z1023,Z1023⟩,⟨(R (R Z1896 u45 45) u53 53),(R (R (R (R Z5764 u42 42) u45 45) u53 53) u106 106),(R (R Z1896 u45 45) u53 53),(R (R Z1896 u45 45) u53 53)⟩,⟨(R (R Z3260 u125 125) u128 128),Z7146,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R Z491 u106 106),(R Z4625 u45 45),(R Z491 u106 106),(R Z491 u106 106)⟩,⟨(R Z1208 u20 20),Z5370,(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨Z2049,(R u61 Z6019 61),Z2049,Z2049⟩,⟨Z3524,Z7379,Z3524,Z3524⟩⟩,⟨⟨Z652,(R Z4845 u53 53),Z652,Z652⟩,⟨(R u84 Z1425 84),(R Z5540 u29 29),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2443,Z6727,Z2443,Z2443⟩,⟨Z3783,(R Z7692 u28 28),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4213 u42 42) u106 106),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z885 u20 20),(R (R Z5002 u42 42) u106 106),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1712,(R Z5677 u107 107),Z1712,Z1712⟩,⟨Z2866,Z6968,Z2866,Z2866⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4431 u42 42) u106 106),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1075,(R Z5264 u53 53),Z1075,Z1075⟩,⟨Z1931,(R (R Z5781 u42 42) u106 106),Z1931,Z1931⟩,⟨Z3351,Z7198,Z3351,Z3351⟩⟩,⟨⟨(R Z543 u107 107),Z4686,(R Z543 u107 107),(R Z543 u107 107)⟩,⟨Z1228,(R (R Z5390 u45 45) u112 112),Z1228,Z1228⟩,⟨(R u121 Z2126 121),(R u61 (R Z6195 u28 28) 61),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3572,Z7464,Z3572,Z3572⟩⟩,⟨⟨Z689,(R (R (R Z4867 u42 42) u63 63) u106 106),Z689,Z689⟩,⟨Z1443,(R (R (R Z5562 u29 29) u45 45) u53 53),Z1443,Z1443⟩,⟨(R u121 Z2542 121),Z6753,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3860,(R Z7744 u28 28),Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3986,Z7808,(R u1 Z15 1)⟩,⟨(R u71 Z745 71),Z4901,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1584,(R Z5589 u107 107),Z1584,Z1584⟩,⟨(R u116 Z2645 116),(R Z6829 u28 28),(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4278 u107 107),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z938 u20 20),(R Z5036 u112 112),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1791,(R (R Z5714 u42 42) u106 106),Z1791,Z1791⟩,⟨(R u121 Z2955 121),Z7044,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z386,(R (R (R Z4556 u42 42) u106 106) u107 107),Z386,Z386⟩,⟨(R u7 Z1135 7),(R Z5296 u112 112),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1987 7),(R (R Z5824 u45 45) u53 53),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3428,Z7262,Z3428,Z3428⟩⟩,⟨⟨Z579,Z4749,Z579,Z579⟩,⟨(R (R Z1337 u94 94) u122 122),(R (R Z5467 u42 42) u106 106),(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨Z2262,(R u61 (R Z6455 u28 28) 61),Z2262,Z2262⟩,⟨Z3653,Z7581,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4039,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z785,Z4946,Z785,Z785⟩,⟨Z1605,(R (R Z5625 u45 45) u112 112),Z1605,Z1605⟩,⟨(R u116 (R u84 Z2710 84) 116),Z6864,(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩⟩,⟨⟨Z292,(R (R Z4330 u42 42) u106 106),Z292,Z292⟩,⟨(R u116 (R u84 Z1005 84) 116),(R Z5200 u45 45),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1833,Z5750,Z1833,Z1833⟩,⟨(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u59 59) u64 64),Z7120,(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u59 59) u64 64),(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨Z446,(R (R Z4584 u42 42) u106 106),Z446,Z446⟩,⟨(R u71 Z1175 71),Z5341,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2023 71),(R (R Z5859 u53 53) u63 63),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3489,(R Z7343 u28 28),Z3489,Z3489⟩⟩,⟨⟨(R Z621 u45 45),Z4827,(R Z621 u45 45),(R Z621 u45 45)⟩,⟨Z1384,(R (R Z5517 u29 29) u53 53),Z1384,Z1384⟩,⟨(R Z2347 u125 125),(R u61 Z6615 61),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3757,(R Z7633 u28 28),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4102,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u65 Z847 65),Z4985,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u1 Z1666 1),(R Z5655 u45 45),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2851 u53 53) u63 63),Z6919,(R (R Z2851 u53 53) u63 63),(R (R Z2851 u53 53) u63 63)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4392 u29 29) u45 45),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1051,(R (R Z5237 u42 42) u106 106),Z1051,Z1051⟩,⟨Z1902,(R (R (R Z5768 u42 42) u106 106) u112 112),Z1902,Z1902⟩,⟨Z3318,Z7152,Z3318,Z3318⟩⟩,⟨⟨Z499,(R Z4640 u45 45),Z499,Z499⟩,⟨(R u84 Z1213 84),(R (R (R Z5374 u42 42) u45 45) u106 106),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2057,(R u61 Z6059 61),Z2057,Z2057⟩,⟨Z3533,(R Z7413 u28 28),Z3533,Z3533⟩⟩,⟨⟨Z663,(R Z4852 u112 112),Z663,Z663⟩,⟨(R u84 Z1429 84),(R (R (R (R Z5544 u29 29) u42 42) u106 106) u112 112),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R Z2451 u112 112),Z6735,(R Z2451 u112 112),(R Z2451 u112 112)⟩,⟨Z3823,Z7705,Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z156,(R Z4222 u45 45),Z156,Z156⟩,⟨(R u84 Z892 84),Z5010,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1739,(R Z5685 u45 45),Z1739,Z1739⟩,⟨Z2873,Z6985,Z2873,Z2873⟩⟩,⟨⟨(R u7 Z339 7),(R Z4478 u107 107),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1082,(R (R (R Z5269 u42 42) u45 45) u106 106),Z1082,Z1082⟩,⟨(R (R Z1950 u46 46) u54 54),(R (R (R (R Z5785 u42 42) u53 53) u63 63) u106 106),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z3357,Z7211,Z3357,Z3357⟩⟩,⟨⟨Z547,Z4702,Z547,Z547⟩,⟨(R u121 Z1270 121),(R (R Z5396 u45 45) u63 63),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2196,(R u61 Z6219 61),Z2196,Z2196⟩,⟨Z3609,Z7485,Z3609,Z3609⟩⟩,⟨⟨(R Z699 u94 94),(R Z4874 u107 107),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1490,(R (R Z5566 u29 29) u112 112),Z1490,Z1490⟩,⟨(R u121 Z2550 121),Z6759,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3864,(R Z7750 u28 28),Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4002,Z7827,(R u65 Z19 65)⟩,⟨(R u71 Z751 71),(R (R Z4927 u42 42) u106 106),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1589,Z5602,Z1589,Z1589⟩,⟨Z2652,(R Z6840 u28 28),Z2652,Z2652⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4288 u112 112),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z944 84),(R (R Z5041 u63 63) u112 112),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R Z1815 u107 107),(R Z5723 u107 107),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u121 Z2962 121),(R Z7072 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4563 u42 42) u106 106) u112 112),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1143 7),(R Z5318 u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1995 7),(R (R Z5832 u45 45) u53 53),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3443,Z7273,Z3443,Z3443⟩⟩,⟨⟨Z587,(R Z4775 u107 107),Z587,Z587⟩,⟨Z1341,(R Z5476 u107 107),Z1341,Z1341⟩,⟨(R (R (R Z2291 u106 106) u107 107) u112 112),(R u61 Z6515 61),(R (R (R Z2291 u106 106) u107 107) u112 112),(R (R (R Z2291 u106 106) u107 107) u112 112)⟩,⟨Z3663,(R Z7592 u28 28),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4058,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z796,(R Z4959 u112 112),Z796,Z796⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5630 u45 45),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2758,Z6874,Z2758,Z2758⟩⟩,⟨⟨Z296,Z4346,Z296,Z296⟩,⟨(R u116 (R u84 Z1009 84) 116),(R Z5214 u45 45),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R u116 Z1850 116),(R (R (R Z5755 u42 42) u106 106) u107 107),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u116 Z3117 116),(R Z7130 u28 28),(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨Z472,(R (R Z4590 u45 45) u107 107),Z472,Z472⟩,⟨Z1191,(R (R Z5353 u42 42) u106 106),Z1191,Z1191⟩,⟨Z2036,(R Z5872 u63 63),Z2036,Z2036⟩,⟨Z3500,(R Z7357 u28 28),Z3500,Z3500⟩⟩,⟨⟨Z635,Z4832,Z635,Z635⟩,⟨Z1390,(R Z5529 u29 29),Z1390,Z1390⟩,⟨(R (R u110 (R Z2396 u106 106) 110) u112 112),(R u61 Z6659 61),(R (R u110 (R Z2396 u106 106) 110) u112 112),(R (R u110 (R Z2396 u106 106) 110) u112 112)⟩,⟨Z3762,(R Z7647 u28 28),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4118 u63 63),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z859,(R Z4990 u63 63),Z859,Z859⟩,⟨(R u65 Z1694 65),(R (R (R Z5665 u42 42) u106 106) u112 112),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2855,(R Z6936 u28 28),Z2855,Z2855⟩⟩,⟨⟨(R u71 Z327 71),(R Z4411 u29 29),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1058,(R (R Z5248 u42 42) u106 106),Z1058,Z1058⟩,⟨Z1909,(R (R (R (R Z5773 u42 42) u63 63) u106 106) u112 112),Z1909,Z1909⟩,⟨Z3325,Z7158,Z3325,Z3325⟩⟩,⟨⟨Z514,(R (R Z4659 u53 53) u112 112),Z514,Z514⟩,⟨(R u84 Z1220 84),(R (R (R Z5378 u42 42) u53 53) u106 106),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2072,(R u61 Z6087 61),Z2072,Z2072⟩,⟨Z3547,Z7437,Z3547,Z3547⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R (R Z4859 u42 42) u106 106) u107 107),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1433,(R (R (R Z5548 u29 29) u42 42) u106 106),Z1433,Z1433⟩,⟨Z2472,Z6740,Z2472,Z2472⟩,⟨Z3828,Z7723,Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4239 u53 53),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z899,(R (R Z5016 u42 42) u106 106),Z899,Z899⟩,⟨(R Z1759 u106 106),(R Z5691 u112 112),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2877,(R Z6993 u28 28),Z2877,Z2877⟩⟩,⟨⟨(R u7 Z343 7),Z4494,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R (R Z5273 u42 42) u53 53) u106 106),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u110 Z1955 110),(R (R Z5794 u45 45) u107 107),(R u110 Z1955 110),(R u110 Z1955 110)⟩,⟨Z3378,(R Z7238 u28 28),Z3378,Z3378⟩⟩,⟨⟨Z553,(R Z4716 u53 53),Z553,Z553⟩,⟨(R u121 Z1277 121),(R (R (R Z5421 u29 29) u42 42) u106 106),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2212 u41 41) u59 59),(R u61 Z6307 61),(R (R Z2212 u41 41) u59 59),(R (R Z2212 u41 41) u59 59)⟩,⟨Z3615,Z7505,Z3615,Z3615⟩⟩,⟨⟨(R u7 Z714 7),(R Z4881 u45 45),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z5573 u29 29) u53 53),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R (R (R (R Z2582 u49 49) u52 52) u54 54) u58 58),Z6775,(R (R (R (R Z2582 u49 49) u52 52) u54 54) u58 58),(R (R (R (R Z2582 u49 49) u52 52) u54 54) u58 58)⟩,⟨Z3881,(R Z7755 u28 28),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4014 u107 107),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z770,Z4934,Z770,Z770⟩,⟨Z1595,(R (R (R Z5610 u42 42) u106 106) u112 112),Z1595,Z1595⟩,⟨(R u116 (R u84 Z2699 84) 116),(R Z6844 u28 28),(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩⟩,⟨⟨Z262,Z4306,Z262,Z262⟩,⟨(R u84 Z950 84),(R Z5046 u63 63),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1819,(R Z5730 u45 45),Z1819,Z1819⟩,⟨(R u121 Z3046 121),Z7088,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4570 u42 42) u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1158 71),Z5325,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2010 71),(R (R Z5837 u45 45) u63 63),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3449,Z7284,Z3449,Z3449⟩⟩,⟨⟨Z592,(R Z4785 u29 29),Z592,Z592⟩,⟨(R (R (R Z1364 u25 25) u28 28) u59 59),(R Z5486 u45 45),(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R (R Z1364 u25 25) u28 28) u59 59)⟩,⟨(R u110 Z2323 110),(R u61 (R Z6547 u28 28) 61),(R u110 Z2323 110),(R u110 Z2323 110)⟩,⟨Z3670,Z7602,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4071,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z807 u112 112),(R (R Z4971 u29 29) u45 45),(R Z807 u112 112),(R Z807 u112 112)⟩,⟨Z1649,(R Z5636 u112 112),Z1649,Z1649⟩,⟨(R (R Z2769 u118 118) u125 125),Z6893,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4365 u63 63),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u116 (R u84 Z1014 84) 116),(R (R Z5226 u29 29) u107 107),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨(R u116 Z1864 116),(R (R (R (R Z5760 u42 42) u63 63) u106 106) u107 107),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨Z3256,(R Z7136 u28 28),Z3256,Z3256⟩⟩,⟨⟨Z487,(R Z4614 u107 107),Z487,Z487⟩,⟨Z1202,(R (R Z5363 u42 42) u106 106),Z1202,Z1202⟩,⟨Z2044,(R u61 (R Z5991 u28 28) 61),Z2044,Z2044⟩,⟨Z3506,Z7370,Z3506,Z3506⟩⟩,⟨⟨Z646,(R Z4837 u63 63),Z646,Z646⟩,⟨Z1421,(R (R Z5534 u29 29) u45 45),Z1421,Z1421⟩,⟨(R (R Z2425 u45 45) u63 63),(R u61 Z6699 61),(R (R Z2425 u45 45) u63 63),(R (R Z2425 u45 45) u63 63)⟩,⟨Z3776,Z7669,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4207,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z873,(R Z4995 u112 112),Z873,Z873⟩,⟨(R u65 Z1701 65),(R (R Z5670 u42 42) u106 106),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2862,(R Z6949 u28 28),Z2862,Z2862⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4419 u29 29) u63 63),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1070,(R Z5257 u63 63),Z1070,Z1070⟩,⟨Z1921,(R (R Z5777 u42 42) u106 106),Z1921,Z1921⟩,⟨Z3333,Z7181,Z3333,Z3333⟩⟩,⟨⟨Z522,(R (R Z4670 u63 63) u112 112),Z522,Z522⟩,⟨Z1224,(R (R Z5382 u45 45) u107 107),Z1224,Z1224⟩,⟨Z2079,(R u61 Z6151 61),Z2079,Z2079⟩,⟨Z3566,(R Z7446 u28 28),Z3566,Z3566⟩⟩,⟨⟨(R u110 Z682 110),(R (R Z4863 u42 42) u106 106),(R u110 Z682 110),(R u110 Z682 110)⟩,⟨(R u84 Z1437 84),(R (R Z5556 u29 29) u107 107),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R Z2479 u64 64),Z6744,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3832,(R Z7740 u28 28),Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4254,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z904 84),(R (R (R Z5020 u42 42) u63 63) u106 106),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R Z1763 u106 106),Z5705,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z6997 u28 28),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4510 u63 63),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1108,(R (R Z5278 u107 107) u112 112),Z1108,Z1108⟩,⟨Z1963,(R (R Z5800 u107 107) u112 112),Z1963,Z1963⟩,⟨Z3386,(R Z7250 u28 28),Z3386,Z3386⟩⟩,⟨⟨Z564,(R Z4730 u63 63),Z564,Z564⟩,⟨Z1288,(R Z5435 u45 45),Z1288,Z1288⟩,⟨Z2248,(R u61 Z6335 61),Z2248,Z2248⟩,⟨Z3619,Z7518,Z3619,Z3619⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4885 u53 53) u112 112),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1574 u29 29),(R Z5578 u29 29),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R (R Z2611 u118 118) u122 122),Z6790,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,⟨Z3931,(R Z7765 u28 28),Z3931,Z3931⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z3971 u63 63),Z7787,(R u1 Z7 1)⟩,⟨(R u71 Z739 71),(R Z4893 u63 63),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1581,(R (R Z5585 u29 29) u63 63),Z1581,Z1581⟩,⟨(R (R (R Z2637 u49 49) u52 52) u59 59),Z6811,(R (R (R Z2637 u49 49) u52 52) u59 59),(R (R (R Z2637 u49 49) u52 52) u59 59)⟩⟩,⟨⟨Z189,Z4272,Z189,Z189⟩,⟨Z909,(R (R Z5032 u45 45) u53 53),Z909,Z909⟩,⟨Z1779,(R (R Z5711 u42 42) u106 106),Z1779,Z1779⟩,⟨Z2914,Z7038,Z2914,Z2914⟩⟩,⟨⟨(R u71 Z368 71),Z4542,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5290 u45 45),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u7 Z1981 7),(R (R (R Z5819 u45 45) u53 53) u112 112),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3424,(R Z7256 u28 28),Z3424,Z3424⟩⟩,⟨⟨Z576,Z4745,Z576,Z576⟩,⟨Z1322,(R (R Z5454 u42 42) u106 106),Z1322,Z1322⟩,⟨Z2259,(R u61 (R Z6411 u28 28) 61),Z2259,Z2259⟩,⟨Z3647,Z7547,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4030,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z779,(R (R Z4942 u42 42) u106 106),Z779,Z779⟩,⟨Z1602,(R (R Z5615 u42 42) u106 106),Z1602,Z1602⟩,⟨(R u116 (R u84 Z2705 84) 116),Z6856,(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩⟩,⟨⟨Z287,Z4321,Z287,Z287⟩,⟨(R u84 Z999 84),Z5197,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1827,Z5745,Z1827,Z1827⟩,⟨(R Z3069 u107 107),Z7106,(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4579 u42 42) u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z1171 71),(R (R Z5333 u29 29) u112 112),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2019 71),(R (R (R Z5849 u53 53) u63 63) u112 112),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3469,Z7313,Z3469,Z3469⟩⟩,⟨⟨Z597,(R (R (R Z4816 u29 29) u42 42) u106 106),Z597,Z597⟩,⟨Z1374,(R Z5510 u29 29),Z1374,Z1374⟩,⟨Z2334,(R u61 Z6587 61),Z2334,Z2334⟩,⟨Z3716,Z7614,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4086 u107 107),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u1 Z823 1),Z4979,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z5652 u63 63),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2832,(R Z6907 u28 28),Z2832,Z2832⟩⟩,⟨⟨(R u71 Z319 71),(R (R (R Z4383 u29 29) u42 42) u106 106),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1044 u29 29),(R Z5232 u29 29),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R (R Z1897 u45 45) u53 53),(R (R (R Z5765 u42 42) u45 45) u106 106),(R (R Z1897 u45 45) u53 53),(R (R Z1897 u45 45) u53 53)⟩,⟨(R (R Z3261 u125 125) u128 128),Z7147,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R Z492 u106 106),(R Z4627 u45 45),(R Z492 u106 106),(R Z492 u106 106)⟩,⟨(R u84 Z1209 84),Z5371,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2050,(R u61 Z6031 61),Z2050,Z2050⟩,⟨Z3528,Z7388,Z3528,Z3528⟩⟩,⟨⟨Z653,Z4847,Z653,Z653⟩,⟨Z1426,(R (R Z5541 u29 29) u63 63),Z1426,Z1426⟩,⟨(R (R Z2448 u107 107) u112 112),Z6728,(R (R Z2448 u107 107) u112 112),(R (R Z2448 u107 107) u112 112)⟩,⟨Z3784,(R Z7693 u28 28),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4214 u42 42) u106 106),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z887 u20 20),(R Z5005 u112 112),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1718,(R Z5678 u107 107),Z1718,Z1718⟩,⟨Z2868,(R Z6972 u28 28),Z2868,Z2868⟩⟩,⟨⟨(R u7 Z336 7),Z4462,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1076,Z5266,Z1076,Z1076⟩,⟨Z1937,(R (R (R Z5782 u42 42) u63 63) u106 106),Z1937,Z1937⟩,⟨Z3352,Z7199,Z3352,Z3352⟩⟩,⟨⟨(R Z544 u107 107),Z4688,(R Z544 u107 107),(R Z544 u107 107)⟩,⟨Z1232,(R Z5391 u45 45),Z1232,Z1232⟩,⟨(R u121 Z2128 121),(R u61 Z6199 61),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3574,Z7470,Z3574,Z3574⟩⟩,⟨⟨(R u110 Z691 110),(R (R Z4869 u107 107) u112 112),(R u110 Z691 110),(R u110 Z691 110)⟩,⟨Z1484,(R (R Z5563 u29 29) u45 45),Z1484,Z1484⟩,⟨(R u121 Z2544 121),(R Z6754 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3861,(R Z7747 u28 28),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3990,Z7814,(R u1 Z16 1)⟩,⟨(R u71 Z746 71),(R Z4902 u63 63),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1585,(R Z5594 u53 53),Z1585,Z1585⟩,⟨(R u116 Z2646 116),Z6832,(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4281 u45 45),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z940 u20 20),(R (R Z5038 u53 53) u112 112),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1792,(R (R Z5715 u42 42) u106 106),Z1792,Z1792⟩,⟨(R u121 Z2956 121),Z7046,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z387,(R (R (R Z4558 u42 42) u45 45) u106 106),Z387,Z387⟩,⟨(R u7 Z1137 7),(R Z5302 u63 63),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1990 7),(R Z5825 u45 45),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3433,Z7265,Z3433,Z3433⟩⟩,⟨⟨Z583,(R Z4750 u63 63),Z583,Z583⟩,⟨(R Z1338 u122 122),(R (R (R Z5469 u42 42) u53 53) u106 106),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2288,(R u61 (R Z6495 u28 28) 61),Z2288,Z2288⟩,⟨Z3656,(R Z7588 u28 28),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4042,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z787,Z4950,Z787,Z787⟩,⟨Z1606,(R Z5626 u45 45),Z1606,Z1606⟩,⟨(R u116 (R u84 Z2711 84) 116),Z6865,(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩⟩,⟨⟨Z293,(R Z4334 u107 107),Z293,Z293⟩,⟨(R u116 (R u84 Z1006 84) 116),Z5206,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1836,(R Z5752 u63 63),Z1836,Z1836⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64),Z7121,(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64),(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64)⟩⟩,⟨⟨Z452,(R (R (R Z4585 u42 42) u63 63) u106 106),Z452,Z452⟩,⟨Z1182,(R (R Z5342 u42 42) u106 106),Z1182,Z1182⟩,⟨Z2030,(R Z5861 u63 63),Z2030,Z2030⟩,⟨Z3491,Z7346,Z3491,Z3491⟩⟩,⟨⟨(R (R Z625 u29 29) u45 45),(R (R Z4828 u42 42) u106 106),(R (R Z625 u29 29) u45 45),(R (R Z625 u29 29) u45 45)⟩,⟨Z1386,(R Z5519 u29 29),Z1386,Z1386⟩,⟨(R u126 (R u110 Z2382 110) 126),(R u61 Z6635 61),(R u126 (R u110 Z2382 110) 126),(R u126 (R u110 Z2382 110) 126)⟩,⟨Z3759,Z7636,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4110,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u65 Z849 65),(R Z4987 u53 53),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u1 Z1672 1),Z5661,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2852,(R Z6922 u28 28),Z2852,Z2852⟩⟩,⟨⟨(R u71 Z324 71),(R Z4399 u29 29),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1053,(R Z5239 u45 45),Z1053,Z1053⟩,⟨Z1903,(R (R (R (R Z5770 u42 42) u53 53) u106 106) u112 112),Z1903,Z1903⟩,⟨Z3319,Z7153,Z3319,Z3319⟩⟩,⟨⟨Z503,(R (R Z4646 u45 45) u63 63),Z503,Z503⟩,⟨(R u84 Z1215 84),(R (R (R Z5375 u42 42) u106 106) u112 112),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2059,(R u61 (R Z6063 u28 28) 61),Z2059,Z2059⟩,⟨Z3534,Z7419,Z3534,Z3534⟩⟩,⟨⟨(R Z673 u30 30),(R Z4855 u53 53),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1430,(R (R (R Z5545 u29 29) u42 42) u106 106),Z1430,Z1430⟩,⟨(R (R Z2452 u107 107) u112 112),Z6737,(R (R Z2452 u107 107) u112 112),(R (R Z2452 u107 107) u112 112)⟩,⟨Z3824,Z7708,Z3824,Z3824⟩⟩⟩,⟨⟨⟨Z159,(R Z4223 u45 45),Z159,Z159⟩,⟨(R u84 Z894 84),(R (R (R Z5013 u42 42) u45 45) u106 106),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1744,(R (R Z5686 u45 45) u63 63),Z1744,Z1744⟩,⟨Z2874,Z6987,Z2874,Z2874⟩⟩,⟨⟨(R u7 Z340 7),(R Z4482 u45 45),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1088,(R (R (R Z5270 u42 42) u106 106) u112 112),Z1088,Z1088⟩,⟨Z1951,(R (R Z5786 u42 42) u106 106),Z1951,Z1951⟩,⟨Z3359,Z7220,Z3359,Z3359⟩⟩,⟨⟨Z548,(R Z4706 u63 63),Z548,Z548⟩,⟨(R u121 Z1271 121),Z5406,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2198,(R u61 Z6231 61),Z2198,Z2198⟩,⟨Z3610,(R Z7491 u28 28),Z3610,Z3610⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4875 u63 63) u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R (R Z5568 u29 29) u53 53) u112 112),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u121 Z2551 121),Z6760,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3866,(R Z7751 u28 28),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4006,Z7829,(R u65 Z20 65)⟩,⟨Z758,(R Z4929 u45 45),Z758,Z758⟩,⟨Z1591,Z5605,Z1591,Z1591⟩,⟨Z2656,(R Z6841 u28 28),Z2656,Z2656⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4290,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z945 84),Z5042,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R Z1816 u107 107),(R Z5726 u45 45),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u121 Z2963 121),Z7075,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4564 u42 42) u106 106) u112 112),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u7 Z1146 7),(R Z5319 u45 45),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1996 7),(R (R Z5833 u45 45) u53 53),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3445,Z7274,Z3445,Z3445⟩⟩,⟨⟨Z588,(R Z4777 u112 112),Z588,Z588⟩,⟨Z1358,(R (R Z5481 u45 45) u112 112),Z1358,Z1358⟩,⟨(R (R Z2292 u106 106) u107 107),(R u61 Z6519 61),(R (R Z2292 u106 106) u107 107),(R (R Z2292 u106 106) u107 107)⟩,⟨Z3665,(R Z7593 u28 28),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4059,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z798,Z4963,Z798,Z798⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5632 u112 112),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2761,Z6875,Z2761,Z2761⟩⟩,⟨⟨Z297,Z4350,Z297,Z297⟩,⟨(R u84 Z1010 84),(R Z5221 u63 63),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u116 Z1858 116),(R (R (R (R Z5757 u42 42) u53 53) u106 106) u107 107),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R (R Z3120 u122 122) u128 128),(R Z7131 u28 28),(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩,⟨⟨Z478,(R (R Z4594 u107 107) u112 112),Z478,Z478⟩,⟨Z1196,(R Z5354 u107 107),Z1196,Z1196⟩,⟨Z2038,(R u61 Z5963 61),Z2038,Z2038⟩,⟨Z3501,(R Z7358 u28 28),Z3501,Z3501⟩⟩,⟨⟨Z637,(R Z4834 u53 53),Z637,Z637⟩,⟨Z1391,(R (R Z5531 u29 29) u63 63),Z1391,Z1391⟩,⟨Z2401,(R u61 Z6663 61),Z2401,Z2401⟩,⟨Z3763,(R Z7648 u28 28),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4191,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z864,Z4991,Z864,Z864⟩,⟨(R u65 Z1695 65),(R (R Z5666 u42 42) u106 106),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2856,Z6939,Z2856,Z2856⟩⟩,⟨⟨(R u71 Z328 71),(R Z4414 u29 29),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1062,(R Z5254 u53 53),Z1062,Z1062⟩,⟨Z1911,(R (R Z5774 u42 42) u106 106),Z1911,Z1911⟩,⟨Z3326,Z7163,Z3326,Z3326⟩⟩,⟨⟨Z515,(R Z4663 u112 112),Z515,Z515⟩,⟨(R u84 Z1221 84),(R (R Z5379 u42 42) u106 106),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2075,(R u61 Z6111 61),Z2075,Z2075⟩,⟨Z3548,Z7440,Z3548,Z3548⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R (R Z4860 u42 42) u45 45) u106 106),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u84 Z1434 84),(R (R (R Z5549 u29 29) u42 42) u106 106),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6741,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3829,Z7727,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4242,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u84 Z901 84),(R (R (R Z5017 u42 42) u53 53) u106 106),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R Z1760 u106 106),(R Z5702 u53 53),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2878,(R Z6994 u28 28),Z2878,Z2878⟩⟩,⟨⟨(R u7 Z344 7),(R Z4498 u53 53),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z5274 u42 42) u106 106),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1957,(R (R (R Z5795 u45 45) u63 63) u107 107),Z1957,Z1957⟩,⟨Z3382,Z7241,Z3382,Z3382⟩⟩,⟨⟨Z555,(R (R Z4719 u53 53) u63 63),Z555,Z555⟩,⟨(R u121 Z1279 121),(R Z5429 u29 29),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2213 u41 41) u59 59),(R u61 (R Z6311 u28 28) 61),(R (R Z2213 u41 41) u59 59),(R (R Z2213 u41 41) u59 59)⟩,⟨Z3616,Z7508,Z3616,Z3616⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4882 u45 45) u63 63),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1553,(R Z5574 u29 29),Z1553,Z1553⟩,⟨(R (R (R Z2585 u49 49) u54 54) u58 58),(R Z6783 u28 28),(R (R (R Z2585 u49 49) u54 54) u58 58),(R (R (R Z2585 u49 49) u54 54) u58 58)⟩,⟨Z3895,(R Z7759 u28 28),Z3895,Z3895⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4018 u45 45),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z771,Z4935,Z771,Z771⟩,⟨Z1597,(R (R Z5611 u42 42) u106 106),Z1597,Z1597⟩,⟨(R u116 (R u84 Z2701 84) 116),(R Z6845 u28 28),(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩⟩,⟨⟨Z267,(R Z4310 u63 63),Z267,Z267⟩,⟨(R u84 Z952 84),(R Z5051 u53 53),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1820,(R (R Z5731 u45 45) u63 63),Z1820,Z1820⟩,⟨(R u121 Z3048 121),(R Z7097 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4573 u42 42) u53 53) u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1163 71),(R Z5329 u29 29),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2012 71),(R (R Z5839 u53 53) u112 112),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3452,Z7289,Z3452,Z3452⟩⟩,⟨⟨Z593,(R (R Z4789 u42 42) u106 106),Z593,Z593⟩,⟨(R (R (R Z1365 u25 25) u28 28) u59 59),(R Z5489 u112 112),(R (R (R Z1365 u25 25) u28 28) u59 59),(R (R (R Z1365 u25 25) u28 28) u59 59)⟩,⟨(R u110 Z2325 110),(R u61 (R Z6551 u28 28) 61),(R u110 Z2325 110),(R u110 Z2325 110)⟩,⟨Z3672,Z7605,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4074,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z808 u112 112),(R (R Z4972 u29 29) u112 112),(R Z808 u112 112),(R Z808 u112 112)⟩,⟨(R (R Z1654 u94 94) u128 128),(R (R Z5637 u63 63) u112 112),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R (R Z2770 u118 118) u125 125),Z6894,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4370 u29 29),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R (R Z5227 u29 29) u45 45),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1866,(R (R (R (R Z5761 u42 42) u45 45) u106 106) u112 112),Z1866,Z1866⟩,⟨Z3257,Z7138,Z3257,Z3257⟩⟩,⟨⟨(R Z488 u106 106),(R (R Z4618 u63 63) u107 107),(R Z488 u106 106),(R Z488 u106 106)⟩,⟨(R Z1203 u20 20),(R Z5364 u107 107),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2045,(R u61 Z6003 61),Z2045,Z2045⟩,⟨Z3517,Z7373,Z3517,Z3517⟩⟩,⟨⟨Z647,(R (R Z4839 u42 42) u106 106),Z647,Z647⟩,⟨(R u84 Z1422 84),(R (R Z5535 u29 29) u112 112),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R Z2426 u63 63),Z6713,(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3778,Z7682,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4210,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z882,(R Z4998 u53 53),Z882,Z882⟩,⟨(R u65 Z1703 65),(R (R (R Z5671 u42 42) u63 63) u106 106),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2863,Z6955,Z2863,Z2863⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4420 u29 29) u63 63),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1072,(R (R Z5258 u42 42) u106 106),Z1072,Z1072⟩,⟨Z1924,(R (R (R Z5778 u42 42) u63 63) u106 106),Z1924,Z1924⟩,⟨Z3335,Z7191,Z3335,Z3335⟩⟩,⟨⟨Z525,Z4674,Z525,Z525⟩,⟨(R u84 Z1225 84),(R (R Z5383 u107 107) u112 112),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R Z2080 u112 112),(R u61 Z6155 61),(R Z2080 u112 112),(R Z2080 u112 112)⟩,⟨Z3568,(R Z7449 u28 28),Z3568,Z3568⟩⟩,⟨⟨Z683,(R (R (R Z4864 u42 42) u53 53) u106 106),Z683,Z683⟩,⟨(R u84 Z1438 84),(R (R Z5557 u29 29) u107 107),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6745,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3854,(R Z7741 u28 28),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4258 u29 29),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u84 Z905 84),(R Z5026 u107 107),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R Z1764 u106 106),(R Z5706 u63 63),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R (R Z2902 u54 54) u64 64),Z7012,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4514 u42 42) u106 106),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1114,(R Z5283 u107 107),Z1114,Z1114⟩,⟨(R u110 Z1965 110),(R Z5805 u107 107),(R u110 Z1965 110),(R u110 Z1965 110)⟩,⟨Z3388,(R Z7251 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R Z569 u28 28),Z4734,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),(R (R Z5444 u42 42) u106 106),(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58)⟩,⟨Z2249,(R u61 (R Z6363 u28 28) 61),Z2249,Z2249⟩,⟨Z3620,(R Z7522 u28 28),Z3620,Z3620⟩⟩,⟨⟨(R u7 Z723 7),(R Z4886 u112 112),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1576 u29 29) u63 63),(R (R Z5581 u29 29) u53 53),(R (R Z1576 u29 29) u63 63),(R (R Z1576 u29 29) u63 63)⟩,⟨Z2613,(R Z6796 u28 28),Z2613,Z2613⟩,⟨(R (R Z3935 u42 42) u106 106),Z7769,(R (R Z3935 u42 42) u106 106),(R (R Z3935 u42 42) u106 106)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3974,Z7798,(R u1 Z12 1)⟩,⟨(R u71 Z740 71),(R Z4898 u53 53),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1582,(R (R Z5586 u29 29) u63 63),Z1582,Z1582⟩,⟨(R u116 Z2640 116),Z6814,(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨Z194,(R (R Z4274 u42 42) u106 106),Z194,Z194⟩,⟨Z915,(R Z5033 u45 45),Z915,Z915⟩,⟨Z1787,(R (R Z5712 u42 42) u106 106),Z1787,Z1787⟩,⟨(R u116 Z2923 116),Z7040,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨(R u71 Z369 71),Z4548,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5292 u112 112),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u7 Z1984 7),(R (R Z5820 u45 45) u112 112),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3425,Z7258,Z3425,Z3425⟩⟩,⟨⟨Z577,(R Z4747 u53 53),Z577,Z577⟩,⟨Z1328,Z5462,Z1328,Z1328⟩,⟨Z2260,(R u61 Z6423 61),Z2260,Z2260⟩,⟨Z3649,Z7548,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4034 u53 53),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z780,(R Z4943 u107 107),Z780,Z780⟩,⟨Z1603,(R (R (R Z5616 u42 42) u63 63) u106 106),Z1603,Z1603⟩,⟨(R u116 (R u84 Z2707 84) 116),Z6858,(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩⟩,⟨⟨Z289,Z4322,Z289,Z289⟩,⟨(R u116 (R u84 Z1000 84) 116),(R (R Z5198 u42 42) u106 106),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1829,(R Z5748 u53 53),Z1829,Z1829⟩,⟨Z3071,(R Z7108 u28 28),Z3071,Z3071⟩⟩,⟨⟨Z436,(R (R Z4582 u42 42) u106 106),Z436,Z436⟩,⟨(R u71 Z1172 71),(R Z5334 u29 29),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2021 71),(R Z5850 u112 112),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3471,Z7325,Z3471,Z3471⟩⟩,⟨⟨Z598,(R Z4824 u29 29),Z598,Z598⟩,⟨Z1379,(R (R (R Z5511 u29 29) u42 42) u106 106),Z1379,Z1379⟩,⟨Z2336,(R u61 Z6603 61),Z2336,Z2336⟩,⟨Z3755,Z7623,Z3755,Z3755⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4097,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u65 Z843 65),(R (R Z4981 u42 42) u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1659,(R (R Z5653 u42 42) u106 106),Z1659,Z1659⟩,⟨(R Z2848 u53 53),Z6910,(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R Z4384 u29 29) u42 42) u106 106),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1046 u53 53),(R Z5233 u29 29),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1898,(R (R (R Z5766 u42 42) u45 45) u106 106),Z1898,Z1898⟩,⟨(R Z3263 u125 125),Z7148,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z493,(R Z4630 u45 45),Z493,Z493⟩,⟨Z1210,(R Z5372 u63 63),Z1210,Z1210⟩,⟨Z2052,(R u61 Z6043 61),Z2052,Z2052⟩,⟨Z3530,(R Z7401 u28 28),Z3530,Z3530⟩⟩,⟨⟨Z654,(R Z4848 u63 63),Z654,Z654⟩,⟨Z1427,(R (R (R (R Z5542 u29 29) u42 42) u106 106) u107 107),Z1427,Z1427⟩,⟨(R (R Z2449 u107 107) u112 112),Z6731,(R (R Z2449 u107 107) u112 112),(R (R Z2449 u107 107) u112 112)⟩,⟨Z3789,(R Z7694 u28 28),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4215 u42 42) u106 106),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z888 u20 20),(R Z5008 u53 53),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1724,(R (R Z5683 u45 45) u53 53),Z1724,Z1724⟩,⟨Z2869,Z6978,Z2869,Z2869⟩⟩,⟨⟨(R u7 Z337 7),(R Z4466 u63 63),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1077,(R Z5267 u63 63),Z1077,Z1077⟩,⟨(R (R Z1945 u46 46) u54 54),(R (R (R Z5783 u42 42) u53 53) u106 106),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z3353,(R Z7205 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R Z545 u107 107),(R Z4691 u63 63),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u121 Z1265 121),(R Z5394 u45 45),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z2131 u106 106) u107 107),(R u61 Z6203 61),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨Z3579,Z7471,Z3579,Z3579⟩⟩,⟨⟨(R u110 Z693 110),(R Z4870 u107 107),(R u110 Z693 110),(R u110 Z693 110)⟩,⟨Z1485,(R (R Z5564 u29 29) u45 45),Z1485,Z1485⟩,⟨(R u121 Z2547 121),Z6755,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3862,(R Z7748 u28 28),Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z3994 u29 29),Z7823,(R u1 Z17 1)⟩,⟨(R u71 Z748 71),Z4925,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1586,Z5595,Z1586,Z1586⟩,⟨(R u116 Z2647 116),Z6835,(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4282 u45 45),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z941 u20 20),(R Z5039 u112 112),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z1813 u107 107),(R (R (R Z5716 u42 42) u63 63) u106 106),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u121 Z2957 121),Z7049,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4559 u42 42) u45 45) u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1139 7),Z5310,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1992 7),(R Z5826 u45 45),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3437,Z7268,Z3437,Z3437⟩⟩,⟨⟨Z584,Z4771,Z584,Z584⟩,⟨(R (R Z1339 u94 94) u122 122),(R (R Z5470 u42 42) u106 106),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨(R (R (R Z2289 u106 106) u107 107) u112 112),(R u61 Z6503 61),(R (R (R Z2289 u106 106) u107 107) u112 112),(R (R (R Z2289 u106 106) u107 107) u112 112)⟩,⟨Z3658,(R Z7589 u28 28),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4046 u63 63),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z790,(R (R Z4956 u42 42) u106 106),Z790,Z790⟩,⟨Z1614,(R (R Z5628 u45 45) u53 53),Z1614,Z1614⟩,⟨(R u116 (R u84 Z2712 84) 116),Z6866,(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩⟩,⟨⟨Z294,(R Z4338 u45 45),Z294,Z294⟩,⟨(R u84 Z1007 84),Z5209,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R Z1839 u52 52),(R (R (R (R Z5753 u42 42) u45 45) u106 106) u107 107),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z7124,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R Z462 u42 42),(R (R (R Z4586 u42 42) u63 63) u106 106),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1184,(R Z5344 u45 45),Z1184,Z1184⟩,⟨Z2031,(R (R Z5870 u53 53) u63 63),Z2031,Z2031⟩,⟨Z3495,(R Z7355 u28 28),Z3495,Z3495⟩⟩,⟨⟨Z628,(R Z4830 u45 45),Z628,Z628⟩,⟨Z1388,(R Z5521 u29 29),Z1388,Z1388⟩,⟨(R u126 (R u110 Z2384 110) 126),(R u61 Z6639 61),(R u126 (R u110 Z2384 110) 126),(R u126 (R u110 Z2384 110) 126)⟩,⟨Z3760,Z7639,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4111,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u65 Z854 65),Z4988,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1689 65),(R (R (R Z5663 u42 42) u106 106) u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2853,Z6923,Z2853,Z2853⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4407 u29 29) u53 53),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1054,Z5244,Z1054,Z1054⟩,⟨Z1905,(R (R (R Z5771 u42 42) u106 106) u112 112),Z1905,Z1905⟩,⟨Z3321,Z7154,Z3321,Z3321⟩⟩,⟨⟨Z509,(R Z4650 u112 112),Z509,Z509⟩,⟨Z1217,(R (R Z5376 u42 42) u106 106),Z1217,Z1217⟩,⟨Z2062,(R u61 Z6075 61),Z2062,Z2062⟩,⟨Z3545,Z7420,Z3545,Z3545⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4856,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u84 Z1431 84),(R (R (R Z5546 u29 29) u42 42) u106 106),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2461,(R Z6738 u28 28),Z2461,Z2461⟩,⟨Z3825,Z7713,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4227 u112 112),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z895,(R (R (R Z5014 u42 42) u106 106) u112 112),Z895,Z895⟩,⟨Z1750,(R (R Z5689 u53 53) u112 112),Z1750,Z1750⟩,⟨Z2875,Z6988,Z2875,Z2875⟩⟩,⟨⟨(R u7 Z341 7),(R Z4486 u112 112),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5271 u42 42) u106 106),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u110 Z1952 110),(R (R (R Z5787 u42 42) u63 63) u106 106),(R u110 Z1952 110),(R u110 Z1952 110)⟩,⟨Z3373,Z7223,Z3373,Z3373⟩⟩,⟨⟨Z550,(R Z4711 u53 53),Z550,Z550⟩,⟨(R u121 Z1274 121),(R Z5407 u63 63),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2207,(R u61 (R Z6255 u28 28) 61),Z2207,Z2207⟩,⟨Z3611,Z7494,Z3611,Z3611⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4876 u45 45) u112 112),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R Z5569 u29 29) u112 112),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2560,Z6761,Z2560,Z2560⟩,⟨Z3868,(R Z7753 u28 28),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4010 u42 42) u106 106),Z7843,(R u65 Z21 65)⟩,⟨Z762,(R Z4930 u112 112),Z762,Z762⟩,⟨Z1592,(R (R (R Z5608 u42 42) u106 106) u107 107),Z1592,Z1592⟩,⟨Z2665,(R Z6842 u28 28),Z2665,Z2665⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4291,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z947 84),(R Z5043 u53 53),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R Z1817 u107 107),(R (R Z5728 u45 45) u53 53),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7078,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4566 u42 42) u106 106),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u7 Z1148 7),(R Z5320 u112 112),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1997 7),(R Z5835 u45 45),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3446,Z7275,Z3446,Z3446⟩⟩,⟨⟨Z590,Z4782,Z590,Z590⟩,⟨(R (R Z1362 u25 25) u28 28),(R Z5482 u45 45),(R (R Z1362 u25 25) u28 28),(R (R Z1362 u25 25) u28 28)⟩,⟨(R (R Z2293 u107 107) u112 112),(R u61 (R Z6539 u28 28) 61),(R (R Z2293 u107 107) u112 112),(R (R Z2293 u107 107) u112 112)⟩,⟨Z3666,(R Z7594 u28 28),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4062,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z801,(R Z4968 u29 29),Z801,Z801⟩,⟨Z1638,(R (R Z5634 u53 53) u112 112),Z1638,Z1638⟩,⟨(R (R Z2766 u118 118) u125 125),Z6878,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨Z298,Z4358,Z298,Z298⟩,⟨(R u116 (R u84 Z1011 84) 116),(R Z5224 u29 29),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R u116 Z1860 116),(R (R (R Z5758 u42 42) u106 106) u107 107),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z3254,(R Z7132 u28 28),Z3254,Z3254⟩⟩,⟨⟨Z480,(R Z4602 u107 107),Z480,Z480⟩,⟨Z1197,(R Z5355 u45 45),Z1197,Z1197⟩,⟨Z2041,(R u61 Z5971 61),Z2041,Z2041⟩,⟨Z3503,(R Z7359 u28 28),Z3503,Z3503⟩⟩,⟨⟨Z641,Z4835,Z641,Z641⟩,⟨Z1392,(R (R (R Z5532 u29 29) u42 42) u106 106),Z1392,Z1392⟩,⟨Z2406,(R u61 Z6675 61),Z2406,Z2406⟩,⟨Z3764,(R Z7651 u28 28),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4199 u29 29),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z869,(R (R Z4992 u42 42) u106 106),Z869,Z869⟩,⟨(R u65 Z1698 65),(R (R (R Z5668 u42 42) u53 53) u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2859,Z6941,Z2859,Z2859⟩⟩,⟨⟨(R u71 Z329 71),(R Z4416 u29 29),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1064,Z5255,Z1064,Z1064⟩,⟨Z1914,(R (R (R Z5775 u42 42) u53 53) u106 106),Z1914,Z1914⟩,⟨Z3327,Z7169,Z3327,Z3327⟩⟩,⟨⟨Z518,(R Z4666 u112 112),Z518,Z518⟩,⟨Z1222,(R (R Z5380 u42 42) u106 106),Z1222,Z1222⟩,⟨(R Z2077 u112 112),(R u61 (R Z6131 u28 28) 61),(R Z2077 u112 112),(R Z2077 u112 112)⟩,⟨Z3550,Z7441,Z3550,Z3550⟩⟩,⟨⟨Z679,(R (R (R Z4861 u42 42) u106 106) u112 112),Z679,Z679⟩,⟨(R u84 Z1435 84),(R (R (R (R Z5550 u29 29) u42 42) u63 63) u106 106),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6742,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3830,(R Z7734 u28 28),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4243,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u84 Z902 84),(R (R Z5018 u42 42) u106 106),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1761,(R Z5703 u53 53),Z1761,Z1761⟩,⟨Z2888,(R Z6995 u28 28),Z2888,Z2888⟩⟩,⟨⟨(R u71 Z361 71),Z4502,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1103,(R (R Z5275 u42 42) u106 106),Z1103,Z1103⟩,⟨(R u110 Z1959 110),(R (R (R Z5798 u53 53) u107 107) u112 112),(R u110 Z1959 110),(R u110 Z1959 110)⟩,⟨Z3384,Z7244,Z3384,Z3384⟩⟩,⟨⟨Z557,Z4722,Z557,Z557⟩,⟨(R u121 Z1280 121),Z5431,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2242,(R u61 Z6323 61),Z2242,Z2242⟩,⟨Z3617,(R Z7512 u28 28),Z3617,Z3617⟩⟩,⟨⟨(R u7 Z719 7),(R Z4883 u112 112),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1558,(R Z5575 u29 29),Z1558,Z1558⟩,⟨(R u116 Z2589 116),Z6786,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3899,(R Z7762 u28 28),Z3899,Z3899⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4022 u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z774,(R Z4936 u63 63),Z774,Z774⟩,⟨Z1598,(R (R Z5612 u42 42) u106 106),Z1598,Z1598⟩,⟨(R u116 (R u84 Z2702 84) 116),(R Z6847 u28 28),(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩⟩,⟨⟨Z268,(R Z4311 u63 63),Z268,Z268⟩,⟨Z969,Z5054,Z969,Z969⟩,⟨Z1822,(R Z5732 u112 112),Z1822,Z1822⟩,⟨(R u121 Z3055 121),Z7099,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4574 u42 42) u53 53) u106 106),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1165 71),(R (R (R Z5330 u29 29) u42 42) u106 106),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2013 71),(R Z5840 u112 112),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3454,Z7300,Z3454,Z3454⟩⟩,⟨⟨Z594,(R Z4790 u107 107),Z594,Z594⟩,⟨(R (R Z1367 u25 25) u59 59),(R Z5492 u112 112),(R (R Z1367 u25 25) u59 59),(R (R Z1367 u25 25) u59 59)⟩,⟨(R u110 Z2326 110),(R u61 (R Z6555 u28 28) 61),(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨Z3674,Z7608,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4078,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z809 u112 112),(R Z4973 u29 29),(R Z809 u112 112),(R Z809 u112 112)⟩,⟨(R (R Z1655 u94 94) u128 128),Z5640,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R Z2771 u125 125),Z6895,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4374 u29 29),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R (R Z5228 u29 29) u112 112),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z1871,(R (R (R Z5762 u42 42) u45 45) u106 106),Z1871,Z1871⟩,⟨(R (R Z3258 u125 125) u128 128),Z7141,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R Z489 u106 106),(R (R Z4621 u45 45) u112 112),(R Z489 u106 106),(R Z489 u106 106)⟩,⟨(R Z1205 u20 20),(R Z5365 u45 45),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2046,(R u61 Z6011 61),Z2046,Z2046⟩,⟨Z3519,Z7377,Z3519,Z3519⟩⟩,⟨⟨Z649,(R Z4840 u107 107),Z649,Z649⟩,⟨Z1423,(R Z5536 u29 29),Z1423,Z1423⟩,⟨(R (R Z2427 u45 45) u63 63),Z6716,(R (R Z2427 u45 45) u63 63),(R (R Z2427 u45 45) u63 63)⟩,⟨Z3780,(R Z7689 u28 28),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4211,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z883,Z4999,Z883,Z883⟩,⟨(R u65 Z1704 65),(R (R Z5673 u107 107) u112 112),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2864,Z6964,Z2864,Z2864⟩⟩,⟨⟨(R u71 Z333 71),Z4422,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1073,(R Z5260 u45 45),Z1073,Z1073⟩,⟨Z1925,(R (R (R Z5779 u42 42) u53 53) u106 106),Z1925,Z1925⟩,⟨Z3337,(R Z7192 u28 28),Z3337,Z3337⟩⟩,⟨⟨Z540,(R Z4679 u53 53),Z540,Z540⟩,⟨(R u84 Z1226 84),(R Z5387 u107 107),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R Z2081 u112 112),(R u61 Z6175 61),(R Z2081 u112 112),(R Z2081 u112 112)⟩,⟨Z3569,(R Z7450 u28 28),Z3569,Z3569⟩⟩,⟨⟨(R u110 Z685 110),(R (R Z4865 u42 42) u106 106),(R u110 Z685 110),(R u110 Z685 110)⟩,⟨Z1439,(R (R (R Z5559 u29 29) u45 45) u112 112),Z1439,Z1439⟩,⟨(R u121 Z2538 121),Z6747,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3858,(R Z7742 u28 28),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z4259 u29 29),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u84 Z906 84),(R Z5027 u107 107),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1770,(R (R (R Z5708 u42 42) u106 106) u107 107),Z1770,Z1770⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z7017,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4515 u42 42) u106 106),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1124 u94 94) u118 118),(R (R Z5284 u63 63) u107 107),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u110 Z1968 110),(R (R Z5812 u53 53) u107 107),(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨Z3390,(R Z7252 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R Z571 u28 28),Z4738,(R Z571 u28 28),(R Z571 u28 28)⟩,⟨(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),(R Z5445 u107 107),(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58)⟩,⟨Z2250,(R u61 Z6375 61),Z2250,Z2250⟩,⟨Z3642,(R Z7526 u28 28),Z3642,Z3642⟩⟩,⟨⟨(R u7 Z725 7),(R Z4887 u112 112),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1577 u29 29) u63 63),(R (R Z5582 u29 29) u53 53),(R (R Z1577 u29 29) u63 63),(R (R Z1577 u29 29) u63 63)⟩,⟨Z2632,Z6801,Z2632,Z2632⟩,⟨(R Z3939 u107 107),Z7772,(R Z3939 u107 107),(R Z3939 u107 107)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28009 ok28009)
