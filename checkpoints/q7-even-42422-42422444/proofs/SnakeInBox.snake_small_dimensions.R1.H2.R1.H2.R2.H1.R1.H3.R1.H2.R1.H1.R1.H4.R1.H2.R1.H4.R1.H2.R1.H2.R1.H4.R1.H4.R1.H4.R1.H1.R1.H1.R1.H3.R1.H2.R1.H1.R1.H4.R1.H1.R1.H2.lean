import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s28316 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3260743) (lf 90117) (lf 90117)) (node (lf 6375596055) (lf 954846690597830680) (lf 6375596055) (lf 6375596055)) (node (lf 11732417495893935505438) (lf 1117012562409291866) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1153045214564942032) (lf 7305793440084505690132) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 352267) (lf 1008889888475185176) (lf 352267) (lf 352267)) (node (lf 15637733513) (lf 9150422824656682041388) (lf 15637733513) (lf 15637733513)) (node (lf 113263053914246) (lf 134702523793446) (lf 113263053914246) (lf 113263053914246)) (node (lf 129207851638955) (lf 891802890870751264) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 14027202705) (lf 981883680853491723) (lf 14027202705) (lf 14027202705)) (node (lf 7449485359) (lf 918834386253217846) (lf 7449485359) (lf 7449485359)) (node (lf 990906280989720716) (lf 7231817306008113594376) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 16712130743) (lf 8191291226307494019142) (lf 16712130743) (lf 16712130743))) (node (node (lf 18143619751945) (lf 119856096477274) (lf 18143619751945) (lf 18143619751945)) (node (lf 11437512784544503578662) (lf 1116998268758130752) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6510272537) (lf 7674512144379207122956) (lf 6510272537) (lf 6510272537)) (lf 3162391))) (node (node (node (lf 1335431) (lf 3318163) (lf 1335431) (lf 1335431)) (node (lf 87046201075363972919787536) (lf 9150593950447406153752) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 175926223028272) (lf 1103472077786349576) (lf 175926223028272) (lf 175926223028272)) (node (lf 57731139018789) (lf 855766396733489174) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 112711552966797) (lf 864776894657298443) (lf 112711552966797) (lf 112711552966797)) (node (lf 1044936280432214152) (lf 94565516886060) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 7047094341) (lf 134703329247300) (lf 7047094341) (lf 7047094341)) (node (lf 1957999) (lf 7453250307880231714852) (lf 1957999) (lf 1957999))) (node (node (lf 1220629) (lf 102260353220619) (lf 1220629) (lf 1220629)) (node (lf 16040583343) (lf 1035927976699265078) (lf 16040583343) (lf 16040583343)) (node (lf 13893198023) (lf 7453223270889304653832) (lf 13893198023) (lf 13893198023)) (lf 2007229)) (node (node (lf 50031738724379) (lf 126453166243942) (lf 50031738724379) (lf 50031738724379)) (node (lf 9076653868811560468630) (lf 1117004865827799116) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1558297154224275530) (lf 8781343810401557757964) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3178785))) (node (node (node (lf 4630618117) (lf 3408249) (lf 4630618117) (lf 4630618117)) (node (lf 55528894341157) (lf 864776897073512476) (lf 55528894341157) (lf 55528894341157)) (node (lf 1597507) (lf 134702523580428) (lf 1597507) (lf 1597507)) (node (lf 128108608413863) (lf 8191246163922941165590) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 81605370723245044590002182) (lf 810742500255236140) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 6862972516324592599178) (lf 819754095744565300) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 113813212455107) (lf 1103509466014089296) (lf 113813212455107) (lf 113813212455107)) (node (lf 62129856913489) (lf 7305793449980110340134) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 117108257235077) (lf 105562445217856) (lf 117108257235077) (lf 117108257235077)) (node (lf 1466419) (lf 1008908577555529786) (lf 1466419) (lf 1466419)) (node (lf 123159329751184) (lf 8560081958509419560968) (lf 123159329751184) (lf 123159329751184)) (lf 2105537)) (node (node (lf 8043618172539877081226) (lf 8264916047727113371672) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 16711622809) (lf 1008922872280514644) (lf 16711622809) (lf 16711622809)) (node (lf 999919527894007962) (lf 8560054939110678544396) (lf 999919527894007962) (lf 999919527894007962)) (lf 3309867))) (node (node (node (lf 73735) (lf 774702707851493400) (lf 73735) (lf 73735)) (node (lf 12282290339) (lf 85769423978524) (lf 12282290339) (lf 12282290339)) (node (lf 6778560579) (lf 1103509462121775126) (lf 6778560579) (lf 6778560579)) (node (lf 66527500755045) (lf 7010528444612839030810) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1187857) (lf 1008900880973791243) (lf 1187857) (lf 1187857)) (node (lf 103915728511147) (lf 98963563397172) (lf 103915728511147) (lf 103915728511147)) (node (lf 42336231399437) (lf 7305577260705321746440) (lf 42336231399437) (lf 42336231399437)) (node (lf 1859795) (lf 1044939579503476798) (lf 1859795) (lf 1859795))) (node (node (lf 84023517546408279781031942) (lf 1117009264881107028) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 169328347856932) (lf 954868679890862144) (lf 169328347856932) (lf 169328347856932)) (node (lf 121510330671253) (lf 8560199052099731406856) (lf 121510330671253) (lf 121510330671253)) (lf 3293449)) (node (node (lf 121506572181645) (lf 837753099346460696) (lf 121506572181645) (lf 121506572181645)) (node (lf 846779546229620890) (lf 1117015860944044118) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 12913153249393488019486) (lf 6051225691885624573972) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3440955)))) (node (node (node (node (lf 155659) (lf 3342667) (lf 155659) (lf 155659)) (node (lf 14966579355) (lf 9150539907251877609496) (lf 14966579355) (lf 14966579355)) (node (lf 106115691372703) (lf 1117015860944175200) (lf 106115691372703) (lf 106115691372703)) (node (lf 140752589668560) (lf 8560181044298291658772) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 1400971) (lf 1053925885017407512) (lf 1400971) (lf 1400971)) (node (lf 12416491657) (lf 7822338316140471222316) (lf 12416491657) (lf 12416491657)) (node (lf 1035941177349128326) (lf 1103509463195516966) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 129207784521898) (lf 891809487940616224) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 1812111379) (lf 98965375549492) (lf 1812111379) (lf 1812111379)) (node (lf 4228243495) (lf 954863183272247350) (lf 4228243495) (lf 4228243495)) (node (lf 6376005711) (lf 738665108095631368) (lf 6376005711) (lf 6376005711)) (lf 2039929)) (node (node (lf 84122774184073) (lf 123152819290123) (lf 84122774184073) (lf 84122774184073)) (node (lf 105015777091751) (lf 954875278705459276) (lf 105015777091751) (lf 105015777091751)) (node (lf 794709) (lf 5682272791614206427148) (lf 794709) (lf 794709)) (lf 3293463))) (node (node (node (lf 1597579) (lf 3359079) (lf 1597579) (lf 1597579)) (node (lf 2885984291) (lf 1116976278525476888) (lf 2885984291) (lf 2885984291)) (node (lf 106115691421881) (lf 134702523547656) (lf 106115691421881) (lf 106115691421881)) (node (lf 61029942616135) (lf 6272631657866327261206) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 7527046286980775231620) (lf 85770967367708) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 58827831877675) (lf 1008900881242652716) (lf 58827831877675) (lf 58827831877675)) (node (lf 7046995977) (lf 134705745166440) (lf 7046995977) (lf 7046995977)) (node (lf 13503521126143666798638) (lf 7674737337554715590692) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 46732801155093) (lf 102261292744715) (lf 46732801155093) (lf 46732801155093)) (node (lf 62126769446929) (lf 1035927977370370102) (lf 62126769446929) (lf 62126769446929)) (node (lf 16040714439) (lf 828753600028393480) (lf 16040714439) (lf 16040714439)) (lf 17248936159)) (node (node (lf 85232590957989897410068490) (lf 136348502524016) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12953526455) (lf 9150639015030982262860) (lf 12953526455) (lf 12953526455)) (node (lf 12765570287405265141786) (lf 891789696731185164) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3326241))) (node (node (node (lf 9463472261) (lf 3539321) (lf 9463472261) (lf 9463472261)) (node (lf 11611185315) (lf 918820093407363100) (lf 11611185315) (lf 11611185315)) (node (lf 13356277955) (lf 1103509461450686476) (lf 13356277955) (lf 13356277955)) (node (lf 135805726941383) (lf 792718200034033690) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1433745) (lf 837764098019508268) (lf 1433745) (lf 1433745)) (node (lf 8633913991695749628042) (lf 9150449850652492824628) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 129206375243971) (lf 5534653800828964536328) (lf 129206375243971) (lf 129206375243971)) (node (lf 974931) (lf 1044936280029069354) (lf 974931) (lf 974931))) (node (node (lf 117110136348821) (lf 954875276826345483) (lf 117110136348821) (lf 117110136348821)) (node (lf 12282405043) (lf 981886980865081402) (lf 12282405043) (lf 12282405043)) (node (lf 6107603027) (lf 999900281473581064) (lf 6107603027) (lf 6107603027)) (lf 3162371)) (node (node (lf 15944730714125) (lf 9150359763266782461976) (lf 15944730714125) (lf 15944730714125)) (node (lf 1414164371814629418) (lf 116555749556308) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 14832853149) (lf 7305766414088694906892) (lf 14832853149) (lf 14832853149)) (lf 3244337))) (node (node (node (lf 1122439) (lf 837753102903230488) (lf 1122439) (lf 1122439)) (node (lf 15503646887) (lf 7527082324569524437036) (lf 15503646887) (lf 15503646887)) (node (lf 117111747289283) (lf 134701985955872) (lf 117111747289283) (lf 117111747289283)) (node (lf 8121032807) (lf 8191120065332397817882) (lf 8121032807) (lf 8121032807))) (node (node (lf 5435957261) (lf 94565516541963) (lf 5435957261) (lf 5435957261)) (node (lf 103915460059277) (lf 1008905280094470196) (lf 103915460059277) (lf 103915460059277)) (node (lf 121510062301387) (lf 6051207670890045292552) (lf 121510062301387) (lf 121510062301387)) (node (lf 2040053) (lf 1044943977549987910) (lf 2040053) (lf 2040053))) (node (node (lf 6715326495144419672198) (lf 6711590923) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 99517816152213) (lf 9150539929242110165056) (lf 99517816152213) (lf 99517816152213)) (node (lf 9003002017000365523092) (lf 5534689831825006821388) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3260685)) (node (node (lf 990895282651873420) (lf 7822284261949826400280) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12685107373) (lf 136347495727190) (lf 12685107373) (lf 12685107373)) (node (lf 15101321423) (lf 7305604288900155785236) (lf 15101321423) (lf 15101321423)) (lf 3244351)))) (node (node (node (node (lf 548899) (lf 3359067) (lf 548899) (lf 548899)) (node (lf 35736342732825) (lf 83570400608280) (lf 35736342732825) (lf 35736342732825)) (node (lf 12819325111) (lf 1117021358502264932) (lf 12819325111) (lf 12819325111)) (node (lf 15772475619) (lf 693636808134836246) (lf 15772475619) (lf 15772475619))) (node (node (lf 81000833945388945089052676) (lf 1116976279800709144) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 15637881009) (lf 9150503889449974857772) (lf 15637881009) (lf 15637881009)) (node (lf 4765294601) (lf 1103489672254357546) (lf 4765294601) (lf 4765294601)) (node (lf 876621) (lf 891817184522125344) (lf 876621) (lf 876621))) (node (node (lf 12013707411) (lf 864791188308672523) (lf 12013707411) (lf 12013707411)) (node (lf 11879702695) (lf 100062269718582) (lf 11879702695) (lf 11879702695)) (node (lf 7449731147) (lf 882780298318970888) (lf 7449731147) (lf 7449731147)) (lf 9445854497302812360888)) (node (node (lf 84122707067016) (lf 126453166162020) (lf 84122707067016) (lf 84122707067016)) (node (lf 135802102669463) (lf 112157702930508) (lf 135802102669463) (lf 135802102669463)) (node (lf 696345) (lf 7305586270103599759372) (lf 696345) (lf 696345)) (lf 3277083))) (node (node (node (lf 7158066364012550996100) (lf 3342703) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12013838499) (lf 8633850931400998748188) (lf 12013838499) (lf 12013838499)) (node (lf 106115557171377) (lf 1103492968507588616) (lf 106115557171377) (lf 106115557171377)) (node (lf 108203214782563847118798918) (lf 7305658333195195957270) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 647185) (lf 85768618082315) (lf 647185) (lf 647185)) (node (lf 90068884532267569981440010) (lf 1053936877919043628) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 860169) (lf 1103492972534120516) (lf 860169) (lf 860169)) (node (lf 131407411994831) (lf 855785095410728998) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 99516071190675) (lf 1116994971498381370) (lf 99516071190675) (lf 99516071190675)) (node (lf 11879702701) (lf 918836585276473402) (lf 11879702701) (lf 11879702701)) (node (lf 7583965261) (lf 6494019600652427411464) (lf 7583965261) (lf 7583965261)) (lf 16040845503)) (node (node (lf 120407060603027) (lf 702645111464624152) (lf 120407060603027) (lf 120407060603027)) (node (lf 12953526453) (lf 116554944135252) (lf 12953526453) (lf 12953526453)) (node (lf 122610245066955) (lf 8781388846397831544844) (lf 122610245066955) (lf 122610245066955)) (lf 3227943))) (node (node (node (lf 10000375941) (lf 3383707) (lf 10000375941) (lf 10000375941)) (node (lf 12148056197) (lf 954848890426392604) (lf 12148056197) (lf 12148056197)) (node (lf 13624729795) (lf 1103478675661520916) (lf 13624729795) (lf 13624729795)) (node (lf 9076870068535266394310) (lf 909811792090497050) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1695883) (lf 954857684640038919) (lf 1695883) (lf 1695883)) (node (lf 3288703019) (lf 918833287546896436) (lf 3288703019) (lf 3288703019)) (node (lf 129207314768067) (lf 6493884492663606050824) (lf 129207314768067) (lf 129207314768067)) (node (lf 1666396739890462770) (lf 909828291610361904) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 7822230220957885309074) (lf 112157702848523) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12550856883) (lf 1035930175722520634) (lf 12550856883) (lf 12550856883)) (node (lf 14295916691) (lf 8560145008904202862600) (lf 14295916691) (lf 14295916691)) (lf 3350935)) (node (node (lf 1279038238836817932) (lf 810731503327019032) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 105016045559963) (lf 1053958868554301524) (lf 105016045559963) (lf 105016045559963)) (node (lf 14832804045) (lf 8191246158425383026700) (lf 14832804045) (lf 14832804045)) (lf 3391797))) (node (node (node (lf 1122313) (lf 918817896196046872) (lf 1122313) (lf 1122313)) (node (lf 12416508069) (lf 819749696892747820) (lf 12416508069) (lf 12416508069)) (node (lf 112163408068740) (lf 1103475378200330276) (lf 112163408068740) (lf 112163408068740)) (node (lf 8121098345) (lf 7453277323980437848090) (lf 8121098345) (lf 8121098345))) (node (node (lf 3288604689) (lf 837768490630152203) (lf 3288604689) (lf 3288604689)) (node (lf 792728653582860428) (lf 98963563511860) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 121510062301381) (lf 7231799291609604079624) (lf 121510062301381) (lf 121510062301381)) (node (lf 8121147495) (lf 7674737351848366751806) (lf 8121147495) (lf 8121147495))) (node (node (lf 819742003734659206) (lf 9329049686) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 9002857885867424759956) (lf 1116998268757917760) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 5839052823) (lf 6124985642184786214924) (lf 5839052823) (lf 5839052823)) (lf 3211535)) (node (node (lf 2214846491) (lf 9150449835259330035736) (lf 2214846491) (lf 2214846491)) (node (lf 12953559197) (lf 136347495825494) (lf 12953559197) (lf 12953559197)) (node (lf 1008928926708908190) (lf 101165002129428) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3375425)))) (node (node (node (node (lf 1204357) (lf 3539291) (lf 1204357) (lf 1204357)) (node (lf 53330676293657) (lf 981868289167409176) (lf 53330676293657) (lf 53330676293657)) (node (lf 12819292319) (lf 1103458883646619656) (lf 12819292319) (lf 12819292319)) (node (lf 15772442787) (lf 7453178242589612261398) (lf 15772442787) (lf 15772442787))) (node (node (lf 112711552868493) (lf 810733704162213916) (lf 112711552868493) (lf 112711552868493)) (node (lf 1044936280432230564) (lf 9150539918246993887276) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 860231) (lf 1103489672657010736) (lf 860231) (lf 860231)) (node (lf 925741) (lf 936857579513495584) (lf 925741) (lf 925741))) (node (node (lf 14161207443) (lf 100062269456395) (lf 14161207443) (lf 14161207443)) (node (lf 12819226795) (lf 981884781036519478) (lf 12819226795) (lf 12819226795)) (node (lf 14027448523) (lf 6272631650169745866760) (lf 14027448523) (lf 14027448523)) (lf 2105589)) (node (node (lf 101165338624136) (lf 9329049700) (lf 101165338624136) (lf 101165338624136)) (node (lf 9076653869361651925158) (lf 1008918474234003532) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8120967193) (lf 6272586616372495335436) (lf 8120967193) (lf 8120967193)) (lf 3391773))) (node (node (node (lf 2483101701) (lf 3424627) (lf 2483101701) (lf 2483101701)) (node (lf 15235113123) (lf 810733702350274588) (lf 15235113123) (lf 15235113123)) (node (lf 1153027620231151800) (lf 1103463281961631756) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 135805726957799) (lf 1044936278686892054) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 385031) (lf 85769423388683) (lf 385031) (lf 385031)) (node (lf 129205167038635) (lf 9150620983040286703660) (lf 129205167038635) (lf 129205167038635)) (node (lf 99739700883462732043010058) (lf 1103496271203270726) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040911055) (lf 936849888703545382) (lf 16040911055) (lf 16040911055))) (node (node (lf 117110136283283) (lf 105558888153099) (lf 117110136283283) (lf 117110136283283)) (node (lf 11879686289) (lf 8265096210403906191418) (lf 11879686289) (lf 11879686289)) (node (lf 123159329751244) (lf 7231916385199915925512) (lf 123159329751244) (lf 123159329751244)) (lf 140753462083774)) (node (node (lf 6862900449933387776138) (lf 7527046284777389129752) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 16711622837) (lf 9150566961834990714964) (lf 16711622837) (lf 16711622837)) (node (lf 999920078253867210) (lf 7453232280287582666764) (lf 999920078253867210) (lf 999920078253867210)) (lf 3162411))) (node (node (node (lf 13221666949) (lf 9060401163) (lf 13221666949) (lf 13221666949)) (node (lf 10846928735012479320070) (lf 1008892085149630492) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 15235375299) (lf 1103509461987557396) (lf 15235375299) (lf 15235375299)) (node (lf 9076870068535266164902) (lf 828753601236353050) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1433759) (lf 94563771711499) (lf 1433759) (lf 1433759)) (node (lf 3288703013) (lf 954862084565925940) (lf 3288703013) (lf 3288703013)) (node (lf 8634058124478159274122) (lf 8559919828922833928200) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2007219) (lf 7674737344151785357360) (lf 2007219) (lf 2007219))) (node (node (lf 47832447000599) (lf 981901273039798283) (lf 47832447000599) (lf 47832447000599)) (node (lf 12550824083) (lf 1053944574903140410) (lf 12550824083) (lf 12550824083)) (node (lf 1744981) (lf 8560172030501967134728) (lf 1744981) (lf 1744981)) (lf 3178761)) (node (node (lf 121506572230805) (lf 8264961083723387158552) (lf 121506572230805) (lf 121506572230805)) (node (lf 105015911211163) (lf 119854284357718) (lf 105015911211163) (lf 105015911211163)) (node (lf 1826911) (lf 675621310113693716) (lf 1826911) (lf 1826911)) (lf 3408183))) (node (node (node (lf 684626317392527492) (lf 83571944112152) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 11879637129) (lf 7527109346167288709164) (lf 11879637129) (lf 11879637129)) (node (lf 5839118407) (lf 1103489671851704356) (lf 5839118407) (lf 5839118407)) (node (lf 61030076604459) (lf 7305793443383040573466) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 11879456909) (lf 954862082686615563) (lf 11879456909) (lf 11879456909)) (node (lf 1433647) (lf 1053941276368257076) (lf 1433647) (lf 1433647)) (node (lf 990906280989769924) (lf 8559964864919107715080) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 7986798647) (lf 8191246189211708604484) (lf 7986798647) (lf 7986798647))) (node (node (lf 1677910037) (lf 119853479051275) (lf 1677910037) (lf 1677910037)) (node (lf 1499191) (lf 1053947873035321408) (lf 1499191) (lf 1499191)) (node (lf 8120885333) (lf 7010429357724455305228) (lf 8120885333) (lf 8120885333)) (lf 3326223)) (node (node (lf 2080595991) (lf 918817894384107544) (lf 2080595991) (lf 2080595991)) (node (lf 7084401006900703232156) (lf 1053962166686482522) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 53332689952801) (lf 828753600833699860) (lf 53332689952801) (lf 53332689952801)) (lf 3522881))))) (node (node (node (node (node (lf 155653) (lf 3293511) (lf 155653) (lf 155653)) (node (lf 6375858207) (lf 8486457120597125791768) (lf 6375858207) (lf 6375858207)) (node (lf 11732417495893667069982) (lf 123152819322976) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 123709958095056) (lf 7453367392674450538516) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 614411) (lf 1008889885857349643) (lf 614411) (lf 614411)) (node (lf 12416589989) (lf 864785693166534700) (lf 12416589989) (lf 12416589989)) (node (lf 1035941177349128326) (lf 1103489671985922086) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 130857656139978) (lf 101166210138144) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 936845489248239752) (lf 981883684142137396) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 3154468903) (lf 918834387058524214) (lf 3154468903) (lf 3154468903)) (node (lf 1695823) (lf 7305604282303086018568) (lf 1695823) (lf 1695823)) (node (lf 2023655) (lf 8560226107782356140102) (lf 2023655) (lf 2023655))) (node (node (lf 2214797333) (lf 1117012563684425818) (lf 2214797333) (lf 2214797333)) (node (lf 11437512784544503578646) (lf 954875276960628812) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 991319) (lf 8191020978444014092300) (lf 991319) (lf 991319)) (lf 3211543))) (node (node (node (lf 1597575) (lf 3342687) (lf 1597575) (lf 1597575)) (node (lf 87046201075363972785569808) (lf 1035911484024848408) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 175926223028256) (lf 1103473177297993736) (lf 175926223028256) (lf 175926223028256)) (node (lf 6778560549) (lf 882787994900365334) (lf 6778560549) (lf 6778560549))) (node (node (lf 6346382602072256233604) (lf 918820090991050763) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1400875) (lf 1116987273641639980) (lf 1400875) (lf 1400875)) (node (lf 5436383241) (lf 134703463465030) (lf 5436383241) (lf 5436383241)) (node (lf 62129856929895) (lf 7305703376888051138596) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 29139004465171) (lf 102263910219834) (lf 29139004465171) (lf 29139004465171)) (node (lf 8781505959783715651750) (lf 1053942375477182518) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14966972619) (lf 8560027915313891016712) (lf 14966972619) (lf 14966972619)) (lf 1810621)) (node (node (lf 50031738740763) (lf 128650377510923) (lf 50031738740763) (lf 50031738740763)) (node (lf 106115288719541) (lf 1035940071998275660) (lf 106115288719541) (lf 106115288719541)) (node (lf 1558297154224275482) (lf 765688905285763084) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3211553))) (node (node (node (lf 2483200005) (lf 3424633) (lf 2483200005) (lf 2483200005)) (node (lf 55528894275589) (lf 864776897878818844) (lf 55528894275589) (lf 55528894275589)) (node (lf 4765294659) (lf 1103489670241091596) (lf 4765294659) (lf 4765294659)) (node (lf 131407143526599) (lf 8560181045397803286550) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1187979) (lf 819749699241558060) (lf 1187979) (lf 1187979)) (node (lf 8633859947400709554314) (lf 7527109350565335220276) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 120410416455883) (lf 1103512764549021776) (lf 120410416455883) (lf 120410416455883)) (node (lf 62129856913457) (lf 7674737338654227218470) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 117110136316053) (lf 1053947873035026443) (lf 117110136316053) (lf 117110136316053)) (node (lf 3691421747) (lf 102261292974138) (lf 3691421747) (lf 3691421747)) (node (lf 123159329734800) (lf 882806691161735176) (lf 123159329734800) (lf 123159329734800)) (lf 17249018081)) (node (node (lf 1286173) (lf 774702705502683160) (lf 1286173) (lf 1286173)) (node (lf 9150449853405433594008) (lf 9150593983432754987092) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 15101305051) (lf 7305703363693911605260) (lf 15101305051) (lf 15101305051)) (lf 3326251))) (node (node (node (lf 188423) (lf 774702701744422923) (lf 188423) (lf 188423)) (node (lf 15503515811) (lf 1116978477548732444) (lf 15503515811) (lf 15503515811)) (node (lf 5704884293) (lf 134702523695130) (lf 5704884293) (lf 5704884293)) (node (lf 7047274597) (lf 7305676349792728727578) (lf 7047274597) (lf 7047274597))) (node (node (lf 1140957193) (lf 94564711235595) (lf 1140957193) (lf 1140957193)) (node (lf 97318390292621) (lf 981883681524891700) (lf 97318390292621) (lf 97318390292621)) (node (lf 5167996941) (lf 7674512142180183867400) (lf 5167996941) (lf 5167996941)) (node (lf 1859763) (lf 891820490707484740) (lf 1859763) (lf 1859763))) (node (node (lf 87421443301523) (lf 1117009265149542484) (lf 87421443301523) (lf 87421443301523)) (node (lf 169328347856916) (lf 8265096213702441074752) (lf 169328347856916) (lf 169328347856916)) (node (lf 1098999269653364932) (lf 8191291192222633558024) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3178765)) (node (node (lf 846763051944411276) (lf 8264979098121896673304) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 855786745484361882) (lf 126450683117654) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 12913148743045081579550) (lf 6272586620770541846548) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3506491)))) (node (node (node (node (lf 286731) (lf 3178833) (lf 286731) (lf 286731)) (node (lf 12819095703) (lf 1008889885857857560) (lf 12819095703) (lf 12819095703)) (node (lf 12953575607) (lf 126451354222692) (lf 12953575607) (lf 12953575607)) (node (lf 140752589652176) (lf 7674755343157132083220) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 1663115) (lf 83571944325144) (lf 1663115) (lf 1663115)) (node (lf 15637880997) (lf 918828887755554860) (lf 15637880997) (lf 15637880997)) (node (lf 5436399685) (lf 1103512761730449446) (lf 5436399685) (lf 5436399685)) (node (lf 1071985919098699946) (lf 108863999754272) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1812127763) (lf 1116991672963498036) (lf 1812127763) (lf 1812127763)) (node (lf 7449468967) (lf 954863184077553718) (lf 7449468967) (lf 7449468967)) (node (lf 7449747535) (lf 792708304429383688) (lf 7449747535) (lf 7449747535)) (lf 206716307161192)) (node (node (lf 101715094462601) (lf 1117015861950873696) (lf 101715094462601) (lf 101715094462601)) (node (lf 105015777091735) (lf 9150539935839179931724) (lf 105015777091735) (lf 105015777091735)) (node (lf 8120967253) (lf 6051207673089068548108) (lf 8120967253) (lf 8120967253)) (lf 3162395))) (node (node (node (lf 1335443) (lf 3457383) (lf 1335443) (lf 1335443)) (node (lf 2886000675) (lf 1035911484695953432) (lf 2886000675) (lf 2886000675)) (node (lf 106115691421873) (lf 1103486371437723656) (lf 106115691421873) (lf 106115691421873)) (node (lf 61029942616103) (lf 6493992586751244533782) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 139275) (lf 85767678558219) (lf 139275) (lf 139275)) (node (lf 58827831894059) (lf 1008900882047959084) (lf 58827831894059) (lf 58827831894059)) (node (lf 860241) (lf 134706147819630) (lf 860241) (lf 860241)) (node (lf 13503521126143398363182) (lf 828755801064947750) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 29139004465157) (lf 102263910334522) (lf 29139004465157) (lf 29139004465157)) (node (lf 11215908654132681342992) (lf 1053942375879884854) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 16040845519) (lf 7231871349203642138632) (lf 16040845519) (lf 16040845519)) (lf 17248936127)) (node (node (lf 102815008792731) (lf 136347495825419) (lf 102815008792731) (lf 102815008792731)) (node (lf 12416639129) (lf 1117004865827897420) (lf 12416639129) (lf 12416639129)) (node (lf 122610379350219) (lf 6272631652368769122316) (lf 122610379350219) (lf 122610379350219)) (lf 3195173))) (node (node (node (lf 10000343173) (lf 3187075) (lf 10000343173) (lf 10000343173)) (node (lf 12148056227) (lf 954848888681562140) (lf 12148056227) (lf 12148056227)) (node (lf 13624713411) (lf 134700106776596) (lf 13624713411) (lf 13624713411)) (node (lf 135805726941351) (lf 101165404782618) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1695889) (lf 864785690750451723) (lf 1695889) (lf 1695889)) (node (lf 1417261) (lf 918833285802065972) (lf 1417261) (lf 1417261)) (node (lf 129207314784459) (lf 630578716770140168) (lf 129207314784459) (lf 129207314784459)) (node (lf 974899) (lf 7305793452179133595690) (lf 974899) (lf 974899))) (node (node (lf 117110136283269) (lf 981896874993221643) (lf 117110136283269) (lf 117110136283269)) (node (lf 12550840499) (lf 1008908577824047162) (lf 12550840499) (lf 12550840499)) (node (lf 6107619411) (lf 1044936277747367944) (lf 6107619411) (lf 6107619411)) (lf 3195139)) (node (node (lf 18143888187405) (lf 7822230218754297856024) (lf 18143888187405) (lf 18143888187405)) (node (lf 1414164371814629402) (lf 1117009263874310228) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 15101305045) (lf 7305793435686459179020) (lf 15101305045) (lf 15101305045)) (lf 3260721))) (node (node (node (lf 1237127) (lf 864774700399067160) (lf 1237127) (lf 1237127)) (node (lf 127005875298467) (lf 810742496698466348) (lf 127005875298467) (lf 127005875298467)) (node (lf 117111747289221) (lf 16443179040) (lf 117111747289221) (lf 117111747289221)) (node (lf 66528037642341) (lf 8560054946807259938842) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 2214731785) (lf 1116987274648551468) (lf 2214731785) (lf 2214731785)) (node (lf 97318390243469) (lf 9150593965840568942644) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912724082829) (lf 6493929528659879837704) (lf 114912724082829) (lf 114912724082829)) (node (lf 2007253) (lf 1044946176573243466) (lf 2007253) (lf 2007253))) (node (node (lf 711652314142883974) (lf 9328951382) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 103916265447573) (lf 1008911876090413120) (lf 103916265447573) (lf 103916265447573)) (node (lf 1098999269653250196) (lf 5682263784414951669772) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3293453)) (node (node (lf 8117414155484147122316) (lf 864774697110732824) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12685107357) (lf 126451354222678) (lf 12685107357) (lf 12685107357)) (node (lf 15101321375) (lf 7453178241490100633620) (lf 15101321375) (lf 15101321375)) (lf 3309887)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391835) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 53328528777241) (lf 1116976278525362200) (lf 53328528777241) (lf 53328528777241)) (node (lf 12819325103) (lf 136347495825508) (lf 12819325103) (lf 12819325103)) (node (lf 15504007363) (lf 6272586621870053474326) (lf 15504007363) (lf 15504007363))) (node (node (lf 81000834017446539126980612) (lf 774704900767711243) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 15637815433) (lf 954857684774584364) (lf 15637815433) (lf 15637815433)) (node (lf 663623) (lf 1103490771766001706) (lf 663623) (lf 663623)) (node (lf 876589) (lf 891820483057057824) (lf 876589) (lf 876589))) (node (node (lf 14161191059) (lf 918834384642424843) (lf 14161191059) (lf 14161191059)) (node (lf 12819243183) (lf 1035927976699150390) (lf 12819243183) (lf 12819243183)) (node (lf 6375989319) (lf 891787497707929608) (lf 6375989319) (lf 6375989319)) (lf 1153058410315284664)) (node (node (lf 101165338640532) (lf 128649974808587) (lf 101165338640532) (lf 101165338640532)) (node (lf 105015642841239) (lf 981896875664425036) (lf 105015642841239) (lf 105015642841239)) (node (lf 8120868889) (lf 693631310576697356) (lf 8120868889) (lf 8120868889)) (lf 3293467))) (node (node (node (lf 1089541) (lf 3482023) (lf 1089541) (lf 1089541)) (node (lf 15235063971) (lf 774704905331245084) (lf 15235063971) (lf 15235063971)) (node (lf 141300197695665) (lf 1103496267042521096) (lf 141300197695665) (lf 141300197695665)) (node (lf 108203214782563847118798886) (lf 6494019608349008805910) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 253963) (lf 85771235917852) (lf 253963) (lf 253963)) (node (lf 129204361732267) (lf 94565517000748) (lf 129204361732267) (lf 129204361732267)) (node (lf 1663051) (lf 1103496271069052996) (lf 1663051) (lf 1663051)) (node (lf 131407411994799) (lf 882806693175001126) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 117108257235091) (lf 954868679756480519) (lf 117108257235091) (lf 117108257235091)) (node (lf 106114751783085) (lf 918836586081779770) (lf 106114751783085) (lf 106114751783085)) (node (lf 101553901350691461298487312) (lf 7231889363602151653384) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 140753999085790)) (node (node (lf 120409073885339) (lf 8633778871607937433624) (lf 120409073885339) (lf 120409073885339)) (node (lf 106115288703129) (lf 1053958868151484500) (lf 106115288703129) (lf 106115288703129)) (node (lf 122610245066907) (lf 6272640659568023879692) (lf 122610245066907) (lf 122610245066907)) (lf 3260711))) (node (node (node (lf 11074117765) (lf 85771235328007) (lf 11074117765) (lf 11074117765)) (node (lf 99517413499013) (lf 9150539909450900865052) (lf 99517413499013) (lf 99517413499013)) (node (lf 14161600707) (lf 134702523645972) (lf 14161600707) (lf 14161600707)) (node (lf 9076870068535266394278) (lf 7305649328194964455450) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1302663) (lf 954857684640038923) (lf 1302663) (lf 1302663)) (node (lf 24741897609229) (lf 954862082821095476) (lf 24741897609229) (lf 24741897609229)) (node (lf 8043708269824413548682) (lf 7231754255613330292744) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2023669) (lf 1044936280431722544) (lf 2023669) (lf 2023669))) (node (node (lf 7822230218758660702340) (lf 116554004594695) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12282388643) (lf 1053944574500438074) (lf 12282388643) (lf 12282388643)) (node (lf 14698569923) (lf 7305793433487435923464) (lf 14698569923) (lf 14698569923)) (lf 3449251)) (node (node (lf 1279039888305586188) (lf 9150395792063801491480) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 103916399583387) (lf 9150639019429028773972) (lf 103916399583387) (lf 103916399583387)) (node (lf 14832803997) (lf 8560199054298754662412) (lf 14832803997) (lf 14832803997)) (lf 3424565))) (node (node (node (lf 9739988966106397196292) (lf 954846692946640920) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11208532105) (lf 8633895976193365557292) (lf 11208532105) (lf 11208532105)) (node (lf 116561454579844) (lf 1103478676735262756) (lf 116561454579844) (lf 116561454579844)) (node (lf 16712016103) (lf 909828290133966874) (lf 16712016103) (lf 16712016103))) (node (node (lf 5436088337) (lf 837768496066019380) (lf 5436088337) (lf 5436088337)) (node (lf 846773498580123788) (lf 1116991671688265780) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 114912724033677) (lf 7305586267904576503816) (lf 114912724033677) (lf 114912724033677)) (node (lf 8121147479) (lf 8560181067388035842110) (lf 8121147479) (lf 8121147479))) (node (node (lf 1253401) (lf 136348502523990) (lf 1253401) (lf 1253401)) (node (lf 9002839869819446395028) (lf 981890279399964736) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 52232641372183) (lf 6272559594774731063308) (lf 52232641372183) (lf 52232641372183)) (lf 3244303)) (node (node (lf 2214846487) (lf 7822338305145354944536) (lf 2214846487) (lf 2214846487)) (node (lf 12685058221) (lf 1008926170010091610) (lf 12685058221) (lf 12685058221)) (node (lf 1843297) (lf 855765297221861396) (lf 1843297) (lf 1843297)) (lf 3408193)))) (node (node (node (node (lf 1335429) (lf 3162463) (lf 1335429) (lf 1335429)) (node (lf 87045020344130017658339344) (lf 1008889886126374936) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 7084410014100092207262) (lf 1103464381204840456) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 1053968771877191842) (lf 738672804677025814) (lf 1053968771877191842) (lf 1053968771877191842))) (node (node (lf 95118293049477) (lf 819740897712504843) (lf 95118293049477) (lf 95118293049477)) (node (lf 1044931881714614408) (lf 1008900880974135340) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 581641) (lf 1103490772168654896) (lf 581641) (lf 581641)) (node (lf 827469) (lf 1044943972181000224) (lf 827469) (lf 827469))) (node (node (lf 12013756563) (lf 864793387331960843) (lf 12013756563) (lf 12013756563)) (node (lf 16040452267) (lf 981884781841825846) (lf 16040452267) (lf 16040452267)) (node (lf 14027448519) (lf 6493992579054663139336) (lf 14027448519) (lf 14027448519)) (lf 2105565)) (node (node (lf 1269787) (lf 136347495727115) (lf 1269787) (lf 1269787)) (node (lf 9076653869361651925142) (lf 1035940071327170636) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 991257) (lf 828747003226963980) (lf 991257) (lf 991257)) (lf 3440925))) (node (node (node (lf 4630585349) (lf 3539315) (lf 4630585349) (lf 4630585349)) (node (lf 8338730055520019054755) (lf 9150395794262824747036) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1153027620231151792) (lf 1103472078054785036) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 131407277777095) (lf 7305793441184017317910) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 385055) (lf 1116978478823964700) (lf 385055) (lf 385055)) (node (lf 129204361715875) (lf 1053936878321745964) (lf 129204361715875) (lf 129204361715875)) (node (lf 99740291179273090748661770) (lf 1103509465343000646) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040911023) (lf 999900283486847014) (lf 16040911023) (lf 16040911023))) (node (node (lf 99516339658901) (lf 981890277923356683) (lf 99516339658901) (lf 99516339658901)) (node (lf 106114751766673) (lf 954865382295502906) (lf 106114751766673) (lf 106114751766673)) (node (lf 1008921229322190992) (lf 7305703361494888349704) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 135255903944894)) (node (node (lf 8043492070650799079562) (lf 7822194189957278826520) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 136901614280857) (lf 1008922871475208276) (lf 136901614280857) (lf 136901614280857)) (node (lf 999920078253867162) (lf 828755799320117260) (lf 999920078253867162) (lf 999920078253867162)) (lf 3195179))) (node (node (node (lf 13221798021) (lf 702645113813434392) (lf 13221798021) (lf 13221798021)) (node (lf 10847144907794593103878) (lf 8634085118581622439964) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8338874188302428700867) (lf 1103478675795738646) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9076870067985174806694) (lf 7305658335394219212826) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1695903) (lf 94567328825388) (lf 1695903) (lf 1695903)) (node (lf 3288702989) (lf 9150539922645040398388) (lf 3288702989) (lf 3288702989)) (node (lf 1679437) (lf 5534689829625983565832) (lf 1679437) (lf 1679437)) (node (lf 2023651) (lf 8560181059691454447664) (lf 2023651) (lf 2023651))) (node (node (lf 84022336846697872777953286) (lf 116554944118795) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 6863008549520194945170) (lf 1116994970223247418) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 5704818709) (lf 7674737322161552801800) (lf 5704818709) (lf 5704818709)) (lf 3211529)) (node (node (lf 103914386186381) (lf 819738701776470040) (lf 103914386186381) (lf 103914386186381)) (node (lf 855787295844221098) (lf 1117012562409111638) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 53332690034775) (lf 828744804740546580) (lf 53332690034775) (lf 53332690034775)) (lf 3522871))) (node (node (node (lf 1138699) (lf 83572212547608) (lf 1138699) (lf 1138699)) (node (lf 15637815463) (lf 837764094462738476) (lf 15637815463) (lf 15637815463)) (node (lf 6912860231) (lf 1103490771363348516) (lf 6912860231) (lf 6912860231)) (node (lf 131407411962059) (lf 7453376403172240179226) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 14026940557) (lf 954862086377865268) (lf 14026940557) (lf 14026940557)) (node (lf 3288719403) (lf 9150639001836842729524) (lf 3288719403) (lf 3288719403)) (node (lf 936861435992506508) (lf 693629111553441800) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 7986667575) (lf 8560181070686570725444) (lf 7986667575) (lf 7986667575))) (node (node (lf 18143619768329) (lf 119856096378970) (lf 18143619768329) (lf 18143619768329)) (node (lf 30239992635415) (lf 105560633278528) (lf 30239992635415) (lf 30239992635415)) (node (lf 5839167513) (lf 7231790286609372577804) (lf 5839167513) (lf 5839167513)) (lf 3178773)) (node (node (lf 4228112411) (lf 9150503878454858579992) (lf 4228112411) (lf 4228112411)) (node (lf 1564735) (lf 119854284439642) (lf 1564735) (lf 1564735)) (node (lf 6510223393) (lf 7453250299084138692628) (lf 6510223393) (lf 6510223393)) (lf 3547567))))) (node (node (node (node (node (lf 286725) (lf 3342663) (lf 286725) (lf 286725)) (node (lf 10671579287) (lf 8634031073187070640152) (lf 10671579287) (lf 10671579287)) (node (lf 11732412989545260630046) (lf 1117015860944076896) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 140752589668572) (lf 7674728321559367811092) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 1155211) (lf 1008889888743620632) (lf 1155211) (lf 1155211)) (node (lf 11879620745) (lf 864785693971841068) (lf 11879620745) (lf 11879620745)) (node (lf 126457193447558) (lf 1103490771497566246) (lf 126457193447558) (lf 126457193447558)) (node (lf 130857656139946) (lf 891803990382395424) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 1204243) (lf 98962757812235) (lf 1204243) (lf 1204243)) (node (lf 4228243499) (lf 954863182332723254) (lf 4228243499) (lf 4228243499)) (node (lf 5436465227) (lf 7453178234893030866952) (lf 5436465227) (lf 5436465227)) (node (lf 2023607) (lf 8781695123058330501190) (lf 2023607) (lf 2023607))) (node (node (lf 1677893641) (lf 123152013983755) (lf 1677893641) (lf 1677893641)) (node (lf 105015777091763) (lf 8265096220299510841420) (lf 105015777091763) (lf 105015777091763)) (node (lf 712729) (lf 8559955859918876213260) (lf 712729) (lf 712729)) (lf 3227927))) (node (node (node (lf 1204363) (lf 3514795) (lf 1204363) (lf 1204363)) (node (lf 1335331) (lf 1053925882802765848) (lf 1335331) (lf 1335331)) (node (lf 1441187619047604256) (lf 1103475376321282056) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 13134550210374361710628) (lf 891795194289324054) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 7526974222789667537028) (lf 954848888546885643) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 32438747504683) (lf 981879283478380588) (lf 32438747504683) (lf 32438747504683)) (node (lf 860229) (lf 134703731900490) (lf 860229) (lf 860229)) (node (lf 13503521126143666995246) (lf 1044936279626416164) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 29139004497941) (lf 981886979388424203) (lf 29139004497941) (lf 29139004497941)) (node (lf 1450033) (lf 100063075139638) (lf 1450033) (lf 1450033)) (node (lf 16040714443) (lf 6272640657369000624136) (lf 16040714443) (lf 16040714443)) (lf 140753864720572)) (node (node (lf 85231410240267290920763402) (lf 128652189499498) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12416639157) (lf 9150621000632472748108) (lf 12416639157) (lf 12416639157)) (node (lf 1558297154224209946) (lf 101164465258508) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3244321))) (node (node (node (lf 4630683653) (lf 3449251) (lf 4630683653) (lf 4630683653)) (node (lf 10773132750418740527108) (lf 918820091662532636) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 5033730115) (lf 1103490769752735756) (lf 5033730115) (lf 5033730115)) (node (lf 131407143526567) (lf 738675003700281370) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1187975) (lf 819749699509993516) (lf 1187975) (lf 1187975)) (node (lf 8633913991695816810634) (lf 837768494254080052) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 129206509478091) (lf 1103512766159634536) (lf 129206509478091) (lf 129206509478091)) (node (lf 62129856716849) (lf 8560181054193896308774) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 99516339626117) (lf 105560632983563) (lf 99516339626117) (lf 99516339626117)) (node (lf 3959857203) (lf 102262098280506) (lf 3959857203) (lf 3959857203)) (node (lf 1728595) (lf 891813890416492552) (lf 1728595) (lf 1728595)) (lf 17249018049)) (node (node (lf 18143888236565) (lf 8633850929201975492632) (lf 18143888236565) (lf 18143888236565)) (node (lf 1531963) (lf 1035944469373681748) (lf 1531963) (lf 1531963)) (node (lf 14832853205) (lf 909828289194442764) (lf 14832853205) (lf 14832853205)) (lf 3178801))) (node (node (node (lf 319495) (lf 774702708119928856) (lf 319495) (lf 319495)) (node (lf 12282355879) (lf 1053928082228723740) (lf 12282355879) (lf 12282355879)) (node (lf 6778626117) (lf 1103489671180615706) (lf 6778626117) (lf 6778626117)) (node (lf 66528037642343) (lf 7453250302382673575962) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 2214731789) (lf 94567328940076) (lf 2214731789) (lf 2214731789)) (node (lf 103915460059301) (lf 981883682330198068) (lf 103915460059301) (lf 103915460059301)) (node (lf 44535388872717) (lf 8559955857719852957704) (lf 44535388872717) (lf 44535388872717)) (node (lf 1728691) (lf 936856486981271620) (lf 1728691) (lf 1728691))) (node (node (lf 100615582834835) (lf 123154362794070) (lf 100615582834835) (lf 100615582834835)) (node (lf 169328347742228) (lf 954868680830386240) (lf 169328347742228) (lf 169328347742228)) (node (lf 1098999269653364884) (lf 8560226073697495678984) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3195149)) (node (node (lf 990878240020267148) (lf 837753100285984792) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12953559227) (lf 128649974808662) (lf 12953559227) (lf 12953559227)) (node (lf 123710025195727) (lf 6493947549655459119124) (lf 123710025195727) (lf 123710025195727)) (lf 3522875)))) (node (node (node (node (lf 548875) (lf 3342673) (lf 548875) (lf 548875)) (node (lf 14966579351) (lf 83569595301912) (lf 14966579351) (lf 14966579351)) (node (lf 12953575599) (lf 1117019159478976612) (lf 12953575599) (lf 12953575599)) (node (lf 6913040483) (lf 8560226080294565445652) (lf 6913040483) (lf 6913040483))) (node (node (lf 1155085) (lf 83570400100363) (lf 1155085) (lf 1155085)) (node (lf 15637717129) (lf 918828888695078956) (lf 15637717129) (lf 15637717129)) (node (lf 581701) (lf 1103478677137915946) (lf 581701) (lf 581701)) (node (lf 925803) (lf 111063023042592) (lf 925803) (lf 925803))) (node (node (lf 10134659219) (lf 837769590141796363) (lf 10134659219) (lf 10134659219)) (node (lf 7449600047) (lf 9150539923744552026166) (lf 7449600047) (lf 7449600047)) (node (lf 5302214727) (lf 101164196823048) (lf 5302214727) (lf 5302214727)) (lf 141303956185273)) (node (node (lf 101715094446217) (lf 1117015862219309152) (lf 101715094446217) (lf 101715094446217)) (node (lf 101717107859607) (lf 1008918473160179788) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510256153) (lf 6272568601973985820684) (lf 6510256153) (lf 6510256153)) (lf 3195163))) (node (node (node (lf 1597587) (lf 3285391) (lf 1597587) (lf 1597587)) (node (lf 11208532131) (lf 1053925883205468184) (lf 11208532131) (lf 11208532131)) (node (lf 106115691389105) (lf 1103489669972656136) (lf 106115691389105) (lf 106115691389105)) (node (lf 57731273252903) (lf 7305649325995941199894) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 253969) (lf 981870486713761803) (lf 253969) (lf 253969)) (node (lf 90067113590792198824411146) (lf 9150593961442522431532) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 663561) (lf 1103509464806129726) (lf 663561) (lf 663561)) (node (lf 13503516619794991923246) (lf 828759099599880230) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 46732801187861) (lf 102262098051083) (lf 46732801187861) (lf 46732801187861)) (node (lf 11216124826914795126800) (lf 1116992771199991862) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1712209) (lf 7305658325498614562824) (lf 1712209) (lf 1712209)) (lf 16577847519)) (node (node (lf 120407194837147) (lf 136348770959472) (lf 120407194837147) (lf 120407194837147)) (node (lf 16711622839) (lf 981901273039814740) (lf 16711622839) (lf 16711622839)) (node (lf 122610379350171) (lf 7010501415318493364236) (lf 122610379350171) (lf 122610379350171)) (lf 3162407))) (node (node (node (lf 11074084997) (lf 3219847) (lf 11074084997) (lf 11074084997)) (node (lf 12148121765) (lf 954848889621086236) (lf 12148121765) (lf 12148121765)) (node (lf 14161584323) (lf 1103472078591655956) (lf 14161584323) (lf 14161584323)) (node (lf 131407143297191) (lf 855768595756744730) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1302667) (lf 918828887084204043) (lf 1302667) (lf 1302667)) (node (lf 26941055131685) (lf 8043699249423435006004) (lf 26941055131685) (lf 26941055131685)) (node (lf 129206509461699) (lf 6051162634893771505672) (lf 129206509461699) (lf 129206509461699)) (node (lf 811059) (lf 7674737340853250474026) (lf 811059) (lf 811059))) (node (node (lf 6641530511650192507012) (lf 112159514984524) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12148170915) (lf 8634085135074296856634) (lf 12148170915) (lf 12148170915)) (node (lf 14698586323) (lf 7231979435594699227144) (lf 14698586323) (lf 14698586323)) (lf 3260675)) (node (node (lf 1279039888305635348) (lf 810731501582188568) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1414162721943142426) (lf 1035944470044786772) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15101305037) (lf 7453376395475658784780) (lf 15101305037) (lf 15101305037)) (lf 3309873))) (node (node (node (lf 1368199) (lf 864774695634010123) (lf 1368199) (lf 1368199)) (node (lf 8486322024707295297670) (lf 810742497637990444) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 116561924366530) (lf 134703462531104) (lf 116561924366530) (lf 116561924366530)) (node (lf 7584161893) (lf 8781415875692177211418) (lf 7584161893) (lf 7584161893))) (node (node (lf 3288473609) (lf 1116987274916986924) (lf 3288473609) (lf 3288473609)) (node (lf 103915460010125) (lf 1035926877187637300) (lf 103915460010125) (lf 103915460010125)) (node (lf 121509793849541) (lf 828744803935240200) (lf 121509793849541) (lf 121509793849541)) (node (lf 2007221) (lf 1044949475108126800) (lf 2007221) (lf 2007221))) (node (node (lf 819738705199775878) (lf 128652189450326) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 101716973625493) (lf 105559827857472) (lf 101716973625493) (lf 101716973625493)) (node (lf 6376054855) (lf 666609712812425228) (lf 6376054855) (lf 6376054855)) (lf 3326221)) (node (node (lf 990895282651824268) (lf 8265006119719660945432) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 12953559221) (lf 128650377510998) (lf 12953559221) (lf 12953559221)) (node (lf 14967070927) (lf 738671705165398036) (lf 14967070927) (lf 14967070927)) (lf 3326271)))) (node (node (node (node (lf 1106053) (lf 3440987) (lf 1106053) (lf 1106053)) (node (lf 53328528777233) (lf 981868288362102808) (lf 53328528777233) (lf 53328528777233)) (node (lf 12819325087) (lf 1117019159479058534) (lf 12819325087) (lf 12819325087)) (node (lf 15504007331) (lf 7010456384819777716246) (lf 15504007331) (lf 15504007331))) (node (node (lf 95118293082253) (lf 774704907143184412) (lf 95118293082253) (lf 95118293082253)) (node (lf 15637880969) (lf 954857685714108460) (lf 15637880969) (lf 15637880969)) (node (lf 7047094343) (lf 1103509463463952426) (lf 7047094343) (lf 7047094343)) (node (lf 925797) (lf 936856480001851424) (lf 925797) (lf 925797))) (node (node (lf 10403111059) (lf 981884780365135883) (lf 10403111059) (lf 10403111059)) (node (lf 16040468655) (lf 100063075024950) (lf 16040468655) (lf 16040468655)) (node (lf 7449731143) (lf 936823494652723208) (lf 7449731143) (lf 7449731143)) (lf 1121531563521933496)) (node (node (lf 828746454143238280) (lf 128652189450340) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 135802505322663) (lf 981896876469731404) (lf 135802505322663) (lf 135802505322663)) (node (lf 991329) (lf 6051225687487578062860) (lf 991329) (lf 991329)) (lf 3326235))) (node (node (node (lf 872488965) (lf 3359091) (lf 872488965) (lf 872488965)) (node (lf 11476983971) (lf 7527082315773431414812) (lf 11476983971) (lf 11476983971)) (node (lf 869299194305118384) (lf 1103509461182251016) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 131407277777123) (lf 7305703369191469744150) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 385035) (lf 1053928081825431563) (lf 385035) (lf 385035)) (node (lf 102815948431523) (lf 1116987273641754668) (lf 102815948431523) (lf 102815948431523)) (node (lf 50033081294923) (lf 1103509465208782916) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040943823) (lf 891813892429758502) (lf 16040943823) (lf 16040943823))) (node (node (lf 99516339626131) (lf 954868679756480523) (lf 99516339626131) (lf 99516339626131)) (node (lf 12953460911) (lf 9150503897146556252218) (lf 12953460911) (lf 12953460911)) (node (lf 123709085573325) (lf 7305676339897124077576) (lf 123709085573325) (lf 123709085573325)) (lf 140753999085758)) (node (node (lf 102815008776339) (lf 702645112269930520) (lf 102815008776339) (lf 102815008776339)) (node (lf 136902151184565) (lf 116555749441620) (lf 136902151184565) (lf 136902151184565)) (node (lf 122610245001371) (lf 828753600296828940) (lf 122610245001371) (lf 122610245001371)) (lf 3309863))) (node (node (node (lf 13221601413) (lf 94567060045835) (lf 13221601413) (lf 13221601413)) (node (lf 810742502000967812) (lf 85768618557468) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 15235342531) (lf 1103486372243030036) (lf 15235342531) (lf 15235342531)) (node (lf 8781695141208057757862) (lf 7453223280784909303834) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1433735) (lf 954857688331354156) (lf 1433735) (lf 1433735)) (node (lf 3020251149) (lf 8265096207105371308084) (lf 3020251149) (lf 3020251149)) (node (lf 8634004080183119200394) (lf 7305541231908302716936) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 2007267) (lf 7305766433879904206896) (lf 2007267) (lf 2007267))) (node (node (lf 7822230220957683957892) (lf 116557292945492) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12282388627) (lf 102262098395194) (lf 12282388627) (lf 12282388627)) (node (lf 14698569875) (lf 7674728314962298044424) (lf 14698569875) (lf 14698569875)) (lf 3547567)) (node (node (lf 86322065875085) (lf 7822239225953552613400) (lf 86322065875085) (lf 86322065875085)) (node (lf 105015911276715) (lf 1117009263874408532) (lf 105015911276715) (lf 105015911276715)) (node (lf 14832738461) (lf 8781559983183671934988) (lf 14832738461) (lf 14832738461)) (lf 3506485))) (node (node (node (lf 10268778629) (lf 954846689523597323) (lf 10268778629) (lf 10268778629)) (node (lf 15637733541) (lf 819749697698054188) (lf 15637733541) (lf 15637733541)) (node (lf 954875284410613892) (lf 134702523777060) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 16644907238) (lf 1044936278955327514) (lf 16644907238) (lf 16644907238))) (node (node (lf 5436219409) (lf 864790088797028363) (lf 5436219409) (lf 5436219409)) (node (lf 846771849111306380) (lf 1035926877858742324) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 121510062301325) (lf 7674521149379438624776) (lf 121510062301325) (lf 121510062301325)) (node (lf 8121147447) (lf 8560199081786545356862) (lf 8121147447) (lf 8121147447))) (node (node (lf 18143619768341) (lf 136348770959446) (lf 18143619768341) (lf 18143619768341)) (node (lf 9002857884217955877012) (lf 1008911876358930496) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6510272597) (lf 6493920523659648335884) (lf 6510272597) (lf 6510272597)) (lf 3260687)) (node (node (lf 4228128799) (lf 8265060162915189489688) (lf 4228128799) (lf 4228128799)) (node (lf 12685058205) (lf 1008926170815397978) (lf 12685058205) (lf 12685058205)) (node (lf 6510338129) (lf 891794094777696276) (lf 6510338129) (lf 6510338129)) (lf 3440961)))) (node (node (node (node (lf 1597573) (lf 3211615) (lf 1597573) (lf 1597573)) (node (lf 87046200935750735069642768) (lf 8486511163792654336024) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1581121) (lf 1103466580228128776) (lf 1581121) (lf 1581121)) (node (lf 6778806309) (lf 792716001010778134) (lf 6778806309) (lf 6778806309))) (node (node (lf 112710479093893) (lf 837755296490422283) (lf 112710479093893) (lf 112710479093893)) (node (lf 1044936279761125512) (lf 94564711579692) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 7047012361) (lf 1103496269726875696) (lf 7047012361) (lf 7047012361)) (node (lf 827437) (lf 1044946171204288544) (lf 827437) (lf 827437))) (node (node (lf 14161240211) (lf 918836583665713163) (lf 14161240211) (lf 14161240211)) (node (lf 12819226791) (lf 1008906378800791606) (lf 12819226791) (lf 12819226791)) (node (lf 14966989007) (lf 7231862342004387381256) (lf 14966989007) (lf 14966989007)) (lf 2105533)) (node (node (lf 32437673631771) (lf 136348770959460) (lf 32437673631771) (lf 32437673631771)) (node (lf 9076626847213796245654) (lf 1053954470105088076) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1794139) (lf 7305604284502109274124) (lf 1794139) (lf 1794139)) (lf 3490077))) (node (node (node (lf 1409392645) (lf 3252619) (lf 1409392645) (lf 1409392645)) (node (lf 1351717) (lf 819740901605031964) (lf 1351717) (lf 1351717)) (node (lf 1153027620231119024) (lf 1103475376589717516) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 131407277777063) (lf 7453376400973216923670) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 647199) (lf 810742499986800684) (lf 647199) (lf 647199)) (node (lf 129205167055019) (lf 9150638997438796218412) (lf 129205167055019) (lf 129205167055019)) (node (lf 99740291233317385855918090) (lf 1103512763877933126) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1076488969238724782) (lf 1044936279760633894) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 117108525703317) (lf 1008911876090232843) (lf 117108525703317) (lf 117108525703317)) (node (lf 12953460881) (lf 954865383100809274) (lf 12953460881) (lf 12953460881)) (node (lf 114912791199888) (lf 7453277314084833198088) (lf 114912791199888) (lf 114912791199888)) (lf 2105593)) (node (node (lf 8043618172539944263818) (lf 774702704563159064) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12953526425) (lf 8486511196778003169364) (lf 12953526425) (lf 12953526425)) (node (lf 999920078253801626) (lf 7305676342096147333132) (lf 999920078253801626) (lf 999920078253801626)) (lf 3244331))) (node (node (node (lf 7231862348606289805445) (lf 702645106632753163) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 10847144912193109417990) (lf 1035913683048103964) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1613893) (lf 134702523662358) (lf 1613893) (lf 1613893)) (node (lf 1908841) (lf 6494019610548032061466) (lf 1908841) (lf 1908841))) (node (node (lf 1695919) (lf 981879282806915083) (lf 1695919) (lf 1695919)) (node (lf 3020201997) (lf 1008905279020646452) (lf 3020201997) (lf 3020201997)) (node (lf 44535388921925) (lf 666607513789169672) (lf 44535388921925) (lf 44535388921925)) (node (lf 2023635) (lf 8560199074089963962416) (lf 2023635) (lf 2023635))) (node (node (lf 84023517438318590189256710) (lf 1053958870366240852) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1482805) (lf 918839883811356736) (lf 1482805) (lf 1482805)) (node (lf 1531270608053633044) (lf 8191246156226359771144) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3227913)) (node (node (lf 121506572230797) (lf 9150404799263056248856) (lf 121506572230797) (lf 121506572230797)) (node (lf 855787295844221082) (lf 123152013983830) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 105784551419033653416149022) (lf 7305586274501646270484) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3359035))) (node (node (node (lf 106507) (lf 981868287690473483) (lf 106507) (lf 106507)) (node (lf 12416508041) (lf 837764095402262572) (lf 12416508041) (lf 12416508041)) (node (lf 6912925767) (lf 1103496268921569316) (lf 6912925767) (lf 6912925767)) (node (lf 131407411962027) (lf 7674737332057157451802) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 11879456905) (lf 98965106901044) (lf 11879456905) (lf 11879456905)) (node (lf 3288719399) (lf 1116991671688364084) (lf 3288719399) (lf 3288719399)) (node (lf 990906280989769868) (lf 6272586614173472079880) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 2040055) (lf 8560226106682844512324) (lf 2040055) (lf 2040055))) (node (node (lf 2214797335) (lf 1053962168901124186) (lf 2214797335) (lf 2214797335)) (node (lf 34638307581975) (lf 1116998268758032448) (lf 34638307581975) (lf 34638307581975)) (node (lf 794711) (lf 7305577262904345001996) (lf 794711) (lf 794711)) (lf 3195157)) (node (node (lf 6375596059) (lf 954846689658306584) (lf 6375596059) (lf 6375596059)) (node (lf 35738356244535) (lf 1117012562409193562) (lf 35738356244535) (lf 35738356244535)) (node (lf 123710025212113) (lf 8560081965106489327636) (lf 123710025212113) (lf 123710025212113)) (lf 3211591))))) (node (node (node (node (node (lf 155655) (lf 3195211) (lf 155655) (lf 155655)) (node (lf 12819095707) (lf 954846691403137048) (lf 12819095707) (lf 12819095707)) (node (lf 12953575611) (lf 1053965465624068192) (lf 12953575611) (lf 12953575611)) (node (lf 1153045214564942032) (lf 7674737328758622568468) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 1269899) (lf 83572212662296) (lf 1269899) (lf 1269899)) (node (lf 15637815461) (lf 9150449846254446313516) (lf 15637815461) (lf 15637815461)) (node (lf 126457663250566) (lf 1103496269055787046) (lf 126457663250566) (lf 126457663250566)) (node (lf 130857655943338) (lf 891806189405683744) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 1543675923) (lf 98963563118603) (lf 1543675923) (lf 1543675923)) (node (lf 7449468971) (lf 8265096208204882935862) (lf 7449468971) (lf 7449468971)) (node (lf 5436465223) (lf 8559982879317617229832) (lf 5436465223) (lf 5436465223)) (lf 16577781943)) (node (node (lf 2214797321) (lf 123152819290119) (lf 2214797321) (lf 2214797321)) (node (lf 101717107957911) (lf 954875277900152908) (lf 101717107957911) (lf 101717107957911)) (node (lf 8120885273) (lf 8781316788803793485836) (lf 8120885273) (lf 8120885273)) (lf 3277079))) (node (node (node (lf 1335435) (lf 3391845) (lf 1335435) (lf 1335435)) (node (lf 2617548835) (lf 83570400722968) (lf 2617548835) (lf 2617548835)) (node (lf 175926222913568) (lf 1103478674856214536) (lf 175926222913568) (lf 175926222913568)) (node (lf 1892455) (lf 1044917583901622294) (lf 1892455) (lf 1892455))) (node (node (lf 7527046280383705464964) (lf 954848892238331932) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 32438613270563) (lf 981879284283686956) (lf 32438613270563) (lf 32438613270563)) (node (lf 565257) (lf 134704134553680) (lf 565257) (lf 565257)) (node (lf 110620845065368920025317422) (lf 7305793448880598712356) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 46731190542357) (lf 1008908580441292858) (lf 46731190542357) (lf 46731190542357)) (node (lf 62126769446957) (lf 1116992771199893558) (lf 62126769446957) (lf 62126769446957)) (node (lf 14966972615) (lf 6494001586253917896712) (lf 14966972615) (lf 14966972615)) (lf 17249001711)) (node (node (lf 85232590831888008332066826) (lf 136347495825415) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 101717107974297) (lf 1053954470507790412) (lf 101717107974297) (lf 101717107974297)) (node (lf 1558295504352788506) (lf 855760899175350284) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3277089))) (node (node (node (lf 4630814725) (lf 3473785) (lf 4630814725) (lf 4630814725)) (node (lf 10773348923200854310916) (lf 918820092602056732) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 5033746499) (lf 1103496267310956556) (lf 5033746499) (lf 5033746499)) (node (lf 127008828350631) (lf 765696601867157530) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1302673) (lf 837764092583575563) (lf 1302673) (lf 1302673)) (node (lf 8633913990596238000266) (lf 864790092018352180) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 120410282221763) (lf 5460866824533992112136) (lf 120410282221763) (lf 120410282221763)) (node (lf 62129454063665) (lf 7305703380186586021930) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 117108525670533) (lf 1116998269764829248) (lf 117108525670533) (lf 117108525670533)) (node (lf 3959873587) (lf 981886980059775034) (lf 3959873587) (lf 3959873587)) (node (lf 5839167571) (lf 936849886690279432) (lf 5839167571) (lf 5839167571)) (lf 17248821441)) (node (node (lf 18143888236557) (lf 774702706307989528) (lf 18143888236557) (lf 18143888236557)) (node (lf 34638576050203) (lf 1053958868151599188) (lf 34638576050203) (lf 34638576050203)) (node (lf 14832853197) (lf 1044936278015803404) (lf 14832853197) (lf 14832853197)) (lf 3211569))) (node (node (node (lf 581639) (lf 810731505138958360) (lf 581639) (lf 581639)) (node (lf 15503581351) (lf 1116978477548830748) (lf 15503581351) (lf 15503581351)) (node (lf 6778691653) (lf 134701180551200) (lf 6778691653) (lf 6778691653)) (node (lf 7584161895) (lf 7674611231267590848538) (lf 7584161895) (lf 7584161895))) (node (node (lf 3288473613) (lf 1035922481624170540) (lf 3288473613) (lf 3288473613)) (node (lf 95119232770189) (lf 1008905279289163828) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912724082885) (lf 675614713043927048) (lf 114912724082885) (lf 114912724082885)) (node (lf 1108019663920054450) (lf 936857586492899398) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 100615985504407) (lf 123151745466379) (lf 100615985504407) (lf 100615985504407)) (node (lf 101716973740181) (lf 954868681635692608) (lf 101716973740181) (lf 101716973740181)) (node (lf 1098995421161226388) (lf 8560289124092278980616) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3244301)) (node (node (lf 990895282651873428) (lf 837753101091291160) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12685107381) (lf 7517012054) (lf 12685107381) (lf 12685107381)) (node (lf 15101321435) (lf 828747003763834900) (lf 15101321435) (lf 15101321435)) (lf 3162431)))) (node (node (node (node (lf 286739) (lf 3391829) (lf 286739) (lf 286739)) (node (lf 14966841503) (lf 1053925882802651160) (lf 14966841503) (lf 14966841503)) (node (lf 12953575583) (lf 128650377511012) (lf 12953575583) (lf 12953575583)) (node (lf 7181492323) (lf 8560289130689348747284) (lf 7181492323) (lf 7181492323))) (node (node (lf 80999653353768227677749252) (lf 1116976279532273688) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12416589961) (lf 918828889500385324) (lf 12416589961) (lf 12416589961)) (node (lf 7047012421) (lf 134702523826218) (lf 7047012421) (lf 7047012421)) (node (lf 876645) (lf 127555697704992) (lf 876645) (lf 876645))) (node (node (lf 10403094675) (lf 837769595577647158) (lf 10403094675) (lf 10403094675)) (node (lf 11879702699) (lf 1008906378532274230) (lf 11879702699) (lf 11879702699)) (node (lf 6375989323) (lf 855758700152094728) (lf 6375989323) (lf 6375989323)) (lf 1153058410315284712)) (node (node (lf 828746454143238280) (lf 126450683117579) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 135802102669479) (lf 112156897624140) (lf 135802102669479) (lf 135802102669479)) (node (lf 991317) (lf 6493929530858903093260) (lf 991317) (lf 991317)) (lf 3244315))) (node (node (node (lf 1597603) (lf 3309935) (lf 1597603) (lf 1597603)) (node (lf 11476967587) (lf 1116976278525575192) (lf 11476967587) (lf 11476967587)) (node (lf 141300197744817) (lf 1103490769484300296) (lf 141300197744817) (lf 141300197744817)) (node (lf 61029808136231) (lf 828753600967917590) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 385041) (lf 1008892084880637963) (lf 385041) (lf 385041)) (node (lf 90068884478223274941366282) (lf 1035922479141126188) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7047094281) (lf 1103490773510832196) (lf 7047094281) (lf 7047094281)) (node (lf 16040943847) (lf 7305703377987562766374) (lf 16040943847) (lf 16040943847))) (node (node (lf 83418980732527781374738436) (lf 102263910432826) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11216124835161333678096) (lf 864793390553235514) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 6510223439) (lf 8560036922513145774088) (lf 6510223439) (lf 6510223439)) (lf 16577847487)) (node (node (lf 102814874558611) (lf 6715317487938654404632) (lf 102814874558611) (lf 102814874558611)) (node (lf 136901614297241) (lf 1008922871206690900) (lf 136901614297241) (lf 136901614297241)) (node (lf 121510733373595) (lf 7453223273088327909388) (lf 121510733373595) (lf 121510733373595)) (lf 3211559))) (node (node (node (lf 13221568645) (lf 3416479) (lf 13221568645) (lf 13221568645)) (node (lf 11611185285) (lf 8634031075386093895708) (lf 11611185285) (lf 11611185285)) (node (lf 15235326147) (lf 1103475377126588436) (lf 15235326147) (lf 15235326147)) (node (lf 135805189808295) (lf 891797393312579610) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1433739) (lf 918828891312324652) (lf 1433739) (lf 1433739)) (node (lf 26941055131661) (lf 918833286741590068) (lf 26941055131661) (lf 26941055131661)) (node (lf 129207314800843) (lf 6272523563778688778248) (lf 129207314800843) (lf 129207314800843)) (node (lf 679987) (lf 8560181056392919564330) (lf 679987) (lf 679987))) (node (node (lf 7822122132367603810436) (lf 1053954472319729740) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12148170899) (lf 1008908578629353530) (lf 12148170899) (lf 12148170899)) (node (lf 14295916739) (lf 7305766411889671651336) (lf 14295916739) (lf 14295916739)) (lf 3318163)) (node (node (lf 1279039888305635340) (lf 810731502521712664) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 105016045559979) (lf 9150621005030519259220) (lf 105016045559979) (lf 105016045559979)) (node (lf 15101304989) (lf 7674737324360576057356) (lf 15101304989) (lf 15101304989)) (lf 3375413))) (node (node (node (lf 1630343) (lf 918817891967762443) (lf 1630343) (lf 1630343)) (node (lf 11879637157) (lf 810742498443296812) (lf 11879637157) (lf 11879637157)) (node (lf 954875284410613892) (lf 134705744511008) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 8121032805) (lf 7305703371390492999706) (lf 8121032805) (lf 8121032805))) (node (node (lf 5435957257) (lf 819754091852234763) (lf 5435957257) (lf 5435957257)) (node (lf 846773498580123812) (lf 1053941275965554740) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 112713566560397) (lf 7010438362724686807048) (lf 112713566560397) (lf 112713566560397)) (node (lf 2023543) (lf 7305793463174249873470) (lf 2023543) (lf 2023543))) (node (node (lf 819742003801809030) (lf 9060614230) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 9002857885867424759972) (lf 105560633163840) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6376054807) (lf 6051198665889813790732) (lf 6376054807) (lf 6376054807)) (lf 3162383)) (node (node (lf 1302559) (lf 864774698050256920) (lf 1302559) (lf 1302559)) (node (lf 12953559213) (lf 1117021358502264918) (lf 12953559213) (lf 12953559213)) (node (lf 14967070879) (lf 765693303332274196) (lf 14967070879) (lf 14967070879)) (lf 3350935)))) (node (node (node (node (lf 1138821) (lf 3490139) (lf 1138821) (lf 1138821)) (node (lf 53330676293661) (lf 8634058094784834912280) (lf 53330676293661) (lf 53330676293661)) (node (lf 12819292335) (lf 1117021358502314090) (lf 12819292335) (lf 12819292335)) (node (lf 15772442819) (lf 7305604289999667413014) (lf 15772442819) (lf 15772442819))) (node (node (lf 112710479126669) (lf 810733698323546123) (lf 112710479126669) (lf 112710479126669)) (node (lf 828759099600830600) (lf 954857686519414828) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 5436399625) (lf 134702523875376) (lf 5436399625) (lf 5436399625)) (node (lf 925773) (lf 909835981346619424) (lf 925773) (lf 925773))) (node (node (lf 12013723795) (lf 1008906378532012043) (lf 12013723795) (lf 12013723795)) (node (lf 11745452199) (lf 1116992771199778870) (lf 11745452199) (lf 11745452199)) (node (lf 7449862223) (lf 1044909887320227848) (lf 7449862223) (lf 7449862223)) (lf 1153058410180968632)) (node (node (lf 101165338640520) (lf 7517011979) (lf 101165338640520) (lf 101165338640520)) (node (lf 7010591510958326464662) (lf 1008918473428697164) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 794649) (lf 6125012663782550487052) (lf 794649) (lf 794649)) (lf 3375389))) (node (node (node (lf 1409359877) (lf 3391859) (lf 1409359877) (lf 1409359877)) (node (lf 12013887651) (lf 810733701544968220) (lf 12013887651) (lf 12013887651)) (node (lf 9445602264933595545776) (lf 1103512759717183496) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 128108608643271) (lf 891813891356016662) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 647179) (lf 1053928084040663068) (lf 647179) (lf 647179)) (node (lf 129204227498147) (lf 1035922479812231212) (lf 129204227498147) (lf 129204227498147)) (node (lf 50032947060803) (lf 1103512763743715396) (lf 50032947060803) (lf 50032947060803)) (node (lf 16040943791) (lf 909828290939273254) (lf 16040943791) (lf 16040943791))) (node (node (lf 117108525670547) (lf 105562176667712) (lf 117108525670547) (lf 117108525670547)) (node (lf 12953460909) (lf 954865381355978810) (lf 12953460909) (lf 12953460909)) (node (lf 123709085556881) (lf 7010555456314998652936) (lf 123709085556881) (lf 123709085556881)) (lf 140753998954686)) (node (node (lf 120409073868947) (lf 9150287705672744402968) (lf 120409073868947) (lf 120409073868947)) (node (lf 12416622745) (lf 1117009263874195540) (lf 12416622745) (lf 12416622745)) (node (lf 120410684874907) (lf 7305658327697637818380) (lf 120410684874907) (lf 120410684874907)) (lf 3326247))) (node (node (node (lf 11074183301) (lf 112159246352395) (lf 11074183301) (lf 11074183301)) (node (lf 1368103) (lf 85769423863836) (lf 1368103) (lf 1368103)) (node (lf 14161633475) (lf 1103489670777962516) (lf 14161633475) (lf 14161633475)) (node (lf 9076843046387410583718) (lf 6272640667264605274138) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1695879) (lf 94567060389932) (lf 1695879) (lf 1695879)) (node (lf 26941055082509) (lf 954862083760619572) (lf 26941055082509) (lf 26941055082509)) (node (lf 8634058124478226456714) (lf 7453115184498247565320) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 2007251) (lf 7305793455477668479024) (lf 2007251) (lf 2007251))) (node (node (lf 7822230220957885309060) (lf 116554004594699) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12550824099) (lf 1116994970223149114) (lf 12550824099) (lf 12550824099)) (node (lf 981901281160872082) (lf 8191237149027105013768) (lf 981901281160872082) (lf 981901281160872082)) (lf 3383707)) (node (node (lf 103914386186389) (lf 819738700836945944) (lf 103914386186389) (lf 103914386186389)) (node (lf 105015911276699) (lf 119853479051350) (lf 105015911276699) (lf 105015911276699)) (node (lf 8265136760400524181660) (lf 5682272796012252938260) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3359031))) (node (node (node (lf 10268844169) (lf 954846693215076376) (lf 10268844169) (lf 10268844169)) (node (lf 12416589991) (lf 9150404810258172526636) (lf 12416589991) (lf 12416589991)) (node (lf 116561924366468) (lf 1103486373316771876) (lf 116561924366468) (lf 116561924366468)) (node (lf 1925227) (lf 7453340374375221149722) (lf 1925227) (lf 1925227))) (node (node (lf 9731940489) (lf 918833285130780683) (lf 9731940489) (lf 9731940489)) (node (lf 846773498580074636) (lf 9150620987438333214772) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 121509793800333) (lf 8191029983444245594120) (lf 121509793800333) (lf 121509793800333)) (node (lf 7986798679) (lf 7674737355146901635140) (lf 7986798679) (lf 7986798679))) (node (node (lf 13745439023113) (lf 1008926169741606923) (lf 13745439023113) (lf 13745439023113)) (node (lf 9002857885867424645268) (lf 1008911877164236864) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 712789) (lf 828743704692031500) (lf 712789) (lf 712789)) (lf 3293455)) (node (node (lf 6375612447) (lf 918817893578801176) (lf 6375612447) (lf 6375612447)) (node (lf 12684992669) (lf 1035947767908565082) (lf 12684992669) (lf 12684992669)) (node (lf 6510338081) (lf 1044916484389994516) (lf 6510338081) (lf 6510338081)) (lf 3506497)))) (node (node (node (node (lf 1204359) (lf 3277151) (lf 1204359) (lf 1204359)) (node (lf 87046201075363972919820304) (lf 1008889886931681304) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 35738356162593) (lf 134699301470216) (lf 35738356162593) (lf 35738356162593)) (node (lf 7047258149) (lf 101165136347158) (lf 7047258149) (lf 7047258149))) (node (node (lf 112711552835717) (lf 837755301926486044) (lf 112711552835717) (lf 112711552835717)) (node (lf 1044936280432230536) (lf 1053936877918928940) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 663621) (lf 1103509463866605616) (lf 663621) (lf 663621)) (node (lf 630829) (lf 828753601907441700) (lf 630829) (lf 630829))) (node (node (lf 7748434236364146507923) (lf 954865381221548043) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16040452263) (lf 1008906379606097974) (lf 16040452263) (lf 16040452263)) (node (lf 16040730831) (lf 7305649318299359805448) (lf 16040730831) (lf 16040730831)) (lf 2007261)) (node (node (lf 32437539397651) (lf 126451354222603) (lf 32437539397651) (lf 32437539397651)) (node (lf 9076653869361651826838) (lf 112157703045196) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 52232909840411) (lf 7453178237092054122508) (lf 52232909840411) (lf 52232909840411)) (lf 3522845))) (node (node (node (lf 2483134469) (lf 3375481) (lf 2483134469) (lf 2483134469)) (node (lf 55528894275619) (lf 837755300114546716) (lf 55528894275619) (lf 55528894275619)) (node (lf 1153027620096901296) (lf 1103478675124649996) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 135805324288199) (lf 7674737329858134196246) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 647215) (lf 810742494416699403) (lf 647215) (lf 647215)) (node (lf 129205167022243) (lf 1116987273641852972) (lf 129205167022243) (lf 129205167022243)) (node (lf 99740291233317385788735498) (lf 1103509465611436106) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7584211025) (lf 1071957877524906022) (lf 7584211025) (lf 7584211025))) (node (node (lf 99516071190661) (lf 105559827677195) (lf 99516071190661) (lf 99516071190661)) (node (lf 864788446912544912) (lf 9150539925943575281722) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1008921229322190992) (lf 8191147077034557440008) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 2105569)) (node (node (lf 8043618171440365453450) (lf 8043555118842196099096) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 16711688377) (lf 8634085149367948017748) (lf 16711688377) (lf 16711688377)) (node (lf 990912328639266970) (lf 7453250294686092181516) (lf 990912328639266970) (lf 990912328639266970)) (lf 3260715))) (node (node (node (lf 1105927) (lf 702645114081869848) (lf 1105927) (lf 1105927)) (node (lf 88859811120685952352403462) (lf 1053928081826021404) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5704818755) (lf 1103490770423824406) (lf 5704818755) (lf 5704818755)) (node (lf 62129454243941) (lf 828755800259641370) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 7600842271574581133446) (lf 981879286095626284) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 97318390292645) (lf 98962758090804) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535388921869) (lf 7231790284410349322248) (lf 44535388921869) (lf 44535388921869)) (node (lf 2023603) (lf 909831590682116158) (lf 2023603) (lf 2023603))) (node (node (lf 84023517546408279848181766) (lf 116555749425159) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 29140480991253) (lf 918839884616663104) (lf 29140480991253) (lf 29140480991253)) (node (lf 117112149942421) (lf 8560181037701221892104) (lf 117112149942421) (lf 117112149942421)) (lf 3260681)) (node (node (lf 103914386137229) (lf 7822257240352062128152) (lf 103914386137229) (lf 103914386137229)) (node (lf 855787295844155546) (lf 123152819290198) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 12913153249393756454942) (lf 8559964871516177481748) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3391803))) (node (node (node (lf 221195) (lf 981868290979348504) (lf 221195) (lf 221195)) (node (lf 15637880999) (lf 837764096207568940) (lf 15637880999) (lf 15637880999)) (node (lf 98531217821735768159698950) (lf 1103509463061299236) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131407411765419) (lf 8191264180520473935898) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 14026940553) (lf 98961818288139) (lf 14026940553) (lf 14026940553)) (node (lf 4228259887) (lf 837769593765707830) (lf 4228259887) (lf 4228259887)) (node (lf 990904631520952460) (lf 6493947543058389352456) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16712130791) (lf 8560199086184591867974) (lf 16712130791) (lf 16712130791))) (node (node (lf 1677910025) (lf 119854284357643) (lf 1677910025) (lf 1677910025)) (node (lf 65424633159703) (lf 1053947873438023744) (lf 65424633159703) (lf 65424633159703)) (node (lf 8120967255) (lf 7453151215494289850380) (lf 8120967255) (lf 8120967255)) (lf 3227925)) (node (node (lf 4228112407) (lf 8265096191712208519192) (lf 4228112407) (lf 4228112407)) (node (lf 96111964126363120197550110) (lf 1053962167089184858) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 141302345490641) (lf 1044936278552674324) (lf 141302345490641) (lf 141302345490641)) (lf 3227975))))))
set_option maxRecDepth 524288 in
private def p28316 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ee63dc82ae9fff3ffc0395049830e08720d2c07f021207140d250478c2e00c2822c5f704413f76279853c86471adc191475d8eba20f43e4832b0d320cba168c2d10f8d07960768fdc83c7079439181e2a0870fcc17747c785fe03c420f832a8f771f1c3dd4ffb83f601941be8ffaa08311242384fc5805e0952244c06f09113e8e3c287e88fd73f143dac8210fd51e4e3c987b4887b1c6c3918436886b10f438e843490131fbc404478b90961e2a7cccf9905523e8a81fc07d01ce0b5c01f808ea07b041c0ba815aa07700b423a5039810e082481750378c0a150281ac165023d3fbe7f782b09e2f022478b4775809e3ca212dc06504b503063ba80c0a0070194801503380ca0df47db50318202146c06f502f820240b628e80de9fa73f4c049502b866a037a10dc41f043540a60408fe48ffb1e343fe502789b614f2812cf8504414036223900c9f6f3edc060502386063e62810c1012039407e3fe8807909a201a80ec089061e037a26bc08b09ad3ee60608fb902b9136604584d8a03701b418880dea02f07ec03f9016a0330df47d35017821640561be8fe4a02700d404950119fd21ef23bcc7790181403e030817b02b9403633c84be9fb305ec7ec476f8ede03027cecf9d04b520de42788370da140260309008a0173fa43e45009807201ca803c17b01d60bf47d35005883e0cba7d3c0611f8a20843da8259001e00147d34fc580c21d843c48fc49f6f3edc12e5003821607e404083c706fa06947fd87850f1d3eb600980c11f5a1d2a3e0c8210f813ebe0448faea00308bc17948058fde20123c9c8210f253f4e7e980c08ee31dc40604fff9fd6086a7fecfe90ecd3fee085815a855b0f1c1564ff98a96176c2d14ff781020ab23efc84f0fbd3f6603080eb03e6086c0ad8f858f0a1e92502c7c110421daa421c08501f20bac7ec47f590861fd23a8c751101926ce4d981250252293a4d9ca05025a26ca409c84f10251f767c287dc9087211442147778eee0302407c84f101d3d5e1a283628f731ee47ab832a8eaf10843ab87dc9f1b3e341b04ff5868a0d827f9c51f01bd3f3e07b8fce9f27031c0668f929fe301ac105838b02d13fbe0608fad0f753fb642587b88f6320f43d84feb8f4a3fa641e875c9fbb01947ee4fe782f6086a7f2c06301823ee40b04fe390a21f727f0cf8d0e153f7e3dd87c706593f7601b80729fb70d147c7cf8f0e151d9642687648f8b1f141964fd980a6028a7ebc84d0f753ede7db87b09f9301947e44fd583e2071c06080911fa71dbc42587629fa3039c16b832c9f9f021402480a28ea303043a887788ee71dcc06047ff907a1ffa7e6c7b51042200a7e5c74f06593f26115825a9f8f111c2b9847e9f8b01cc001815a9f87023c7e0c32b1f7f1d943e3c84d0f8d3ef6045851901bd3eee7dc80c08f9b1f340604785907a1e127dcc7851f6f20f43b947cd8eea3d240ad474f8e9e1f323c0c84b0f013ed6031803901d605ec7cac07301823e543ac4791905a1e427d1cf5906551eb67d187ac9f6707e40ad4fb190961eb23c6c84d0f193ebe11782c89f5b21343b84fab8f4208727d4c0c11f2a1e820dec08703791e1e3c3882d0f653e9e0ad80731f4b1e047d1c84b0eb13e863d1877d909a1df27cdc0891f353d0e0458f429f3f1d3c3da4f9d8f6a03043a787769f370c6416241c1810e07027ccc22b04b1070608a81c09f2f0cac3e2c0c10f8a3e56425876e9f2701440514f918d1a2afa3edc08703811d563aa87da9efb3df43ee41cd834207327c7c3631f1b21043e8c84f0fa13e263768f888ea7210c3a987f508413e2e19284209f130d241b84f8782420d8a3f8c6cf06c51d5e3ab87f09f0b1d5c3f884229f07108c1c18f818fe21f5e42887d69eff085c2114f7b87ce3dea3e9c7d308461d4c3fa4f7d90a21f3a7bdc3b71eed3de61a183629eef1bac1a5814306e13dd62e387249ee705641c1483990721b42408c81110a21e5a7b8c6fd0e693dbe42888109edb1e6c7b5c8450fa53da6015802d0c353d9e11c831b05853c6e36a8f1a9ecb0fc43924f6386320b022a1c317058514e629c80cb0a853d861ee83e1011208bc18c82c29ebf08bc17282c09e6b114479a4ba58116148422884d897372e6c7af865f0cd62e927afcbab0cc22e8a5cdcba1173e19945cd4b3596622cd43358b329ebb3d346b284991ab53d6e1968f598f5a3d5e42587c49eab0fa41f047158dfa1c527a9c527041a17c23f3c84b0fcd3d463a08f4f87de1c927a6c4ab0926357a240c06f09013d2e4008f49905a1e1a241c4830c6e18fc3734f4787ce0d2c1b7423381a2035c0184231846208cc3734f4580de14842404f438a4613627a0cabf07d22d6a79fc52b01bd155e08985569e7b173427e481b8a0a14ca405c5090a661784405884b10353cee2e685008e2f1ba438b4f398dd21bf43894f378dfa1c0c33a4f35811614842694f338bfe17f43924f278116112c7934f318a363cbe037844909053cb628d85409e5701a428d84829e5301a407f80789e4f139c28c84d29e4b146c2404f238dae3c862ea8f1f87ee1c9278ec6d71e370fc478cc5d50e493c5e18d82c49e2b08d41604827909e209a789c64d1e113c4608e81ba9e1f3c3c5e0857917bd3c3e2bf858b17693c362a7855100613c2e1a383fd07913c2611a831704d93c1e2ed854b0b41) (ReplayFast.packedGroup 6 0xb7c89cc22f058101360268078a26f447c06f808707c144d626f84dd1af544ce2e7904ca26305fc6b4512f8d8a19e484f512d806a137c0484db385f60bf46d9512b80ae054a894c64d04d9449e3a18724a24b19e425d5123a00e1d9a890c01904a94176022905ca23f022418c80dea23b03b4039511b820e042c6b5511982361f6a7dcc0631f7140468088ff6a22f0b3c88ac22b1fed444e39f8732a223184c38386e6a21f0cec1f7809905e51eee17d832b0f763fda886c2fb04520b34157510b840a04540b850f18a4243c27ddc1f31f76057a884c20707b20c6420d510787b23d8a882c5d5014207b2881c43f2102182a880c337087d43fe09d8370a1fb09341b750fb82860ecc1b850f98e8a1c9287bc5cb0e4943d62e5856282af043c0dc415182ae00640a850f381f614fa878c451091111de05082f688db11b400e8476a1df03ec05350ed89de112c23750eb8b8a15342b250e986960f82873c54d0ad143961d98376a1c70fb439250e186920dca86fc7e11ed63d5a86ec2b91ea9267e2e384cb0b71263e4cf898ea1b715342dc50d987d21c923fac7f50845435e0a48374a1ab04f42b250d38a9616a2868c12d03a1433e1de843ea19b132c36a8682a1973f8c3cb50c985721a124cfc695133d431e15c83daa18b0d141e650c3866e10da860c07f00fa42fe10b81ce900715242d347ff80ca200c3ff8f9f0ee6002c12d50bd810a07a285dc5c70b7d42e602a80a49e77135c26c844b1e753d2e031857310763d2c0b0408f8396023a1ffc2ff083e0ffa85bc6110d0542d617f841f0eee1ed41ff50b38b9e07b276bc49b094e3b5a858cdd50c5e3732857c049014942b618a851f0d7942ae1028115037142a62d98f108c13182438d8602a0ef023c83b821ca14f107c0fa8ffea14b07fc1be815aa147112483750a1837206f408e85b8a13f0b341148fdea08f186482346438c861924373509d8ba61c9284dc313067d115622a84530dcd42661fa836e9fdf020418283c71fdd3fee1be8ffb0f0e0962811c37d020e408c3c3815aa12f146c244509582a6174c0f45093844e40243d68258a1230d241b7508f88621c92846c315067d422e35a8732a0b30c0c115808100ca1dcc3bb87b10f824162844c0e3006a01ca843c59d03514216107841aa107174439250818626083c817507f841e3cfa83ec6110d1141ee0868170a097082c035904aa0f3087404890778eca1e8a83ac52709113cfe1908f3ea0e7149c24350718efe1d9a7f5cfeb043941be29384809f8f1dfc3c28fc6940b03c40e5803d140941b61a283c8a0d7139404850698ba21592502c2cf1409419e2fd821ca0cb05747a480128b431f8c40b85a0a0c700bc23850618dd21c927c2c5f70ade08747c2815c9eb70bf431586c31eb6096a82fc57302c13eae3b78faaa0bb156c097505b8d12186412a505984b20ac41bc9057878a106a82ac23104a9414e2948f2ea0a31d343e7470f8dfa1c3a81ec20b021a05a2818c6951385405e190852901bd404e39586869fbf0bec7ef82aea01f1a54123500d878a107420d50079fd201ca802c0fb09e6029a7eac44908e53f4e0a6802b04a928160478a05055d1ee604082cd04521ee27e3c12f0aee0572226c44f089a1b9a7d9c0731f4a3eca7e2c73d1e713f0e3eb87ce9f6b039c01f82d71f690e7e0bd8fb2872f0e5c36f839e9f3301947cc47b985f61ee27dbc01d1f893ed603e8fc29f3b01f47e94f5d80ca3e727a6c0651f6d21460728fd4890701bc241484f83e63ed2156c0810559213617f90049097020c80648458a2e178a41ec309202d20ee2878fc68e2b1ba438a48398cba3d7241ac1f3207920ce0379030906307cc807482f83e6401a416c07d202520962568f4c80e70184039425980ca0962049c07d01250abe04082ae834f01fc0d341a980fe06a2047c07d011d12ee04184ba88ff019c23f425f80ca097a12ec06504b90586031816082bb018c0ae415f80c6057a0adc06302b512e604184b8897b020c25e409180fa0242158c081056112fe04184be8ff7211441c4799909e1e623bfc83d0efd1dbe425876e8e93212c3a447f98ff61fe23f2c7fb0fc91e7e3fd879e902f209440b479d904a1e72415c83310551d36428874c9053214441447ef8fde20c2411c7ef104520363f7880c90432084417481f905a207a3d3c82d0f4d1d2e426874a8f5721343d546d190761b423a6c8350da1004e3a680128e971d2c00947498e92004a7ffc0eb00c23ffa811c06520453ece08580631f6506960f881a49eef0f9c7bb4f6781123d9a2a1c0890a853d8e0448f629ebf02247af4f2580de3c92827c0ff1e59134e04584d28153021405440a7810a029a1b9c6ed06e50dd637683749e2701b478944d581161352136c06d04d90b2604482c88583022416042c381120b0a162c08905893c560448f14858f0224163470f8dd21c3a2b2c6eb0ac905a6035816882df01ac0b7417180d605c203cc06900f1029604280a481470214051416d80d605b20b5c06b02d515ae375856a8acf1bac2b345638dd6158a2b4c6eb0ad10dc6376837086ef1bb41bb436f8dda0dba388c6e90e211c4e37487129e23021c78841bb810e06ea0dcc087037106fe04381be890b01bc242448780de121a7a3c6ed1e8d3d162288f449e1301b4784504d8e7e1c92825c3211fe5)) (q (ReplayFast.packedGroup 6 0x125c2518ee2a2cb16242bb8964a2c73f141e08881910216142cb8964910322042be8878a2bf0efc7e24e1f87823f126f8c06f00d601a467b85711ab9376e6f8817b0302376a6f8cdf102ee387a8abc25f0f0e0582882c3f7220940ee192829a9e330fd478c4fad8b921c927c1c06f00d601a471b8d4502f63a2a7b9c0d7018a15021ffc1f507fd3d3e17e8f5c9da707e40fd8f829c933e042114e4587d20f7252cca550afe29626f7c2271bdb0c2c12d4de78ba6158a6f2c04901ee01e26f1c01d004600a40178f0d0acd378611984889baf14a42444da78d6218443284da389de364e22584d29b131c1439a45b38b661f6a5d1c3eb1e3129362cf81a8880b080c1868404946f07e40858160931b116437349838606097a4bec31105c608d4161497583ae055a4b8c6910d1e2e7a4b6c73f0c09258e1fb81e92166043c3ed495d8d2227e24a7cba30d36302a460c5250cf6116426a45a18e7e1bc437986f50dde2c544b7897117d616845ec85e70e6e1ccc20b84190d721abc06f8bed0b861bcc3488b910c0314dc30045a18de21bcc5f586f5162a1b2c364895d07f6105c20c8411168a253c2ec85e90e62230430886cb0d921682460c97112de037c4608b44929f25c44b7873f0dde1ccc35c894e8b4342dc34284b3054616841e448c197da1a445c888c10796248e49187e292bb1bcc37786f117d625c44b7873f0e6e1cd42f585e90d76253e35780df17da1a445c8853717da16743498aa101323cec79e48c18a6e16740d08a57012e3cec46049319262253c4d881291499253e092812d140124c64e78a37024e2b5a495c06b00d20642493c06b02d6009406f4923902e168a487c5a3120720440e748fb87ca1c92479c7030e6523b63a38f4e91cb153c23846078b9e181a46fc705081645b246ac4cb09fd233e1a7813906e923161fb80a105e523062e68537012e13f245bc019207522ce045808920f91c4637f87450e21229e442808501120cdc44fc24d05e122661268376912b3b246e382cf1da52216154888522d223b2448c3ed06dd222604580870b9216f2442c745042a3ce243fc0d10186022c042915e90d3022c0428029002e21a2438c5d509f9219e34f88988553459415444b79be2379c0e38d768553160c46d42a790ce233a10ad157077e224410a82a922d623141de8865054e164c46a42a787620ef4153887711be0ec446083bd10ca021c44a84b7024a06846eb815911b521a623984fe90cf1a6c47242a9877e224448786f5125e0aa4420870b0cd624aa154c3bf1122243c154889f0fa20ef41d8886911e6217e1a1812506c512de0128017077a0ec40a642a9896a249c2cc83bd10d108561df8891042a0aa225ac3f122b50aa61de88690b0e248a10ac3bd07620854153c3f121290a9628886ab10421dda10ac8b3004a0ef400b83b1029a0b2c8ab8085004e021c45b82151262253c6c48d9302ea219c12a88870482365210ac3bd076208540128017029a22dc1548085078e06846d3842d08520a9c1528902854f21dc47d896d12ba15ec44442a58342009400b814d05960214013887f024a09544bd82411bda071c6b74215804a005c0a688b7054e0a941549157011602140448087042a0f1c45381a11b4e1a1c34487310dc217048b34215804a005c0a688b70116021403d80871262217c2e585d1129e367c6c48d932236018c0f98175110a21c44338215025612d443b887e896b12d425b8fac929f0b3c16981cb1c920a0c7224931810a021c6b582cf05a637941418de0914f229c2e3869f129d23ee0458089010e16fc2de86e10d161d04398843a916f02248b188b7038e07246f748b7a2c602140448d73038a368a453c97d116d226634e894c90ef022c04385c51bc5217e42f889910ce04b443b4899824e049447d485f90be226409488a691771bec7b94891926222448b788bb0342260c8b885c30b8a26344b1857512e945c6498889122de22ec0d089830116021c2de85bf12ea15344b185750bce26328b7c3f1077a0ec484ac085004a005c0439094912302140128017010e224445d83f1077a0ec484ad09503c5378e2a685be9217021404482f4912345bc8b881c3010a009400b8089010e0ef41d88891029a242c0928d6b1bc20b4c6f151718386021401280170112021c1de8283076222440a6890b024a35ac6f282cf1bc545be4768085011245bc47683ef010a022414182f2a2df0cdc178516d8e821cda31ac6350dcd37ce1f98df2a2d70fbc0428089134945a634c89aca2cf1a644c051658d321a744cc5163810a02240438d991c8e072c6f151618112021439189a48eab0e0c3aa870a91671a7445951558d2e1a544a6497d834225f24d2c33705e526564ca86950d1e26924cac9950d1a26626f9c24d05e9369e8aa8df30392369a3aac7551091438e37690e2a2bf150427e4fc38dea0d1c1b18fc3070545761f88438a2b7021404385cf03d1456637a834707fa3e0a8abc025019a05c2880c3ef220145560e281c71af1454e02a80a685bb1f4416e8364846f08dc11c86e6a2a343bc1fb80a4a03f1434223847f203e12fa3a4c065044e1d228a7c511088e18bc23f514d82163ee28a5c0830a1e1dba8a4c0e701e2332a8a3c5f70bf6358a8a2c13f06ed450e07c82e3014d450610383d9037144fe2948486a27b146c29e513b861e) (ReplayFast.packedGroup 6 0x15dc4b049479256332c192836b05160b84258801f002a05341e086751a4a22f46ae858313520c9c4a34d2581aa00841f482f10592348e35790b699970dac00f8015199525d6392836b01a601bc036806b003e005469188fb07e210a42188975029a3b547578e351d12370c737817306fa03ac01a8fb29a4701bc03582911c6a3a246e18ea302fe03ac01a90090eb61d94416809105960b4c0e181c71d8e0fe41e98e6e9a431cfc03784a7095a3be47808e950c09341e0378ddd052212b476c42e19bea24ac037806905c234846ad849f1a0e354a690c069092612346aa8d078e7e34063058023002a158467fc5cd08dd336603780691a8a124c6a342e180de01ac03482e119af351467688eb9a1a065c8c742e181ae0314170853c91870b5c3e248a980de01a442acd5f091a3562428c48d1a7517fe062801522fd0b963d8825a85c3460c4958df51a7e0b8441e82e50bfe17f4037806b00d221446798d131a3e354c0be8047094a1c94034806f1abe0a4469d80f100da34b417e806b19e607cc68f822706d6215445481c303be0fac66a88c320ed22a6034806f1abe0a4469d80c5003e00540a680a319aa0b5c45e485586d601b403780691a5a01ac67980d501a6007c00a88ed07d20fdc4ba814d1a060eac7fd841b1a9d21462fe80d501a601b40358069003e005424684991a5633c46888d1d1ab2089c2b8817d052234e417e8f3306d6214447683e907ee25d40a68d0107563fec20d8d4c90a30314034801511ae0b5c8bf8cd2907b01bc0348c2f091a30b2172c06f00d20a2c1728c3506db126461742e586da00540108f3319ae462c145836d01aa034c034801f002a00840aa814d21ea05cc1d590a904aa0b941f482ed0836336424684991ab10b866fa84db125634fc8c180d3002a008427384f31a9220f4799836b10aa0b8414188a911d6095417283e912ea2142475c01f002a00848c5814c90a301a48a480d501a605cc1d5841b11d63362170d183125637d469f84db09ce13cc6a4883d10aa3ccc1b580d501a6031400f801519fe34844ba88a9067e0b841fb814d01aa034c0b983ab0836214466cc06f00da01ac0348cf31a5a344c66a8d031a6a353c0e3900290a301b4034805f093234bc68b8d6119b2348c6838d5106122142454c06f00d222a2690c0d5018a007c00a83eb07d2053419f81731acd33fe41e806d00d240ea428c0830a1a2142475c06d00d601a424c8cf91a5e345c6b08d070ae20bf40f980830a1a453242ac5ff0bfa23ec475885519af0db400f80151e66332e1f883bd029923ae03780691e6610c4454cd41093234ea41ecd4909e6139c26d8df5125634fc2ff85fd2306034c037806d00d601a414588a911f621547998429086225d469b8d3b1a4e342c6758d3d19a233fc2b8850d01ca20f242ac41d064a21541f782f690ab230c034914901aa01bc035805f00420b0442a88eb1996349468f8ce91a1234840f98cd70a1a3ea2692c03f1f82024a66bc17d03e60882665c06d00d20bf417d8d2491d701a48a4806f00da01ac02f8cd51996335c6648db303e614347cb48c381aa01a401082cb0582358c66682cd199d22a6495828b0cba352427984e71bea34fc037806b00d2007c00a82911e660dac45483eb07d205340b98d67117a35746ab82d71a3e15c467448bd917a0f041d588eb11863cde37a8df19fc23de26b3c06f00da01ac034805f1a76349c6858ceb1a7a33440f98571010614340728fbb1a6e0f441e78cff1a620c0c8a648a9925635246fa8d3f1e6613cc4544d5780de01ac0348cd50ae23322454cdf5125634fc069897506d603541488021051617fc0348023002a11cc4548d571e6e0b041fc8df1027a358c6b34f3786d6007c00a83f7078205326f8c3f91aba04f42c288609aaf034c4ba88a91e6e035403480210cea355c09e83f7058235746b38d6310c2161c4754d6780de01ac0348cd51996463c6644d63859e0b5c68c4d5d92de24dc19388d69aaf0dac06a80d3003e0054010814d07f20eac178841b05921abc39a48a980de01ac0348d3b1a1633ac6688cff231e15c40e3813d1151352601180150dd611ca69fc0d7018a01bc0348d491aba37c42498499091a358c6b38d5705163a54302871d0e8e0a4449b853d12de34fc279832705ee235a74ac023002a13c42b0846e9c0f3a4c24b8e949beb460c8b1898b0b0625926eec4ad09623c0a495c92b00de01a46708ddd1bd312b47034ddd80d201bc4958ce100d6377406b80c51ee606440bf84a71c0221e42bb887321d646547ee806f1bd237d40f191931af924ae24d892aa32b035c06980c5003e1f6c0dd83eb1fba42ca8c9c1c710b524ae495806900d6336c8c78cdca3231d3441f518f82fa15c443c4ce38926338a8c1c5f3230546362478d54a3170fdc12a4851807e21428c4c01f002a054c0a78f198dda3c628c3c07f10a146161849018a307458c2ca857d12e519663e883648cab196436d8654a30335b40f98d689dcb1244772517f83be028a891d123012141c60e59070a2fb45f472781c91b5145f60e581c51b3945de2569176a2f701bc0358e2502ee37d28bcc4cb0d053eee1be83091f7545de249806f00d217ec6895175814214028b9c67505220a2c3138d391a3a45c61138f4ea2df07e48a6516d8fa20d82838c09120e204ba8b4cd4522cf))) (q (q (ReplayFast.packedGroup 6 0x8c00a846f09b613cc0488da885c301bc01180150a5a128c2398e0680bf1c34037806b00be0bb4170832903e612b471f43298e1a03540c080eb006e01bc036806b06523b0c71f8ed9020e07943ac85f50f0217cc42c883086531c3406a818101d600dc8bb853285c30bb438680eb01aa00dc037806b05c245dc42183291c6d210e17091770e1a12bc17680d501d600dc194806f00d60a4472143d183e63ffa170c05f00de0b8477342ed80be1c3406a818101d6034c062806f00da01ac00f80150386072c0e282ed1d8638fc6e78e7d03e6028c0dc82cb078a0f4442182e31d523b348048227060640421e8c01f01a606e41e2806b00de38fc0368ec31db20f440f290190eb23bc47f69141222a3b321e8c06f003e0bf418483031daa4504763432983e617d2176c4ad0e19017e06b80c500de01ac02f81f303e207dc70b8e4105da0ca42f3854085db017c0f9806b00de07dc7208c5f1e663dca02fc0d7018a150438680d5030203ac01b805f05d3401c3d2405f8be61c3406a818101d6034c037806d00d6007c10e81c30396017c6db917d1b2206e417483d107a637248118dbc85d30354386805f03960604090806b00de364462280691e660ba46e8405f838606040378069024203140358015014a13cc275805f094e32bc71d8f331df20ba60c8856f10f1017e06281c3002a028c0e2818101d600dc069806f00da01ac02f801f05d20bb41f481b91cf6394c7318e791cb6385c2229009020e24ac3ad470d81aa1c3446b48fd839623f2495c08104561d2a47ec0e50121235e034806f00d633cc0bc812110e7064443c470d81aa01a4037806b19e63514090885910e6356c0bc88250b06127c6a9888b0e1a182a447c77f0f1d1c3603580690e1a0644447488b804600542e58cfe90e70354034806f00d633cc42c8d1302ea041c09080d7018a14f426d85cd032215dc439856b09e63354440c03d01ca41c242cc57d0b06458c4c547518c5a0bf407887ff08fe00340088f4e8c0712548c645ff86fa20ba2fac17b0a673fac03944f18eb201ca049c2d7012510ce1bc8f4c877710cc847437b8ea214ca194c0d3003e1f6c1f581ba81ab035c0628023002a0ca406a837b077613c423785cb0a750eee037806906ff0dfc6a284a71dc50dfe24d848d1a850dee1948023002a0dec2e685cf0b9611bc00f801506fe05540a783bb12c225542c7897286ff01bc034837f19c2129c700437f8936123466f437b80d601a41bd819111010dee19480d501ae031429d871b0baa174400f8015231205541dd916512c2255206ac32901aa17644ba860906f617fc037806b22ca129c2568ef71c7e15842b7895486f71764304806922ca126c249856d091a25542b08d5486530354194837b06fe176403484930ada180c4d4896486ff01bc03485d900d6356c67985f50ade180c4b2437b92561764037806b093612b471f817f0ade21e41e089730c1216544b243298652126c06a888b065221647b985d901ae0314037806d00d60dec71884a7096215bc6658ec106fe3b121bdc0d511160ca442c80d7018a01bc035805f06f638d425384b101da0bf471d8e43051614f47168e2509ce00e40c381f71c7a01cc8a5875886f70354445832910b23dcc2ec80d7018a01bc1bd8ed7199612c42b78edb06ff14f446b896e86f70ca40bf82fd065203b406a820110b23e9c1bf837b096215bc43c83c1076e25cc7c788fc915303b417e876f1f721d64001807290b30ca4037894701a90ca6037806b00d2335c7b980d50bb2332c445832910b23524826485980de01a4454883d893212946a943298bb2332c0378069065230bc8264329818a035c29e85d9199601b403580690a2615b4246885912de235c41e8d390e4a1c343a389371a220ca46788d2b03e645ca46bc28b09e60bdc34c88d699971c74302497580de25d424d8de892eb01bc0348ce319c1222e06a888b12ea0b8449549a98bee34524bac71d0bb2035c062903691170354037806b00d2222c66b806f128f01ac034849b1c6e15bc0bf819710f124ae0378cd9093612b4773488b85c2035444580d7018a1cfc2a048bd894e12c477d488b8bb2035c062806f0e4a352441e86050a82126c435ccb9094632ba2ffc5d900de01ac0348d13228e33cc2b7896485c30c940378069052220941708d071ab50b8624c849b1ac90356170849b01a910c61158f5c81ab24ac6fa82e10e7e01bc06a84a7095a340477b436b86063f2206acdf50e7e01ac03480d5032e3e0c43c85831e72223a06ac2e10962129c6fa892b1a4217f439f806f00d617fc74d8e431df632ec07581f306d61c942188ef301aa179c7938efe886301ac0378e4303e605ec075806d230a3b1206ac06d00de3b1406a80d30852106c39883cf1e0a3b3c288867920b10dae035806f1c8632ec0368ec501aa031400f801506f220bc76d83ab0e4a0dac218814d07ee0cfa2ffc2e10962129c6fa892b1a4217f439f806f10d63a4c2ff82911dad17fe037806b1c7632bc0368ec1105e0de41be8eef0bfe10a439245ff80de32bc06a80d308361c94037801f002a0dac1f583e9079e05342ff88bd1d960b3c6e5486b818a035c29e84db1bea24ac1708d210bfa1cfc6a4828b09ce13cc39289751996251c1fb89a91aba1614445886b064e21824d4c023002a04f423949618b06) (ReplayFast.packedGroup 6 0x1cda7e0c3bd03312bae1a186f507012b5656a8aeb0b122b6a56ac5950b1e2b525e1cbc30b1216547e04feb9f0a0f6a5e1cbc30b1e3faa5e1cbaf0b062f0a7f7c4810ca93fae2bb8be09f930ef40cb4fc18afa2eda7ddc5230a4a3aa27d9c439050610ea7d4c5d30ad53e5e1ee83df01123e127c8c08701120f7a7c5c59b0b06282a7c3c0cb0be13e161ab8359006107ae043808503d53e0e20384389efb0c3c1614f73825e3e8410e4f718e82101c39b4f678896135255ecabd0d263e42780c5d31e013d2e2a286cf1e953d8632b86531ebf14a42404f4b9f0e15a2388c6730e213cfe1a8841107b93c561a8841107b53c163f98426957b305c34c8abc9d531cf47544c0f8ce219bc6074ab19e0a1a5434c8ab09e0b303c34e8aba9e0304f42b54eff80a203e40514ef987c20f7418c82c29de712ac25284991ded3bc637183da9dc701642384cf5875633d276dc0f122e13b662e2854d00b6015c2b447538ea61c2a76ac35107c52f6e2a38bda9d9f016c2394cf584d233d2766c58b16393b1e36986d50ca13b162b98d82905320a441f46f986861be43a64ec387f63e2a757c1070ef93aa637e87329d473a8c54c4e918de23a42054c05301513a8e1208e9b86860d824c6c45713193a6636b872499eb1c1c67a44258f3e1fe410b83e91eaa0f6c0cd83fb217e1094046832505e53a5e348868f17413a56150896505ed3a4e28c84d49d23198438547f188221c1439b455d8fe21572745c35122213a263478bdc99ff33fc39b4e8787b6081c0dd4e85a1a2432c6834e818d1a265a703ce07100539f628c854096b30fbc5ac4e7b8b2a166c50d4e7987520e5a5bfcb7f15f539be39e8dbc9cb700b400e81529ca71a3c5fd4e438d9e169a720c6e9224d38fe39f88f29c7b1d043994e378a4a0c6c71b4e3b8e06196a71bc2c9005e136271ac34320a23de2718c39b1073081408a81ba904b20e44124e2d9ed62052703c81121a13806369872499bf337c0cb4df586760bda6f6c6e921f137a68628f7d1fe918c623e86309ba3120432d4b59866e0bda5a9cb590d2a2d4a5bfc68f1ba12de65bc8b7e9bbb1a3c3468be697db2f9434a8bec9bb73dac7bc4dd18d1a304a6e7c69517a1372611a831705912de634a8b789b87032406382c9005606e26dec6fd0e6d36de08781549b6715fc4fe4da997e21a545f44d67941a1a545084a6586720bda52fca5f0d2a299257dcc170d2a304257ccaf30d1e2bea577caf915de1a345784af98d2a1a3c57c49638b9e258a6b1c0e520ed35860fb8f849abb07ec7f74d5781d64122502c2011e9525d617d8a048a5b14b44ba4973810a25ca049c03f012524ae032892a8c07127430148bd893622f2526c1fd149923562e388d49aa303a4835484d820244f2047c03d011d0ab618282ac909703c442648458a1a212a101c203108920ee033883a9a1b172468648578412215a6a4c3f521fd216e07c885a91fb00f447e4d418baa45d269fc5cd10d134f61f690fa9a770c7c8944d3781f6454241ac063106920b6071882c99db1d0467645b3841216ca421c31910851c3e39e870e9a5f08248544d278cfa3d9a692c73d1ee1348618b8f149a2b341c4944d0d836616f2683c07f01024312680c52b0636037a67fc6df07b533de19b843a99eb0d441cc47158ce61c52676c40b1b11338e0bd918499c31eb40394cdf82de41ec0cc4cd9859a1f1a66bc525063619fc35e49838456260a5d3c73f0e6d2e7602b815492e325c45d386970d2a2e725d3c971181e1a6c5d349718d1a25c2664c5cb0ac9317e6ed8ced1bb605f468649a98cda199c3388c0c92eb125c02f483992ea20e24c5c3e105be3d82412c975104a35924bac49b1bb916ce08e85b292e701a407b8f3e92df089c184825892cb03dc85749618412055a4aac6150061251e2248f24926f18ec6eb4543846a150a475c61709921a0a445c037223921ce15c82ee90c31d0421c485b85c6015405145f58af616042c38bc285c3013c03c40d78c1a19848c8870a81ab18bc6f6401581aa005417085f5093601ac03481210926123424c8cf519e233e406b8291199233ac7b9888b10b633dc2b6886112e61d0c302486180d601a42cd887290b701ac0348c1b02423ccc0c88ce70516060c0e58ce910b60b5c1fb886091af17540f648798ba215a242cc7af04b5215e2da81ba90870f3c7af477d83e603c47dc474986f24422386c07d010636e22fac0d5002a05e42b8812100d601a443945338e7e182a22fc78502b90b86034806b05c233b4475801481af035c0628fdc86530804176c57302b90b8624d801483cb139c79380d3a1d611ba02fc05f094612a4781405f9dee12bc77d4023895232ba00ac70d00de017c74580151d1212c41488e9a802b0354037806b00be3894083806d1d0a3a2c090870d22f6034c00f81e505fa1d647f68781214a3a4401181c3002a36a48be914103723a1c1e29116802b0354386805f00de3a2c01181c3024245ec0368e8503ca1d843a7875b0f560bf40768037018a005405180a505960cb41708e9b095e12a474c84f31d250b86036806f1d0a0b841458e8085c30b2c113900e804701bc0358e25020e04848bd806d1d0a07943ac875b0efa1d940768037025e15641708e9900463a4c254846308be3a6c0488da905163a043a4808310ae13ac74b402380de)) (q (ReplayFast.packedGroup 6 0x173c0dd51c38e460bca6d2c0492385215e15c83df07b61b8c08d88570d11072692a81c91b49495e2e98568a1230e94848525583963692929c1cb038a365a735c08100fe39aa928c67f0585493e2b8916ea49b1af42958736a4970c6c16452498a36121a3abcf0b07fa1d5a923c7411f061cda922c5d10ad5490e1d484349c97102c21a4da59b4a07146cd41c98392392a10fc21f0f971e9c3e54ceb830e05f46754ce9830e05f46745241805211c291fc10b02b948f68bd814ca4770fc40f450a1846e0b02174c20707b24282111c2e90445364e2918d92a473172c3025237846e3d8a805d00b065548d628c853c9c2b07d470a5233818e036c29e4f678a323d9a918c74723b5489e00c922687970d1c1e5522f841206e2916c20d02dd48ae040807f1b3148a63c687a28f7708a416687ba90b30c0c42c47b99aea35bc3dc8d72a44f00b4238444d805e00b41ad844ca04b07cc812815aa44b05d46bb52238a3a14f2910c4e70a79487e3a1860aa0cf03cc833521d8096054a90dc00d00223d72495c5170d5921664958858a433132c85d52178b86179c2dd5215821a05b27b6c20b02dd07367b681cca4273fd453c5211a41a2a44547866b1519483e02d8254a41b1974387520ba32200c40988370a4130f9c1ba5207874e0fb4902c741081610e22dfc6e10b7616fc22c9002a407148c26952018bba069c3c6881ca3ff150426284fea0db0a8c83651fb87da47ea268c4d10b7147f61d18f88a3f70e8c84850bf868e42fc1fe87971fc60f2a8fcc05b0fd943ce27590f2a01f17648078422802711140238012a05b03fc034820f205947de08481f1034d08e616282c104721a0a6abc5f703ee355a8fac11510ad417e100905ea3e703ec28c84eb014a007426951f18e8247be1f891ed8dd642727fdc3fb1ff547ae30890c89ff306847fc51e9825a3de27b2c5c91ec9479e1a283caa3cb124477e4d178ba2158a0bbc17702ea345a3a6c3450e99478e2e28724a3c30d1c1fe8380a3bf029417b50c787d2431a8eed0c905723bc28b7c17522dd3a5e3a08e96a2eb02848ba517d87ea45f2893c5c9224d43562e990d48c0f1d1c3034e378cfe38da4b9c20f12e521ce1f488728127039c049408f81ca023a6dec73d1b7906c62e481b0a34b0f9c8d250b58e021d0c1d74fc782f23f1a152c08305491f3603187cc9da707c47694f9983ea42d2155c2ab1f3145be0f9919e9e0b1ecc3af8073000a096a16ec07f22dd0b6e16d82dd1e090cce19d833301bd476e2e5860aa3b3184c2404dbd8dfa1ccc1908dbca3af0fdc87d50fd87e643f235dc7030d761cd28eac54b0342168a79cc73f1e71474e1f9872488df016423751d18e6218228e7c1cd1eda3d5a8e6cb2b0d2a2c8a3fac7f50e15130e26185b8a1ef1cfc87b4f83881e103406f4e9787ca3e0a5d4ce97182e1a5c5d44df5812a37d28e5c6851a42196a85ec08721794726043808b0b7d471e1cd82710741471636e86df023d470e07b80a6a3831b8c36d839aa37f098411d51bd8f1a1d6a325c64b0dcd46ee1f890b2a37301dc08151b78ba607ac09e9094a25707b40f4810f225546d602c8152a3670d543ed51b1827a18140f185b30ac946be2cc8b84a293163c8a44ea59d4a371c1698ec8a35b021c04483e0a3571c740f647ed81161fb21eec20f07b945461fe83ca836306c48a851a9861e0c5434251a7861e0b026a8c0411aa146961a58370a347081408a8168a343081c3ed47ed889600c2354c6a90fde1fb28cfc10702b9467622b84d2a3370e741cc820b02d51f4e3e98360a1f315cc8b74bdba1f22f6c5dc41ad835a16ea8ccc70723161b9a8cbc44923213e2e2ca8f8aa32b0e748c9c1190dcd351624a84af1a8904d609a8030a3230d341a78030a3170d4c8c5500580aa40128c7caad0b122a628c6c20d032d462e1aa8030a313147429d48a980ca22a28c1c8cf06ea0d3401849eb82920dda4f4c9e913d545fe2e98f0d006204dc2b24871814221c28bec13b06ed45ee08881130dcd45de1aa8398a2eb175427f51738b9216e28b2c22b1ab9458e04a81e892c7037c04a8962a2a315542dd514d8a96169a4f8cfed0f4127ae4f88b6893d327a42bc89e90b2627aa570c58315c1451e2c38a0693d32d842c389e8a253451c2c891288983130479e49f196e215ec4f844c19e7613047a149fd8b1e166c4fe49bb937615e42c989bc93772a4c2c389ba9767163c2c18bb2a293160c5b04bad8b1e160c5d65147976e161450451298aee284a57ac6610cd62bd2893c1b30b7d44762248484a22f0a7c02682988cc7198c60a50e38e8e438a351d08f06dd18c63518630a22b2afc1208afca1ff0fac20a81ab07b943ee2e78e40a1f315242a58bb6a19714dc29a80dea15f1a6c56649558c262552854c1b307b942962348568942f1a3c50b508f849609440184abb8d3a1a543478abaa0f703d436283010f89282e2c985791415404680887cea0d71cf46de906b0be1027604e88d68e230d0c0948362877f0efc3885077805640ea558cab10d1a1a4c3478ab2875f0ebc389507186363492835c73d1a4a14ac6de50598a4617c2828c525131a1362824c455091140ee0f381e900a2054a81bc52b0be1408e38187349a930edc6a450119ede168a38bc745076a1c5a807c3fb1cdd401e1388656a007148c26a4ffb8bb2) (ReplayFast.packedGroup 6 0x126c6634e2b9ada07c48858d6a9c1703546be4e05852a35da6ecc18b1aed1b064c886c10d8636046ba83131065110e31784430a2a11fa122c229059a09147fb8639a1be479a10fc7c7083e07d410f46358c7218d24e1c3f7012a07b24dcc9b913861a7c4fb49b98d3a1a6c4dc4bbb8b2616645dd44b7839212da0c2c17f030a061c6ec4d8f81d63f9a276c3e91ea90eee27683ba9b17362c16982cd1b1d362e6c582cf1c552a4634d8a90835b17240d644e5a26a381226ec4dd1c1613846c044dd89ca13746bf4c89998a32ec3178c88997b015437590ec991701640aa4c85990a18ac3168cbc990b322c3148c8482c7058c08f52b580aa49ea8c4ceaf092a12bc6174f559eaa081c1ed44f581f613d48c452b3823606e26c9d08f06e5356624b848b1ab1346e27685ab1b2507ae0a481ea934309a414f41eb87ea174c0f54991a12a346c4d089990cca26424d0c9a11a3537ce04280891be52686330866b13414ac62e892af8116021427e520d8dc21a22453c83b114d425645989949a374834958405f8cba127402f4cd187ee4252667d2af134933366678d1b199a0b346684d1b859e0b4c68d52b1933a1a544d652af880e0cdc44252ad819e0334442841aa55735bc3108d7a9dab022404384111da94aa604580890d114a9e0e3821ca1d31c1c87449a5810a0224953888507de2692953c089010e3462861c3ef218543a613486570dc60e62698c089010e0fa41ef42158112021c1d482151a330f941ef483b8112021c1f390e88ffb20ec3fe8a4c999f333c68c82d71a614986381861124c14a96878909709f90d6e017802d06b54a8e126917ca45f0fb446750bb805a154c85d922f0b7149d61f482e306260f8410380de8f5b0fdc3d64f9787d23e5c15a8fea9f2f00c40db8f96a4e70ae41f4887305ea03e4052523587e6093417751ad8e3e1c643054ffd8daa1b4c374867504f6196a757cc351d5e3302416cffd1059048e24b84a30245463e2628682a2db1b643908089010a46b417988849fc3196c33a4fcd8cc228aa091c12319753abe24b8cba95eb2bd4576866515e1359e413916d0d9a1892670c0ef01da3272636c5230a561a0a4a9c6f51fc23a6a3d6c3330875010e02189530f5a04a46b34c1d8d2a2832549ca290d2a28ba525c4eb01f648d23d6c6e90dda1eb493a8af28f5b1bb42c987ad139d254e3758bb10d2a2ed23d6c6ed08c31a544e84123996a016c93d4043a4e61eb403a804324f61bac239844b0246110437484610cea0a3414082930c4e31d46408c971946329411382fd0a1a096c7e6847e88c349cc3d68075008649ec3758473089632a4091c173052a0a3c13e818b197632fc64f8c6f19123184041850d05fa3aba021c7ad24e61c7c38c8043052a0a3c13e8289031632d464f8c6f191231fc630848d093e0bf4113916f197633043c4904f1f3e181412d862720e5010e9398ca90dd21eb433a828d05020a4c63a86271942010c39086eb0dda156c5d8895715a6254c2328461047e09046408c9717062a4c17e82f70142096c52587af02461d2a445c4a7095a32ca3d6cc1d19c231b40b992730dd2463c2538cb50cea190431d828b0522189c6418cb718f232646f787ad1115463e60e8c6d231d4a7e113929985fa096a8c7d18f117931b694c92970dd611b427984db08ba05cc24d8947253e31b4622875b25431d9447e52978e3e1c6437486eb0c162f0a670cc1d253205cc939929719c14a7e3758073095a126c0718cb9195e4a6c6224ce18dd232a4650867519c24a7624d8ca299c3189c93d863b0c82015402d8cab1902310463a8def01c6338294bc4a7183b4a7494b8c29185a156c61086e924e630d433a862725321c8437583ab04fe0a446118c2700ca0bf4113825b0f5e1d948c7849f1866307460c82f705ae024c2328a94983b146c07d853d09d630c404184450e96041c0848c1b2216307294bd29d18421ba49398c350cea189c375846d09b630a413f82911846309c17e822704b61ebc3b280931832015494b529da4e630d41458c28a53713cc23652998dd600cc01b803d008a30b460c929788da3f542798c2f092630ca94ad29125272e5c34b8c02a5231a6c34a8b98a51f13cc85c528d8dd21bb4579812d14c54a2e5e0869517754a2634a8bdca50f1a5434b8b8ea50b1c7c38c820f0c09463e8c78caf1942126c14a8c2ca31f12342538ca3052a30ba3fac6f50fe92b5637686e90dd62b548c7824125072f2c2c48c04a4ff163c93f52818d1e2f4a93fc595177549f60278fd4a4f71bac7ea52798dd21bac5e5866d17a92ef63328a2694072ef42cc8a02943b162c2c98a1c9477294c0948a3aa4ef162c2c98a1e979f2f2c5ea865f179d303634a8c0c978b19943358bc4979b2f243308bcca4eb1a5457e52738dd236a42c786eb176219ac5da52718b262832937c71f0dae03448e485f0a4db1844342526b9d7a38e41be8ee0a4d318443578684a13b1bac1fb909c88af115c2d884d8a4cf45ec01852658dd646561cc839d041646540b552638e820fbc20590c292c342ec4b085b8a4c31abc328525f8ce61c3a831c01b20c549760769008a4b71abc6764d0d899634321eec20907b9199e38186af0ca518c63338630a4b30184031806719e53ed620f82ff1f69402e8059008a3c71bac8f14f73820e07cc7b952558b86)))) (q (q (q (ReplayFast.packedGroup 6 0x1f3429790168d4b02d46c1820d05bb35a40be8d6c816b4094663815f1b023c143528d7d004235c40f780db018e142416e8173009a01e46b7801d009e12246bd8627094202d48b892cc85bb057c6c09025198e35b42fc85091e0a00846b8806503de0b746b4820b040a35e46b5830900fe03043d38fef04410b760af8d810a121a946be80db05ba081c6bc8f2b0c4e121a16ed025198e00846b882dd05fa4b2216ecd6b02be36042848f0505b940960af92d6a02f40947f7c41f25913cae0108d7102be360478280b503de0c2481940b582be360478280211ae201fc05a8d6b040a081c1048d691af2360c2b7800e9e0b03cc6b64cd799ae35fa69dc29524491a96979815f82be35d435292c7198d25be2b88d6882bf1a9466380211ae2036c0638541246617cc2e68d3b02be3c146bc8d770512062c6b78d6906fa25ba782c20f12d9057e0b98d6d01e200846b882fd03de036c06387b30f4e088420f8d771af2062c1078d691b0615bc0af4d3b81b6031c2a092330b9a00846b882fd1a7636143528cc701b21dd403c804d2556006c00e80331ade089c782825b0f5e1eac12382cb059a35cc16184ff0cfe361c7f786c318153c16313862d1e5635f269dc6a51c0a331a352c0211ae201940f784b11b0a1a946bc8207041e34ec6b68d6b1b0603ac03f90171afa3c146bb8291128e35d46bd82fd00763e52782c5170a1e361c7828d7ea02f1a946bc82071ad601fc6b680eb041e360c1058d69223634ec2588d85004235c40f785130ae60ca44548f491aea1d7c80492fa8d4b12c46c286a5202d3c1622889368d4b4b8c9288d691ada03ac1068d8303de107c82292e324a235a46b680eb040a35ac03f820d1b0600846b8830900ca07bc3d087a70ede3c1428986270d4a35f23e3c7c70d32212a928d2e3004235c41be8309096236146b680eb0bfe424c92852fb850e35ba928cd6f050e35d2843c0eb1ad934ee105913099c708dc164481f859213641e290868fd7338c6b646a58a1e43c46bf4021a60a4b8c981802105db03c46b64021a61207bc06c8d7704fa09fc1388cc71b0a35bc03092fb103e1d846c1874f004235e417f914b1afe35b420f8cd90f8e3b146b982cb1b0e08d49284021a6121e043f581ef0416081c1768d69223635f4352815d1b0e008469d42ed83de082c103820f1ad2446c1768d82a6131d6497d93049d8b0c0476252fb8962361413d82751aea49746b747eba56e35bc9819157198e00e41bc80ed00e61d643c092fb1aee09fc1c687eb1b094bee10582071ada4bec6b45307a05a35e2966d2cd1b09207e106820f0fd735a43f58d6c9003207c400530184fe35c2352d3011ada1a940bd9305a2ae331a980d157198e4c040bd8d6ca6034c046b653039e9e35d2980c7eb25ff44d46c246a5a2ae083c6c18517040e35ac66380eb0d4a0b723f5cf4f0fd54bee1cf8d6a8fd74bec6c38cc71af207bc6ba82ff25fa0de43f552fd998e35e420f82ff01d64adc6b7900b059a35cc789849d1af94bee66380eb1af23d3c6ba86c310961f2495b8fe925f340246b74f4f84ee35da3f5c0eb083e1fac2014ec58d860cba352ccc7015e0c341808d791aea082c103820f1ada35a488d8d8302f609bc6b7803900e61d643c0856f10610b762b782dc84bf01bc4c880df223e0c741898d731ae235d4040822b04be03b43528f4e88af1a1422b4021804e008497c864d25e23b146be52f9805e375c2b88d7ca5ef082c0b852f585fe0c346ba8d870202147c80d52c5850212546c2515784fa35da80bcd751ecf0a446bb425f932218b43158d7d202e361a007c1ff00c60df47b387731fca1ec4007825e9ecf002400591569eb31b1407a82f9063a0c646b88d731ece35bc1b58f59258928de17c8311062635c46bc822b06fa097c3c38a36a5e319346be92f1198e03fc979c4931b014bc63268d7d0c7a4bbe24e8d84a5db15cc975c7311b05464e08b9192a5d3125c6c052e79afe43c46be52e582e605ec0b48d68a01b0bec166900b201a3fda971c1871ad9091633b82c882bf01a43d787b31fae1eac7a4815f02ba0df4001810b223635dc6bc80870512081c88f8d6f01be35cc18982451ae94b869618d6ea5bf01a407e80dea5bb0f140e181b8a5b707d417f876ea0430bf41818d75204235ca6ecd2db1bb2360296dc5070a0a35f496ccf451afd4b5e2568d809bb330e46ec8cc703320e441c3849b1afa115479252d588a23c92969c20d02d54b467028d84a59f0b346b94ec5a0fe3b123f7c5130fde360a966c2931ae94b2e2b68d82a59335d4963c28f1aed4b16166832ca57b0e346bb416782ce0e6a816c3891aed0b7e065831905be0cfa218c081086113c68848d6a84bb09747a68fb1000213c27b3c49725892e962738f668fdf14342838d7f1b02022c81646a58c560dac3db87ef0d4a19dc33c8d7f257a2e92352c6c30c560bf435242c58d8618ac17e8843010201fc0058d731ad63d6c12d83d906320b2c3db82c50fde19dc353484385fa01947ae877722e21f14112822b104235bc1658d730d4e210c8838f630cee0f5477c52c5998e4b0e1448d76a57b4af4960cd6b257f07c46b652bd8b6a4aee6c181f71ad940666b4913120314ae61f588d6a56f09c46bb513584fe35da794c20b21da05a400c8493093636047948cc6a1db35dc7f3c18b1eab) (ReplayFast.packedGroup 6 0x91406f80e1040635e43228d7100ca04546b58119022e0c2c0168c390912189c38186e70c6e361436092bf054914c603f8f4d06f23ca225fc025003e008412280df01c2080c6bc86451ae2019408a8d6b00fe046408b830b020a00b40158c390e5e1cc43738d8303fa0ab46bf850f0b3e03043bc8791101229341e284bf059235cc21886270d7912fe33b861122350ab633d9074848b19146b884bf048a35cc2818065022a35ac03f830b0a6235f429385210a52360c6bf8d8703fa167c33c877910120ab2298d2f3097e09146b985030196080c6bc86451ae204546b5830b004a146c825851d1afa361c6c1862f03fa10c225fc645086612fc8438cc6897f361c6b680f11aea3c146c0851b050a00346b74245840635e41228d77071638aa122c2450a4214643524245822a35ac03f830b0a0619146b8806501821e443bc8809048a032c1018d79020a00640158d7f097e0b241e28a4d1b06149c28e8d7d1b02125c6638f2902ca01e225fcd7f1b0e140c03f830b00ca1de44048777104219dc156859f1b06149c28e8d7d1b0218bc22386a70a6212ea156c503005a006425f84bd088a136c2388d7a848b140c082802b0a5214ac2928d7d1b0635fc2cf8a4d088e0912101c6451ae2019408a8d6b00fe045c185810500560fec0fd820308661ecc3c882ad0a0614a429585250ef235f46c18d7f1012167c5268447078e200425f42ad8f661e441018433022a35ac1fd86451ae2046408b802b18720ab431386431afa1f0433e8d728f8307ec1858105005a08ac1e3843106d606a428687af0b3a35fc7eb84d90cee0ac233ec6af13150ab60168203208a10cc08a8d6b00fe0c2c0fd86451ae2019408b811912561ddc3e083fb005619f44c58d7304560ab43498d5c8cfb019461c86770e5a1b9c33e8fe6a08b080c21981151ad601fc18581fb0c8a35c4032802d022e0464495877910121ecc3c883fb020a00ac6c190451afe167c52683c71ae6262c33b911b897e111c6eb50459ad6411483ac4d909aa171c2dd504580ca19dc33f8fe7a2ca35ca495c92b1b06144c6ebcdd71af924ae61c8dd71afa41142868d7e8f6700b408b8119040604546b581fb00fe0c2c3228d7100ca10cc06085031fce360c3d983fb005630e44958d7d0a1a35fc822862706d635cc33f898aa08b1af4819c67b0e5a1b9a495cc3912553f9e61c85131afa24ae3218dd68867007c012802101c23c1406f851f1b01080e08a8d6b0c8a35c400f80250042361c21980e11e0a037c6c0851b0a3a14646be8d831afe167c2b68202900319dc4c58d728407453c40082028867361c82281151ad601fc18581fb0c8a35c4032911b0eee208401684331b0624ac31784851af924ae185892b0cee40ca219d11b005a41d46be8d7708663f9c91644338c8a35c431781151ad601fc18581fb0865446e28a851125cd41163819044a06704546b581fb07f619146b88117061600ac81950458c4e361c08a8d6b03f60fec3228d710232045c185802b18721b9c3089033931635cc2189025805a391628585151b023c946be498b859239141614645a57a19123cad2c5092e331a322c119022e00ac61c826d0c8a35f4323c6470c9e1b9a322c119022e00ac13681151ad60c2c4c59157198e1e5432281fd1b061474974479581da35d413d92ee848b12fc1e282448c8b30e41e79157198e361c28a806700fe19143ca498b803e009401080df1316331c96280ff1b01262e012801f0042037c0708c390232045c015826d079e361c28a8067022a35ac03f830b0c8a4afc3cacf95093a00e4325cd8504ea35ba322c02102e605ba185c02505f2007c01086450c96361c015830b131609b435880df0c7a36143ca8d7d092a360407f9021893a331a4c5c30b1e9e35d417f93068f2b0c2c3ca864b1b0d1e5601687948c97192c18547958c9a375a322c30b0c8a361c325c30126051916322851f0a521a92322c30b05f2007c012802101be4bc435e43cf8c8a192a185c0af05f204140168019003e00940108d7106160c2417e83031b0e35e46ba8d73202e360481092df1ada331c81983c51f0a0f641e78d6b0f2a262c6b787310d7a360c81281190aaa35a426c817b1afe40248de8a4ca04b30e432190248f2b35c41848d790616361c9758d71060635cc1858d870cfe35fc33b83091af240cc1ec8d6b078a02fc082802d0b3e29343ca8809097e111c7af8d7ca06735c417e8d750042009417c902125be331c00f90171b020c0c6b9830b1b0e00b401582c90d5e375c812c4971af940866b8830b1b0e14946bf852b1b06007c80b8d81060635cc1848d79017e02ec17c810500561ad416483c507b235ac2cf8a4d0f2a208c2ef85f91ad9405e1858d870042147c8104fef8e5e19f43734fe98e661b6c3414f2b83e635b23f4cd6d03e60de407080c31aea0084038817b020635dc1c48d7925ea107c20187e91fd209c497c452f8c5a0a546c2400d9ae2089c6be80d50f6e1ec4402800d0a5e4b2a352cd81092635f2006c515061618bc032847f001a1a942978d828d4b35b40fb877301e235d414986a493070c547f9452f8a5e35f470286a589323612297d2d120de11242528d7a82bf1cc46bc40b59f3e260a010c1ef004235c40af8d811e0a40946638d6d016a360c106820f041235a46bc8d6b22360c241be807f0d4a)) (q (ReplayFast.packedGroup 6 0xb401580d50c5e361c0d48081010635cc6bf831b048b149433f82c9036e13620d4c0c11ad20c2c10082031afa15cc08291311f7103563ff921b08fd004606a80111b0e09646b880c11ad207e403f82031afa0c2c082801f004a008418a84330352037c96f8101198e35b46c0817b0a0e43e43e686431b0506a60088d87040606a46be40d58022361c1018d7d01aa06a628f92f281ab35d417680c11ad207e4185807f00c609143bc88230ee23f5c12c8d71035235dc1be8d7906f203540088d870e62360c12f8d7304b235c411582031afa03046b485730022361c0fc830b005a008461c872b0bc617842ce859f1afe1364269867705620f1420d84291ada1c942fc84e91b01097e1018d7d018235a40088d871aea06a412c8d7106fa35e43988d830ae60bb40fc830b00fe018c1228779104600b42f1859d0b3e35fc33f84d8848b03046b482591ae206a41be8d790022361c1018d7d0a264baa0d4cd7501aa09646b882031afa03046b481a91af209143f78cc7105e35b2122cd75035235e417680111b0e03046b481f900fe080c6be830b020a4bb47f241a981aa0bb412c8d7104be080c6be80c11ad2007c01280210a06141c06f8d8101fe331c2ff8d6c81ab0bb40088d8704b235c40608d6903f2080c6be830b020a00b406e8321063635e46b9837d078e091412f81a90a1a16746bf86b709b1004612c8d71018235a40fc82031afa0c2c3178515002203546ba82ed09e20df43258d7881ab00441018d7d04b235c431780c11ad20c3c6b98571146d00461018d7d04b235c431780c11ad2041400f802500420cbc00880e11e0a0bb417280df1b0235d41be851d0a3235e46bb8d831afe10b482b87fc8023080c6be851504b235c431780c11ad207e403f806306161ddc3bc8f9f100a13c42988d75054a03546638011000a11fc0ac8f948a6303046b482591ae235dc1018d7d0a2a07e4185807f00c61ddc7cf862f050637bc6b744f1840635f428a80c11ad207e4185807f04b235c43178f4c865f080c6be851504b235c431780c11ad207e403f830b06f23d34172c2031afa03046b48105003e009401080e11e0a037c6c0851d0a32360c5028d7e85bf080c3ca8d7c84b3096497f425f840635f40608d6900fe07e4082830b0ae23f9212cc2031afa35dc13e9020840703046b48063061630e412f86270a62080c6b8864d0c82361c6c282591ad601fc0fc82df0eee20847a78d750d861aaa16fc25f040635c4133801f004a00840708f0501be146c6c04259823604743234203818235a4795802d004a03046b4825906fa35e4185825f0c4e14c43258379004235dc1018d75085a20cc6c08f05086235cc8848d6b00fe3d741138d6f05be1202101c02d1ebe0c2c176853104be189c2188d73018235a412c837d1af20de46c3820310860b9403f841d09e1080e6c3802d0d8a080a172c2ed10860cbc00582e50f91192e18983191aea35cc17684308c8b455c6b8464386fa057a298c02d0a06120225fcd79223e35ca162c0c11ad2007c01280210589097e016825f09110b1684081011af2406c1be8d7084bf03046b4830b020a140c29385210a36360c6bf8d810402020c782825f05ba3ee212fc0c11ad2149c2b78d8284b303046b4830b020a096428185270a42146c6c18d7f1b0208040418f050ade3f9212cc02d090109163c787b1045604661be8258818300b41228d870232375c06082451b0e0c7c6b8825f063635cc115830b062a35d412d862d1b0a0c846bc8d77022a35ac1e382ed051635bc29887ba84bf03041228d87063e35c403281151ad60c846bc831b1ae60f1c11583151aea0bb412f80dd00fe0c2c082802d0f5e1ec47eb878d0ee60ac40d4850d0cee0b1208cc0c1048a361c18f8d71063635cc11583151aea0bb41908d7901ba04546b58119022e0c2c61c86270c8635f43e0879304b5091606082451aea0c3c1888d731ae212fc3d786450c4e0daa322c4bf0f5e03041228d75062235c41878d730456382c06080dd005a122225fc1151ad603041228d75062635e41878d73078e0c446b8822b04be03741858105005a3f5c3c682b1035219dc33c82c58b3a13646bf4245858a35f41228d7101820374016826709110b161228d71058a331c03081151ad6030418e8d79062e35cc1e382ed04be01fc18585150eee1d3c25f8531883e35b225fc2ed0f763b1432542c5822a35ac06082451ae20c746bc83171ae60f1c6bc8d6d083e0bb43dd82731add0a96176862f22e24b82122c02d1c8a095c03282ed04be030406e81151ad601fc08c8117061600b461c87770e9e3e7c1228d79054a331c6b6884b0d8636141468d6f09060032152c0c101ba00b4240849b1af9091617680dd01920c641628d731b0a08ac70280d5198e09146be425f822a4b02122c0211872097c2418d84818335b425f8d87204a0302101cf251b01030608a8d6b03e2080c1528d7f097e361c012801f0042091406f80e10c8a35c4032807f06160414016802b01821ddc3c8882108621ab46b98677103d080e1018d7d054a35fc31390f0840712fc6c38025003e008412280df01c2080c6bc86451ae204546b5830b0c5e145429842a5897e361c012801f0042091406f80e1040635e43228d71022a35ac1858511054a35f431785319ada07c429842a5897e361c012801f0042) (ReplayFast.packedGroup 6 0x331c00f84a31af5007e1528d7d08920a946be848100ca360400f82a51afa09140368d7105da14a42908d871afe1b1404184850c4e062c4218d7880cb007c1528d7d00de09140368d7105fa003466382ed0042146c05e80651322037c18d8d7302b210c431384a90235056605e82a51afa01bc28d802100ca264406f832102c102f61528d7d017a189c92440bd858a35fc6c382a51afa146c010806f02b2058488f8d730cf201b46b8822b003e091417e800f06d61ebc7eb880705620f1429e84db097a16740d180bc82b30b146bf8083054a35f428d801f00de09140368d7105fa0bb401081590862062c25f4159801a331c31381588317007c122806d1ae20bf40068cc705da018400780211eba3d34002837906fa3e540c58d6882c305846bc42c5854a057e7a28d7c803f0a946be801f1b0e144496c401f85a2360c122806d1ae20bf4176800d198e0b140af8d79054a35f4037801f20fd0b46122806d1ae20bf4176800d198e0b140af8d79054a35f403780210a12145c2878d811b0e35fc1908fbc858b003c010816b1bb205c2155c5192441080e24e806480db44d403682031b0101b603683171ae60c7c6c3824505da003466391351b0a1b0c95b8d6f213e19dc33c8d7f174a12a46bd406d80da0a946be406d8532360403680210a36037c01489911b0a190484b42a5801a3d5214cc00d198e44d412fc4af1b0909166ba80c1848a030212cd2e51ad9091600684b1198d062e0b98168801b4b249618e051b0a062c6c3899100d209146c080ff0042003428d80df1ade19147028d850d860be41768d6d0c56089c12d8f5b0f620b343e48d7310960c646bc418b9c0a36144c88069048a360407f8021001a146c06f82ed064a35b4007831f06360c846b88d731af2107c9618d6f05321ee43dd82ab06f20df46b4818b02d1080610081b8801b09146c080ff1c0a36144c88d6d00d200846be8259001a361c28f80df063e0c6c1908d711ae635e41b587b10f923364970400da58635bc8ab800c84b303fc7028d85132201a4010862d0c5235c46c3831f1fe50916702820389563612100c3c507fd06a61d5843482c307d46b6415f9ad207fc80c41598936129c6be811b9e6235ea05ac63b0ce901966bb8d85260236140608d751aee35b4176802100ca0bf414a828b198e35bc1138187212640241bc87590ec23fb47d8874f04b6046c3e386271af21cc48068d831ae602d466b411b86420c6c6bc82d11ae50356224893681833d9c6c240bf8a7a17342a040bd8fb635aa05ac1f7229502c60808982802335b4663817b0022057c05880bd00da02b68c28d708023007c0108011062a40ba00fc00f004e005c014808b132235fc6c2850d1afa18ec6f040119ada331c6ba80110a06008406f801f1ae21cc43f48d79083e331c0bd80b1017e4bf495b8d851ade18f48058f09259d007e2ff815e80230c7c1908d710bfe35e2007cc39005a080c6be80111ad6046c08e800f0a061454289850d1b0e360c6bf85b520661362007c0111ad603046b4830b020a007c01280210352360c12f800f015a361c122852b01be02d46c0903901fe35b46ba8cc702f61df205ac00f0352360c0568d87048a080412f81591ae2080c6be80c11ad20c2c0828d6d03e6125c06a8fb9198e14bc91240ad840635f40ac8d710c5e06a46c1800f0402097c0608d6906163cac06a400f84be05646b882031afa03046b4830b04b202b41528d870c5e003c6bc8313063235d46b98f5906d636043db8805229e110c6bf8f271af502b606e825f02b235c40d48d83040635f40608d69020a02b478282ed1b0235d41628315061e05846c38d730f1218bc05a42a584be05646b880c11ad20c2c0828321063635e46b981ff06fa40a212cc25f02b235c40d48d83002235ac0608d69061604142da8d7f010609641528d87064235e40ff9014854b09640088d6b0352360c2da8d7f0b3a097c0ac8d71040635f40608d69061618bc007901f1af219e418c8d7284b3037412f81a91b0603046b48105015a3c141768d811aea0b1418a830f02c2361c6b98783100e0a920acc1a91b06096418b8d73063e361c040830b062235d417680c11ad2018c18e8d7903fe1de440482a50ede1e843bb87b50ee61e1406e8105004235b420f81591f7220c4912827d198d05660ff85f10be608840ac8402854b00446b582031afa16742da88451afd096616f825884bf080c6be80c112dd09660d48d830402080c6be80c11ad2007c01280211b0214746b680df03e603fc663817b0ae206a46c180111ad6080c6be80c11ad20c2c0828fb9010612446bf8d7b0b6a3c9a100c01f004a00840708f0501be14746c041a9835209646b841a99ada06a46ba82031afa0a946c3862f018235a41858d77040203ac12f4201840215cc06a42a5835235d418a8245054a35b2122c0111ad600b40158081010635cc1228d7e854b06a46ba8315086603046b48201040635f42b9830b020a3ee40bd922504bf0a3c66341a9818235a410082031afa15cc185810505da06a46638d6d0ea236141528d8704be34ec7dc425f805602040418d731afe097c33f924a854b0bb40608d690402080c6be8573061618bc06a425f802235ac1018d7d018235a408283c507b235e41be905f1f460ffa0d4c2ed018235a410082031afa15cc0088d6b0616))) (q (q (ReplayFast.packedGroup 6 0x17448524831876e4a8a410c3a924c5199e3088666903f033493748058a3243ca400c1c523ed18062e686008a131cfc28447ff8b8a436a3fec07d2455070610281c08fdf03ec94747eb8b9615aa3f4c1071f8d1f9e285907a8dff1bfc6e840d78de2035a3e6c5cf23611f1e32291288c031d1c30047c19e8a251c27e42458b6a09123ddc0e5254d1ee60fc923e8f6f015422584ef08e11ed607388c2885f081c88f442b885610bc39247b382fa35823cac7950936124c2468d548f2b1e54253849f1ab51e5677b84ad1aa51e4e8b48ee6873f1b6c371839e8bff1d142ff4791877a3a5a3bec3a910c11de6117924a84d709ac11d476187823ce23aec347117508063a385cf07e2440c10047518b9a41323a4c7051e7e0d442088e308da3173c30546c184d239e235cc5cf0c091ab62e690d88983026426046ab88da11cc02a8f3c8d4f147c2a046a58f5e1ec43b287c901261a5c7e8467d94821a5452146638bda1ad471e464b8c22185416446458b0627f2278c4f11b163632321c2bf04750f1e75583c71d6118b614b862b863a09b230dc22b10b117fe1f683b506de1b7c38945f583420f2a1c0cf810701178e30e88368bc3056437092188bbb0cf421f45af83e608721e8c17b07a114c60c1905c8a5f0b1430d8f690036053228ac60d0dee1b42289c54d099625842b445098e0617a435c873280df01bc8cb4507837206fc10485b8801f144400744f1811a362c71482d71c6513a622a8480897f006c015814e897b0c74842447f805e11ca221c74711f510ce28c84d28863143c2fb85dc8853060c8338fa120b9100e0f4805103cd10061db85cb02861594372854f0aa2364a1ffc10f03750e9e02880a4873f115424243918d120bd42928da2870f26a41c3866f0cd2302a1c3c9a9182626a433142c7805e0b04163831b11d50cbe1ec85b2863f0ae41f482f4862f0ea41cd431188d621e2185c3ed21c90bb61a483a7027e0dca172c69517e50b7e7708ec9078e39d216ec3f3049a4242168c2f105ee1c8c1f48e3709f90b16016801d02990ac61588127025228e2158ca51024a2b6212ec5f504ba164c2cc8bae854b146427584d685332874501425f94ce049457e425d8bea2f842fa858d176d096e5ca869b17f5096634b86951725094e50a8695143108b61168a21141215d450942458412416211ac351236508b61168a0b13fd08b62c58db2840727cc4fa858b13f508063a3915c8347184433a418b8dda474a0b8c3f521ad058615c868882bf00c430c82bf02b3132c344411b84a6052c1ba40c587d647b2060c6e30db60e6205ec1cb1f6902b61f8843a80671c6c8d5402189d643bc00e8e92803f0fb48fe400f888a4492006c4c5216d002e27791528003003c6b88f4f001a331c0008d750602002c6c382031af9003e6bb8001003e031480b8d8105fa35d40068cc70522097a005c00105fe35e417d8d730602361c17e8d71205a3c4a000c001001a030400f8103001635fc007815e801702f46b4800d0a22143c00540118c9a44fa007c0bd1ad2003428385150a263604005cd870022360a002c34b2411000608d80bd1ad23cac00580011ae2001400f80e1001a331c0308f95006600ec01c81a31af5001600f800f00420204041807f1ae635fc6b5823507b2450488387db0b5e270a000c0bd001a331c898801f01c203046ba80ad083a1d7400f80e1001a331c039815900020012056c00b017a35a40568f2b0009056605e9180800b03046ba80bd1ad2007c07080cb001a331c03087731f2a22a43d8800504b611f431384871af902b605e8d69003e03840068cc7010201fc0598d731ad61d247d3400b817a35a400f80e1001a331c6bc81ff1ada05ec0569303003e03840068cc700c202f46b48d7903fe002c3b987850ede1e843ac8159019605c46bd818b1ae20df47a681610c4e125c7978d7c8317056405e8d691af207fc0068cc700c2007c070800b0ede1d640b88d7b031600cc01c81a39ade08b400f80c501860034663800f0062112413a92ef1af9062e0ac80bd1ad235e40ff800d198e018400f80e10016003c01082591f2905c60068cc70076062a005c1591af202f46b48001001605c46b7818b0eb23ec408c92b71ae1062e00f80e1001a331c007802104b201ca0b8cd791ada0034663807f1ad6000405e8d6903fe007c070800f004205ec20f90a72012070c3ac81b90fce0f1420041599af205646b88171031635ec00780811ae608d40418d7f003e03148fc8d6f00120de405e8d6903fe03840068cc72262056e0ad8fa52011062e00f800d198e062c6ba8101094636020c5c17100fe35ac0048379017a35a40ff800d198e003c0108d6d02f6107c0ad8fd90f12070c3da820082e30de405e8d6903fe007c070800d198e01843b787730f421e1414c8161817a35a40ff801f01c200346638061001e00846c081011ada35d41cf841f1f3235ac96e8d8e82b302f46b48d7903fe007c070800d0fd6331a08dc2dd017b02f46be800f004243b40b540bd801e00840b8816b1bb205cc1bc801f01c2032c0068cc7187202f46c081011ada06646ba838d07160e441c38d711af2412417e81f50c4e097205ec00d095a331a032c57f0b162d8200fc2a51afa007c0328527257501960328d81054a35f40068cc7094635ec036c4490901007e0328d81001a) (ReplayFast.packedGroup 6 0x1cee38186af0e75386e0d583329a13174c0f64ce999d234240bf8e1a9a1333a46844f9f9ba21a2a7ccc40b255a3c727cbc3f10ef911c62e985650ad6153c238805503d93e563ed923a9f0b17a42f5840d12c53e0e1f58351082243fc854906a9f0304f42e9873f03da182c8028fa89c933de46b7c12122091d7620b8d6e84330ff410c8e490eb93da62658d229c2b0fdc70a4f67a346079a7aec5d31eb705240b885649a6f0d6c2744b2b8dc21b9459547cd8ba61f3486a813d1f52182c302805509e616cc69b44bf897e0dd27acd0370e693cbe19e8f2e8a670ec474b425d8b9e14ca00ac01504b933ee00a8cfa861700541854d6d802a35b20b8c01502e11f2e00a87ca92570054495442f802a10ba100c0150401100600a840092ab00544aa4f55802a3ef2058c01501613d3e00a92748f5b00543d64f4d802a3e5a79cc01523313cbe00a902a9e5700549234f29802a3faa199c01506653c7600a8f829e33005490547ed802a1fb2789c01522fd3c4600a91909e1b00548654f05802a460a77bc0152315258e00a89629de300548474ee1802a3e12764c01520393b1600a911e9d27005489b4e79802a41fa729c0152101393e00a902e81bf005406f4031802a00c2726c0151e1939161a583b721f938ce6e890c89c63179c4cf4e2b9e8a196a714c38b1ed9389e30891ca876b0ed47e24e1d875a3f1270cc7411e311df6205877c9c2b028417a43a387da0e8a430c01510c2103c199843e9c273cd43414e11a4061a0a705d2611e6a348a702c6dd233a35cc8454df587723f126f0c0fb0a791cae1f4872a9bbb0ae477881609bb746a407c833e9a1b34341ec92189a1b132c39886868aa7267c68686e105d3171c265815905d216f2268c0150aa613440184dd98b86179c37086db0b7219ec6cf415f802a11c490c81b702bd33d62088cf49baf1b9c6e8c015208d04c609886a29b671abc8f54d9f8bce444a351c0150d45364e35788f28aab0ef421a41b98b8e132c4cf85bd1e3a15540dc4d8f8bce25b20adc4691a2d03b6076815a826b00540a281349b1b04340b54d8ba32605aa318c60f0c61361e1d983ed0e8e10e26c2c747087d360e3a0843e9b0317348714d7f8dd643da685c5c521cd3336685817f1c3913c6666817f09e135f62ce81a69af7020c03f8e189af305247d44d3783ce34dc0f1447787ee11da6b2c73f204534e6372837090a3214469c4d3d99ce12447124ab3857e0f82395c2b921ba0f7c36c86e30e4a1cac86447018a9a3c42296cab30d3e2e7a185cf8310c106561de85dc80d714b46b291e51e0501a60a183b3061601a403581948617050c1858d3d0dca159c2b285d107663ddc1a787010dd647e444c86e30dbe1b946afc971182f1a0c344831b2141230e18c83c88a5b14b44618d5e8e030d3469e43af8e020eba607cc0f182219b460b4b719c7a106a5b4d14916e215dc5b44d7780fa020c6cf4d758dce35ce2d88523233935c6403800e84bb3c342b4422d84ba08b26b4cd690be135be39f86ba9adb1b9c2a9c5550aa600c26b5cb2d17020ff45ad4d698e7e1cd26b0c1610a4a43226aec59b0b0628426accf0f18122fc42ba8bd4845708ac18182ae9aab20048de8cd69a77186415b868483f707ec0fc81f303fe39320fdcd3b03e207ec7104d3b9c2a3842680c3e905720bca44cc3f3113133f62bc914691b7021417888da99f702246804ce3840e0f5c9594b178dd6420a4eec0690096499a4ebcab50d2a2afa4dac2b1136a04b44e849d593aa2c5c4ee857913ad2c5e2bd8593162d27564ea8b050b0e2c3255ccab9157e197c55a4cdb83c607b42e491a099af00dc075818100e5331e080854098731d0420380ac8747102c1d1886082e31b942a78551211e05c2548ca9117421a7c55a4a918d3a2a425f9c69d0d3648425f6c23d1fe92ebe15b8619237d2e9615b823a949b0fdc5264b61882e1aea595c4e90cb50d561aa903495d7186411d4ac197fa1a5460043818702108a528ce4f093633ea3eec3fd0fba27da526ca630d2a299a521c0931f7e3f42520cb4f0d2a2d2a51dc9ff16a928e6574869515cd28de34a8a38945b1a545604a25802e49023f9cb650d2a2d9a3c4cb090d2a2c2a1e5c52509a50dae37a83fd068e3f0c1b18f8f0f9e1f443eb8fe30fe62bac1e5842308420bf4769810b02fa03c40ae836b0f1219947e54a1d82fa336a505c08505e12826012814c940b1a544974a0396661a6c5aa49ff8d2a1a5c59849fd96ba27ee34b8b7a93f306848088f56924706842a489230795274e02d8fd48f9709241278030865703c419587cb044107367ab8211039926de4db8a3b024e049456d49b7941226dc09689d287370fec1cd425f84be28ba4fbc3fd079527d66fb81771c4d27ce34a8ad09387164c8d7482f9cba391c72b8e13105e33f24d4cb3d147e04b4562498b9bb61e6a4c1cb250d1e2caa4b7c96f144e1a3c516496f8d2a1a3451248c193ee1a544fc430586120c147554787918216e21e4c6df0db21b94671436b87960f243dc878706d5045e08b92f692c337745f649379ca62ffa495c133028200c23ddc1f10f7504661848118918712546ac44c7898e42ea42bc3e910ad22ee1f88df4915307ac8db439f8daa0e7a42cc1010d4d212e3a392388d731d1c35c44f58bfa13d208dc3f302352116080908c9087)) (q (ReplayFast.packedGroup 6 0x297e81982170fea0ff45a94a5b970a1eaa527ca4f0b16296a3d5cbc715de0d0c6e789710dea40cc7c78be514be04b43d54be58dea40cc385884115de0d0c7c7812112a63a246648545106e18742c18be49d132bbc503903312a617441a186f51f1e048438588410c3a3e6441b4b79978e2de26e7c97112ba20c481986f50e1621043e88e4915dd35161a18fd8970b39144ae4ad38b1e160c5694b378b062cda5c1cb850afe2e0a5dac58317693506084861a8df3152c37c4bc78d1e1a348174a0f87fa27dc0e287f4940f160c2ca8bdc9403351437349db82860edc44c49cb8e3a0fac3e648e58b9e0fdc0f6809b220a43544728fa892bb283c4ae868f13b52576558896f12ba1a3c814495d940e3d344ae86f520661c2c420868f0fa2160c7e8495d87ee2574376913312ba3d743478a0092bb2f1c4e590330b361bd438588410fa23924346895c978f0fdc37591330d1e39ea5d3c6f50e1620fc3eb834707fa0e0c0be87f4940f16642c38e889173262486088b8936b1b745d348719a821fb443842b1936a0ac450347ab9b9e2f1a123c7ab048d3f9678482969fa32b7c52a885f14193e662a285649f2311f47744f4f8d1e47327a6c3f31afd3ca637290a682630d2c098416386b2058a787c73f1fa137762038f9891b7022446d4dc987de458a22bc52308ad0ab637082ac9a8b1b7c6a24d778e8e1b42461c3e91bb9131e2e384c690871cfc84243d580fe35da1c9c3d51185045e1c981168d4b153c42142fd85fa1a921c8c3910d09088e07582229a6302147a747e983fa480201bc0370fd111fe00d847e886307dc21845138b8e144a22cc0f125b5087e078821e855b11641564123895e048a009c08300252c8e6988f4c8def3e4479446318dee18c24c1c9830d2a2c8a4f0c3e91afd0f267f983c893bf277c2bc859313c1277e4ef8587166d2cae36e8b2a941f166c2c18a0e94cb49fc34a8f0e913f026453243c9866e3f941d8814b07910cc617b82f506620b221e4c24d208637241e443678dca0d9c85443c9a1fa093414b8de500f2227c06483c8a1af1d441164d458dca351490b50818e064202778c6e50aa2153c77883728f6b01f43da508192aa42024f5c3f513d5432e128805906ed42ee37290a99086429a7adc1eb1eb5429e1a6903506223c42749c41508263a4a78cc3b71e223c62852c3b107da1b942a8854f0d45427e7268cc8a1330cdc15042638b9e46ec087923a8477098c11d4b238d1a2c8a78ccf1900561a8a7e6c16d242a15446644fc997ce19845f54d9f9f9a289a587cb1712e12c1e2848d9e8333065c0cc92f682630edc1f38131234927461db8d8719be082c7e442b595b2164c4e8423b856a08ea582cb05161e2c1a582c58b0afe2c12805cb1f0b162c2a4edcb110b0e276a603c3ef066e402a5b8c51d0a3e2dc24d8c4b713612f465e8858b180d425e5e4857917cd3b9e574858b15b1356e37986f51621355637986f5162906660cc810d032d354e1a18afe96431bd43788b20961f15e45874ce38b3e35525ddc01b0492477a3c3c6f10f0d28065dd8a0082af338c103815706e12c4e6a9825104962c4a6a9c3f521320ddc0a28f1096270fd409a8f1106e112fe1a684be8f0f1bcc37a8b128b87170c36d87869a8b179c6718ba68c07379414d405f80be180c6a984a11ab506d66a28d47093a3b9a0b1c1b502c540de0a880009b3f17741854bb18b06163c5d842678192099c88b47878dc2179c3c38d9e99fb33f481b50938e1208b2848c5e901bd059e20c816697830ccc1f7843a80a7014c02b81ec85330a643328bc0a11f0a841c4829aa1171a7c5685087a2e642aa5e0d277178216645034b8d9b0a10e43028e530c152dae06480dd0a7d2d8e2c5857917192ce659b857f167101960328b6b0af22d8a842c705083217ac39b5029a05249c45d85083952a1a7c5c350578d3e2e3a500ca1b0b162802297c52f2479100e20180a7247508e611c8686873b415c1ce50819c9a1b9a2dcc6e10b7141fe375854d0dcd06460c8838b033141ee0258568a0cf1bac7268f38a0bf105c06f505786920e2c0b5810d06e140d60a59034a0ab11247af49cd8ba227342b2856308d224aa4e6c5d10a9e3934495846b0ad5195632a86530a4e47624e5c9cd1396161c56949cd8af2164c4e64f8d868a08f47c650258a9a4092824c20f01bd411e2a28cc8a08b237c2958ceca0731a7455b50338cde40ca81bcbb50b262842519c69d146540d609c8030a06719c4817c58317cd40b6726892b199140ae1d4833d0869363e2e18d8ea053161c2bc8a008f5b14ac3d650258dd63b6482a50238e120e1a176c25105d9408634c8a9ca03f1a645364aa998061a64554501d8b162f2280cc6671a433484934501787d2477280ac10f029d4046726815aa01b048492b500b877a36127f9c34b076243f27b9c1751ee53fb62e6860a82e307ac0b84feb814217540f448ed8b9623b27aec1eb1eb911c623880a11a113f9e3a380ac9fcb0ec444c4fd9825a3e3a0c5c5cd0315080625a82010d711ace35886b301bd369e3588da70a4242da715ce2b216d3f462f586049f030fac7c049039206169a7e5c3bd21853f1e92687349f8706541854fbf8ba23d427dece4d0ac93ed62ec896c9f4f172c6c74fa59b160e5a7d0c6af1f413e8e198833901bd3e86475848124c1) (ReplayFast.packedGroup 6 0x127c2468f0287db0fb421e8bca899b25947f244bf97421a5c6094465979a2f52231c25122890a9e43382a688b71a245108682887b118c2338ba087db11942338b8a879f27a44ea875713bd099e1339031138d0f2632f8a2e876b19ac6cf430b86161a5c34a8ba0873f0e7c25f43b18cf2303a1d1c8c10d2e1a6c513439f8ce219bc513439d8d361a5458143959aba1a544c143778d6a293a1b8c92317950da65cc858b17110d3e3448ab086371324344430b97561a6c609429f9a963a3c0bd8e38853b0a7434c86970d2a2a3214ec52d0d361a74547429781623d54341426d93ae1a6434e8c1284cf1a6434e8a2683472ad43368abe82ef19d40da414f88da1e5209dc9f5030205ec6ef406f917a20f43c9406989ba1394701403393762a642c889c8803f00b4239401180de0ec4034801107da007c1bb8371050a0d3c21f843500664bdc08bc1931bc901be1d8806900220fb409d814500de01e2035c03319b610ea034c3b500223864034801100d63d6c23640698e8200446bc80690f8d01ae2e985d508d901a609d806a80230ec4008404d82ee33e2008c14f00d20fb4008804d00df0cf46c140118792053c1f68117034600448658267245e47ec4488f470542229c1a6806f1e22469c19a833d08d209b441242678022053c1258267114e289400f8d81073d099e08b83ed029e0044125829d052e0a7c86581a3079201a437690a5077e185c1d1830b04ce0c6c1a583cf216d0c6e89c8688853b432c045844b077d0a5e299814f0792045c0088335067a0e8c45383ed0496432c1df844908d200b489d81b504db48cc5774011822e068c1e4814f07da00448fd889106ee0a8414e88a70dca0d340a58335067a0efc136839d1e8a0da2008c1170792053c376825104960a5c14f831b0616007c1a480110272022c6e890a50dce0e5421e856286170a7c315843480230a7c0088029010a030c068848504660c2a008c01f02720fb485283bf1ba2116c00886828637045c14b829f049609441e481a3029e01a41f689a104ce229c85283bf073a3d1426684c90636017a1cec6110dda116c323864f00220d2c850868a852f092c12881170792053c1f6833d052e022c7a283bf06d31334264830b8a7a017a14bc24b04a2045c0d183c9029e0fb41d188a7214a0efc30b845b052e177429991a6852f185c22d86ed216e1a24324834b234d068e1269098822f0f240a783ed0dda045c865830b03460da491791fb11223d1c45386e50dbe0d3435187ed0cea357c19b90b70c7a0a5a1b4c14f0792045c18581a307da432c03486ed049a092c1ce88a7077e42942258369234a0dc436f8c1686d30fb408b90cb029e0f241858069073a229c12583bf0896429433a86ed06d218d485b430b87da045c0a787450e261b7c1b885611bd9045e1e4814f1f8a045c8fd8891114e1b9433a86a321ea14e43ca8f450e2d045e7e2814f00d20fb4376825104960e7433a88a7077e4294016830b0d4643d41b48539022e1e522eecf4514bd159e52d8d28897f28bc3368a28873b19d413a839c87932ac40a7806907910efe7888a0c873f1584234887f20690dfe7c58a12861734e42b342338ba213fa0a7c14f07620fb41bf83770dda224437189d10dbe47ec11988a7069a27741cf84cd06150e7e1cf83b106fe1bb444886e313a21b7c7a386e5182d0e7e1d883ed066e360a1bfc14f07620fb41428d828333022c2648f18829f17fc0cc83b107da0efc0a791fb097e0a845a68674829f0ec40cc89d104a2092c126814f06fd0c6e29c85dd0a79053e2368473089623ac01686170d120c6c0a7437f93a20efc1cf837f0f290e7e7a2913f073e1a0a1bfc3b1077e49241bf42c19a5a1234695414f8582053c8d247178c7642da1dfc199077d17fe1d8819907da0cd438b91fb097e0efc136829d0bfe19d21dfc3bf0f8d1c5e0cc87c7050e1c5a5a6c745077e10da0ccc3b103312bbe29e851f1eaa03447cf4a5fa27e1a2a52dceb5092e3ae2324c649227d293e266868294430c6c160419987da06621d9c6850d0e022c6e8406b87660fb403584388c933d7c324845490ab44fc22d470797662fbc2bb8bd283331d049038199087118fe016801d029d13a6376883b069635b2119c3ed0465102628d8cc6873b0fb41a48707073210241a48707073908ce07e8d82822f18fc22a823309d101ae1b88117031d017e02f806a8c5b123467944378c5a10da3c9c8bd10a90136026807902960dda2eec7470bb906d60da8a4e89171e4c2458ee51a8d284e51085970afa284a510ca210b0a2f82351c5d107da429468b856508d204e479486a285fb089c17e9298949f352c77684971dd1283681a837093b741cc89f8ea893a327441da87c693a3276c1f683b31b0a361c1898747240e103c4e8828511221b7c4538b0725be17a430490ad1c79248e5318b57164e248c5fe49db97860ecc7e2448ba2ce122c6a1487b8b36160c43d482990521c2a4aac95516c9260e2cd8583141925765c78579170d25562bc8b6c91cb04f447247bd94c206845fd47aba222255479c445f8a6e182a0cfc19f13050e0e7668b08833f2ac44b887ab033e0fcc3768750833f1eac6e782cb178e25740b98b7914b6276c52786f520661c2c41f87d710821f7c52f8bbf169a0d1c1fe89f71e1647841c18ed3033e08ac3de857908bd))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4d4008818b87721c52008c135002221ec032818b07e6118c1858b7f0332348a0c5c065157a26d409a4011826a1c0c032887b0dda004416e834904d20942008c18b00ca004410c4251a32a184455e41eb8e7e1abc9368d931aca0acc227411b8236382a0c5c06504e61cfc0c5826c82e31c0c3088d931aea348a0a1c6950e2d04d66fa813482773c3479e413580ca2dfc09a834d02761d5c12680a1063d04ee09a834b069a04ec3ab824d1c8a0c7c86e8005013e405209dc6ed069a04d41f387511ef60dfa09ac13b02860fd41a686ed026a20c486b413580ca2af40a183f5069a1bb43a881350a5a0e940b841358baa0fd485e824d014204d470a417180220d340a183f50dda1d44032852d076e116a09dc065069a050c0f5814902e20c441fa86a502763c120b3c70502cd050e43d834d0dda1d5c1f9875100220d346f983f3049a0b7403282510286118c78c84c706e21a541b9437197fa2fa41b885db1809094600882dd04a10dce60a8bf116b62f546098b2d06e6151c266437394ce2d6c6b58b2d0bea30021b8cb7d0c060dc20a1c1430ba20dcc37290bb199221fa43dc0110dda1d5c1f9834d0ea20edc1d2825180ca086610c869504a11d5e032826c88b70864448869908b51cee06180788e5b3f145e1471b969e2ddc1fe8b1e8cb72d3c5bb9151163d180e5ab83fd164d0d361a68fc504e5145684d8d24899b0d1c3f2851488b729dc4d08aac889f17ac20d43759e2e3e6c39a425184a22df21b7c72319950d9e36d87270d050d361dc827380ca0c2a10ccb5b145e2e045968bf104323022128c923180908b634286870c2e134a0abce29028b48b439b413f837a081c104873680cb0044376870904a20b7412683f3033e37cc03286af13920dbc44c81450ea223ac7948f11027e08b20a2c25107e609344e4836f0dca004416e819f00ca348c38186af1b6637cc139866724c2369c705845b1d2a0ce480d85ef0e7623cc0ab814484e7094400882dd033e019430887030d5e09cc13d8e2a84e70944126801105ba067c0328df307e627241b788990d5e348c308870305ee292c3db80511e22114432d82810915051638d85ba8237184438186af04fe38aa032c25107e61c2437680650ea2046c44c814502862f0a0a2c25100ca0fcc37687512126019412883f3049a046c1b7834d113237cc1394135856e235c0a2813511d61324227917482371bb412883f300ca1d441db83cf0e1208b4128801105ba067c1f980651be60934467836706ea046c6e884cd04ee2e9413944cd84a20b741db83f3049a0bdc91a8f090c050f3e384867480cb094437683f300ca44cc384824d139227ac8be822c80cb094400882dd049a0fcc4e48899099a0ce41d382f505460c947a383cf0e5a050c58280650eae2752396cf8b079f0944266833907e609344e4836f0dc6226400882dd033e37cc1e7813f1e320ddc7d185eb0a7a18221e7c6ed04a2004416e83f321ee09344e48899099a0ce41d382f505460c947a38709079d13364e4825105ba0fcc12682f7099a48d21dfc5ef03590ed69398051063d0d3e34a902885db300c34d8b98853f1cb470842738296404481a425195620bb41da89c913d21c148198349069e092c12883bf004a03348cd816b04ea09cc14f8266877f0d2437688bd1c9a00b409c85650e460efa1a7c2ed076a27244f483490dda43840a5813910f622f2176c3b5139227a41a482ed02863e241b98723049615ac2b286e10aa23bc43f68089069d105e34a858f17690e66382841704ca0e624e8c6f30de22f8a45ec7051ba21b9c93282611c99194643b88bc88031a5481c43b58ca200440cf89d113ba27a42008983076a1a7443889d70d2a099c5d38a74880310040a180890116483466449e99762277e34a869d152e15e455049dd8e061abc3088e3f1aca34842f5865b08363d1418c907c8a5b0fd42ea90bd0a5927464e889dd1552162c54a86991791277634a86470d3a162c54b49d793ae1a5434e8a7e918327dc4608f0a93af29f434c8b5493ab2ce42bc858b1681274614e85d113923e2c0a1887f1de215921dac66b076a161c7e449c9876e0e524dac7030d5e42dc7a28e268bcf27942c98b3a85d3179c6ec8e3105d226d2328c6ed07ce27243a8829c88ab185c38186af08aa38ec13a8650939327444e48f7714c927461db89c984ce27242cc86469393166455449bb851609c4333487193761a6443849bb950a1a5454149a19502272410c8aa2924728a45938b5704322fa2460c2a30336178206ccef901b20ffa45ecdd120fd229e1f0874507fd036606c82c30e89224634c8a8690e31a745bd4867981a305241ecaaf0d32302a14cc2990e1508ee30a823a8f271e4c0c3817d19dd1e4e687817f1c411d161ed820707c11c5e34e8a968e2740a43358cfc8d674014859466d8cda2ad2351c34b10761844126887321920ae419c84ed0d651a2e34c8bd48cdb1a64609413b849a09b2026c13b009a3392327c57714a5192655486478d3a1a54555462b8c563bbc24d8d4c8c7b463466f4635a4461812315c4a7091a353a2ffc6951465177673e84fe8a031c8c8ff85008a6734f4711445b81161144589444f805e00b4227845b049a21c442c84768a5b2c4c163c617058e0c6a272d27f250510f6779843d1dfa124c77d44dda1061a6c34e8a88887b) (ReplayFast.packedGroup 6 0x1a7453745538d3a3cdc5394547980e26ca292c4cb02c2230c3708552873b152c5a2436f8a962a8215ac00520660d34008823d12a60e72123c0571fa506761a28d5282e3185431e412ba0c6483a008c12b02e200445cb857f171d00460028011025605c43829033148e257415a8d7f053a2e3c5c983e90de6152c598870b03420674420401182e204ac0088b5d159e067c5808b8f0af22e1c123865d0e123e9c7058b9a848f35fc37a873f0e163cdc42081210fbe332487586e11c0a1a2414e8b9f05460fa478589fe82970d5c292412b800a04ac0a5897102e20a74128927e829705c434b812b20660d34530814b0de61c2c42087d11026425c5aa8f5702424a4c7fc90eb04b506ee1fd906c829705c45f3412b8256052c0dd8970829705c434b812b16aa40cc0b8814b1afe1c142d08be7056a1c2c3de8bfb1082152c0cec8130b4617641b7414b82e2425a095c0050b2600440cf869f033a052c2a3817114b2091c1c085b9025615fc94945b9962215fc58e438195be15fc573412b9cf605cc0958bdc848f2d2c2bf8b42829706740088593033e1a5c2a38709053a091c0a58386848f05c46ad85b90e1621043ef8b25069a280c50783e6833b05c434b909682630d44227412b86d604ac10b83430dea0ff4098915907021f4c0ce919f044e091c3c145b982e229822c9c01102e227ea2aec73f10861c1412687331b1217a482f4171800a05c2134c7050d5e09a416e417182e2164a176c2ed0afe2e420b8c97102e2151c34a834d206616843858841107e1f4409a836986d23d5a2a3c25105390da67fa81210c3a411c3a64171800a0da44b8869b02e2151c0ddc351053a0c7c93990dd218e21cc3098019040e06ec92a8d610bca133c2dc4547a0661a54524834d17122ccc2d0812d1fb5113e8638ec310e510de09683650c46157215ac6eb0a9a170c50041eb8c223ce20cccdb303d505c60b880050022067c384869b033219ac5cc8b5f16062b4452482170b162e241a18bf30c3e09443e983fd1669066634d81710022067c0cc839d0dea1c2c42487f90d2a0bb414e8369149209447bf83fd16650666008819916bd05c615a869b02e219ac22784371711113e2bc8b9082e30ad40b8843782960a720b8c0050d3605c20a5c011033e09440a542b58e121a6c5cd8005056a1e1c38588410f0e1c245cd8695073a151c4a783431be218340909047106d0ad6384869b173600140b8c695073a151c2d08a491a8a2e22008c44f086e1c0c3218741000a0ad414e89710b7a348c19b88730d5e364c375801124060d6c0b84437886e113e410829c886f113c14e83ef086d113e32182b5089e4a4a21bc741032a0ef421b4643856a164e2ca929080cb1a74032444f8b320e8a209c33705390d362a38642856b0d3415a859308260a72132c40b0e0a237c35d8ced07521adc132844f1f491aee1d482690d8245dc96945938d760e8c34a869b0b262e22389c69d0d3629a215ac6bb069a1c4c15a86bb8b1e0a7215ac2b5069b301c14e42b5856a1aec1d1869706991aee34a82b58b420014158829d12e20cdc43983e7056910de19b83ef16b22eec4b284368c872bc434b8ace8c2b03fc29e4335867a0cd466780de8a4b1864321426b8c2a09aa1bbc61706ed115e3708456855b1494156431b8c2e0c6a0adc54f02b51a8e1f788608c7f1d04583447187ee11c2268c4e909a1154e68685528c2703e4698460383da043c8d045f58dba45ca201c0fb21de100c00c91a08827104c8aa8998876b0ae442b8cfe869b164c5c34251857249cc1a683b50032007468585f50dc6094486e45f582c2358426943698d361a541b445bda526407434b858b170d163e37588ec8aaf0ae44618d19202e149470d45478d3627ca296c3210875148e1ad898c89d3021c04585bc899b163c59b4323864633ea263c73f1f021f32231c2610c85116e2a5874c88ab174c0a381ec8807173c1f8840284d70d4c1354397a2ee4b4c1cb42638b9e098c7ca444f87521b6c371840b07323f1a209c747081641144218bc087eb0afc78943f387e6422c53743f38d2e1a6453443e79f1e37c41a28afe8773048487543b78b1e2b621a5c595069501de14980771bba10d21d2c1a115c90e461f482b907210dce416908886570bfc20f832a86e31c8c17b434da4e6015418f434b8b062b721a4c5951555036606c8a9c868f1a6c545424b849629e434b8a7e8647031c7c342dd8c2238aa15ec413057a0c8a139c09909de0934343425189da06ea126c6b70d6a037a125c69f0d322cca11dc741081a1aea10cc6f5068e1d520ccc6970d2a2d720c5c7410e061abc6918d930e6a148c20785f0802300447a8414b83d6067a0a4c4cb0b8e48642de86e10e5245e209ccff9162904d634d8695166504c610b87dc81b31a7482b406580ca16642bf89bc80cb27042c38a9a802316ac71e4005826a062c00281350e0600441a583e710761bb41db8e45026235242318f47234a00bc309845509d20362002c6ed00220014032814907ce44cc5e14065826a04e403280110d462dfa09cc065157a019409a81390c221abc8bc8a908273001409a870300220d2c03286ed027218fc2ab86e70c222dfa09cc0650dda04d4008883b07ce0d2c002814b02724204125823b114e0afc55e4005802200141268065234a04d44dd8abc8023)) (q (ReplayFast.packedGroup 6 0x168628e9048823f1b84371811e876f0edc5794303821205ae2cf87e88183102c3a383a90a2e430c0b581a90606001404380270112005c042808b13221a2412a80c104f60b7c75288c882d70ea40da8089004a022c066816b23821a222abc675070e37fa28bc3e50ef9101618685170d5210122a9c10109f9109e2a9906885b30b642134437901e1f4421b45538aa21b84922846b05d1151e28488430eba037a2a2c0170e75144e0f681e9021e4872281c22f000a09521b4c3e90e82101c1b483b482c34374371816089ff0ef488044d19e8a492488e84f8899334dc24044c3827a272c85943d78c7644fa0c2c3d7223105e60c284c302f2060c67344c3830a287466e401f8032007a1e8c98d09a50e5e839913f0e65051e2e8814684cb1b741e841b587521c141328ced0816237c82283970d76121c261827b04f221640da44c38752392a234c02b2241118e03c82e120f511562f88732885b1ba439e8f20884b1c041ff8cc8882f1fb427e44038d5e389a1fec09902050f9e2ee8538866b0b143524261a08a17c446f423786a60cd2118c35304c208c411b8aea87a31b843729194828f056c789846b028e15aa1dbcafd0cbe2bda1d2cf450f8213fa1cec54f05050d2e1a88411218d0cd61248bae84cb4814390874708164114421902b04ca037a18fcb6317050c0e205904510863cbc2aa42b586a2118a0a0c2b7045501d604d845480bb01d404f814108d60172141c46911d6132442a409d8112282a032c06502ae067c09c8283013a105a141c2830b36099a141c06502720a0c20b813d248a272c359428380ca1cfc7f6409d91ca056c1fb800519a2441404e81371e261f2c15b8e1482eb0954117905a80cb001433782b50272055c03280a10596136c0cf86770386166c2ca89ed05060d2c4ec817513c5019603282b582720ad4181813d08e10c0e18186f516090c0e09c870b10821f4434a8ee71c92402a141c2cb1a020c7c1418287050a0c0a15ac5830b2a1a7454d41498baa0fac0a48e9905690c0e6a583731b8d05260d9814882af00140ab422b8b9206c42684157a066055a101c5ed098502760a3809c82af055c8f8813882af04e410185d507e21d040ab8f5122d6380436c830304560cc62ea916b07e21d047008f510db20c0c78d8f230142441491d810f06620e7421d4331a34245e4398899e86071d0420390ff1ee21eb439a422b87e217543a080a1220a48ec087833104330cdc10c415782ae04e4101822b081e0cd4281833d085a101c95687410baa0fc420e81c30e4a3c6c7008ca918d606ec1ba827b05260a1c6478c81185231d404083030072213c62e83a502e63ffc0f8910b18c50e9681e8f6684571d0409c82190272080c0ab8407255a1d0478d8ab1080e103c115809703763772115c5d507e208ac46b41578272055c101439d9c021cdc39a8209062a393c3ed85b509f9055e1f88741087610e42ea841d03863ecc14883bd051e1c947008c6f18fe30d401c83d102ae31821b4c5571a010cc6895815300360cc2174c8eb0d0a0afc01842b58996449a115d23b021e46d446a87da84070a7409c8741066e0864115869b23e21c244e18202845708ac139c337096a1ae47f38d8f18723e12115c6b91aee363c2f485eb066a3f9c61c840304c508661f890ce837709348c74139800a04e20cec45d0c4904e63378695056a06ec0cf8219033a04e44a9823d05621a742c18aa084331a5409c86f50e1621043ef8219033a3cdc4a98343037608ac2f18273141e0e745a4427396e6152c5b7422b82721bd43858841033a254c79b821903760ad40cf82e90b8e1f7c11e812d06861bd430e88370a8a267c90c91c90bde17b40cd865b0456283c2bf8b44845721c45978b671f46431428982a304e60bc210cc19d02721bd40dd819f0cee1c2c34e8953108208fc3ef836882eb1bd4385883f0fae21043ef8f3707fa478478582190fea1d4c115817501e21efc3d385ae86d31bd434a867d147e3c2c1fe87f50ea603c47ef419d82721bd40dd870b10920ad40cf819d146e1a5434e8909158e29bc15c82b106360da4574842506b21f2a1b4c6950d3a29bc1f48d7f076d06760dd8139033e0ad451b86f50e1621043ef8695158e2b1446083a513ed04e6516819d02710ac61f482b9063e027c04c831b010a3b8437b87451d2609342628686833b06ec34e82b1033e1a5453a83e91b662ca474888410fa2203c21b8b0b1afe0f9a09cca2d0d2a06ec0cf82b50a8e2c6c6aa8aff147a06840ce81bb0e163e3c420883f025a1f443ef88130f12479c1b481390e35151e17483e7963e15fc58a42b18d2a28f20e4c31f089e027c77041bba066001434781bb0dd607247df82b4837707242a981bb05621a545e842b1a39a1bd42a38df083770fbc3a085a30b421a540dd86f5201506ee1f787410d2a1c2c1f38841056226a43e887df1fea08f419b8fcb03760bba2d0c6950b420f9c60382b08b47101c1da45538d2a0eda0e4c9df0392164c558869d056a1d0437585d111f61c2434a8647033a29d437a89530e16166430e8841138e20dc3e883bd1e9626d4550911d156e19d47c841c9856a277c2e885930b461a745188a9f0b0e154c4e2812124623c3c834856b077a1c0427981c88b471bac15a85d108861a744da87870e16210441f87d10d2a0da453f45938d2a) (ReplayFast.packedGroup 6 0x39642da82091e4e3d54759855b02ba38bc7b985f3048905762da91f5034a07041f590b316d5042e74181531d76000c6fc81cb008204240f88037041a044c3bf853102163acc3d18f270f1a35f2089c7a50225054e25980e9000637e401e81830d5203940fb81cb0bee41e402084db02223acc2468eb50a4214f2074ceb701c734a40a98d2902ba02f62538eb28177146c33740919d3e0b5c75680911d7a010420484991d69024602080031bf200f40c182930a7234a426d80e3224501ce2e5846c808301040398eb9051a12ac75e407380e63af42558eb880e701cc74f80031bf202440848e59010e3ae4074803d03061aa41498ead05ae40fc741876b0bf6358c05e874f017607dc758832d1d7639e40ef40739a52000c6fc81d71d7203a401e818300e61d6c3b2912d03aa3ada048ceb9025e0242069c44b01a63cd2097c4931e8a3ad2048c1d71d7203a40018df9007a060c75b84df01221d9c3b6877f101a04bc2568d29092612ac2c48eb51d7a206c14980d51d5a077e3628ebe83af3ae424f8eb283ab1aa47a282ab0acd069641c92b90381065e0018df922de1e0c3b284e311f906260018cd71bf1042e0018df9038a04240c1810b20ba34a40888eb282271aa47aa8519000637e43c781a502263ab47648313078d044e0018df9021207c43c781a70b3a060c078821d0be614642fb85f11d75012e0c1831506423ab40258eb08223112c02781e48217355c2538ebb1d6601e6851866e806f07c40018df9021238bc03c8d29006e129c3c78eb3034e167479340798006064c7178df90212060c3ba8eb320ba1dec3c0924f25aa3ad2025c0f1043500d635480891cf23aec0018df90306147c741842f01e207dc72c81c50b3e087491488008017000c6fc81830d5202f420f832b1b6a0884165800b0e361e82001c00302260444016810b1d6a01e47598c81093e129401a400382163ad403c8eb300060b8424f84a71d7234a4025800502aa172c2b1854f1e49042e37b807980f23ad40c48eb70a1a000c0858eb90fde36d403e806700b20b842f98183093612646948ebd08b21dd414682931c5e00147418e9f1d5a15c40f9803f05ae0cac6b18eb1038e39646db820707fe065c3ff85e509b618520c4c10b1d72057635482aa8217099403cc05900061aa4085815d1a5201e42b081891c5e251c2318eb882bb12b44a38eb88217112402c80030d5200ac012810b1b6a0e9c0ae8d2900f22734239415d80061fbc0a9410b88920434717810f1cb207e408282e10be6060c285815d0f0a1e9439d40359d723af428d84828007000c12e82e0800700d475986b3000636d40ea8e5903be01440e182e10d52075c28d8079031238bc29e810b0be632042758eb71e663aec2cf856f0a1e1fa20ebc03500c71cb47594035800636d4354803509e644f433785b91a5100d675c8265000636d402886a902a6018c6944003800634a401a8153895a3ae201ac1531cb2075c74180031a520b840e186a9006a44f43374035806a038c64084db01223ccc3b48ebb0f4e355a0a9ce83000634a401a80e3011a0b842e781c30be6060c354819b0f7607a43d1871d0eca024426d86350da101063958eb88007000c75c80411d661aa40a9826589263ad20a9c05900c7157c09e8078800701047598775027a000c2af8eb48007010475984591c5e070c0c182e10be61c3474185af0f461d943d287850f4207cc0318775027a1aa4100807d0ae205740018d6301220b2c26d846f08963adc29e850d01ba147c3b7833f1d7e0c0475640418e1a117417085cf1902010471784a71a52054c0c48fcd04ca158a39dc7bb1d051cb62468eb4808301040e1872d0ed212346a880911d6a3ae426d851b0d5214f2396c1c305c217cc0c187a70b5e3a0a386c0e51d05198617c80de82a70434025818902a50b86170872c8ac30014645455f80b23f52285c56f0902149c75d42e185c23ae43308eb50e1a38bc231c0630d52127c25584ad1d663af4694855f0ac20a3414980d508c63a7c7568ebf027a3a0c07a850b06021b142fd81f30f6a36d485c84db09de0dec0418eb68e1b0b8475c86a9093e12b47598d290abe15840c484628cc30b842498eb887930f245de8a28879319841e442e18a721aa41708f2d1d690b8617086f7891a3aca170c2e10e7611660c4877485c3139c75b850d09e61c346da806709b61aa4717857109323af40cb849b05c234a20cbce831c5e07cc0728183026604f40cb828d05263a7c756803f01260b5c3b387631f3a1e1422c82fb0f723ac437b8eaa8e77126c694418383063a0a0a6c151029a044c2b1472b895a34a20c1c72b030637e2395c173030e34a4354804b00f1054e00281528e531ea410e471b9d6e020c22c47178e623afa354c6a91d72032c24f84931d6601b475a46f7a282396235cc4a70962126c7598ebd01aa3ad2354c6a91d6603fc359c4a71a511aa607f8d290cfb251c337c49b1d69197e62c87248cb71ba439e8ba2836706cc39546439eae1f3c7f1834507ee385415183cd03363faa28ad08d0a2905061fb82f705de026c0a0462388ee1de4462461382e61f1a16dcec519f635a216cc549025a38d20e9c2db03a61e6c3ce8f6b0fee0b641b245e38ba200522eec0eb1f55170e4988065136d16f63ba81930b731dd427987ef027a11b22d1c5b52405))) (q (q (ReplayFast.packedGroup 6 0x126354800b007a36d40098eb300aa028c1658085022a20e4855803116460f141ec82251fee3aaa020c0131d66011482a8ebf0602010475640458016099475c4035800637e408380131d66001c0c1803480830be4005803d1b6a004c75980550d52320418683071d623aac8a182e309ee10ac19f40358652415475a40138226002e0058eb3094e34a42468eb5209e002c75980371d6e000c6fc855b000e00d472c80830a1e07dc00984a71a52012c020859d10723ea42468eb50a36129475e81c30bee060c3548201052614f4756917501e23eac4af8933064e2342020c0031bf200dc75b800700163acc01a8e590a1e129c69484450d52012c0228431103a12344038040808b08142ec8037190215b48858eb50a363c94243845322223a2c8438234808312e475a84db227900d608481c50b3e14c444788008027002c75980070bb200dc75b80031bf21aa417c8013006a34a40208eb50a363c94243802908a6037c0258de30e2a156c1028e590b82167c5d68bb8808315b40034035801602f2009c00b01d200d471780411d5a0be40058eb3000637e400981091cb2021c1028048802700d471780411d5a0a1474f80b9015e002c759800703ee00dc75b80031bf2060c35480451d560c1418382291d623afc009904b10b21e9c04380850be6494c10e4045806a38bc0208ead05f2002c7598089008a3afc1868eb104160126419872c808b00dc75b80070a1e000c6fc80b110b208142f98e59038a05aa020c6a905fe0bec1808eb11d563afc044904a806b02e417c80371d6e002c7598445000637e402280070a1e07dc0418183020e45bc8328783100e010469481971b6a012401a8eac8093012411280371d6e0a1474f82291d560b8c8a182c309b619dc25d4035800e00dc75b82ff05f60c047588eab1d7e17dc01a40419e921d7c0c4400b801638bc0018df9000e018c8b787850f4a01040c18079015e16bc2f980371d6e065c6da84f30a7101e6003800b1c5e018c0018df9020e00dc75b850f03ee020c0c18fb901ca03ac6da85bd1a51018e2b98062801701040058d2900f23964043820500c200dc75b80070a1e07dc04181830d5217dc05d86610bb901e669480031bf200dc75b8ce3000d002e02080371d6e001c28780031bf217dc03c800b06063962005c08700c6001c2fb8041006e3adc28781f70106060c354806709323af414682931d3e3ab4078800b1f563ac4180904b1d7d01e62b680628083000c6fc81c303961fbc6da40079d7600dc75b80070a1a3ad428880411d7d012e0018df90ab600dc75b81831c5e064c0838de501c636d2020d0a31d66129404740079d76001c0208eb8800f001c75f86b91a5201e40258eb103ea3aec01b8eb70106000c35480911d661dd40c9820d214633ec75a8eab060a019c24c87771d7a1d3c14682931d3e33647564091800e3afc24684a51d6a023e1eb8ebc80f33aec00180f301ca03c475c8db51d5a0214058820d022d001e0038eb31d76023c03c8d28811f02946da80031bf2072c07280071d66012c758830d03ea3aec01b8eb70106060c8518eb500ce12643b88fab1d7a1d942f9828d0122023a052c0071d663aec3548c8100823ae428e90050fde13cc1fb8f330a75001e02580371d6e000c6fc81830ab6129c69480d3000e019c75a80e31b6a117424f84a51d72029475e40e389c22202069c0371d6e020c0258eb103ea0c342538d2908ba000c6fc849f091a129475c8eb51d7a02946da80e509c24a843b840a59d623aec00184f5052615ac756843520e6107c3398b688097029475986b3000637e40528eb30ab63aec01b8eb703061aa40258ebf12e639e46da808709c222040848e588097000c6fc80a51d66011475d820f0d52012c28e8ec51d5600dc75b830701a6394c04380851cb2078c25b8db510a613848c340d3806e3adc75586791d661aa475680d3051a3a7c88687c31012409c00740d39d66129475e40a59d76012c0528d2921463ad406984991d79034e10786a90a3a3b14755828d05263a7c7568717045200dc75b80031bf21aa433c89751fba36d2052c67d0095018e4a38eb480973ae475d8041893e124c75990a31d6900f60018df90396010201bc003007a36d4071804900c600dc75984ef01a500de05281c300c61144290804b1cb200dc75d81fd000637e4084803d1b6a060c82e877b0f16069c2ce812f09a5029601e8db501c6012435481530149018e75a80e300061234759811100c500de01e8db5006e054e2778eb3025f13ac089c49f1d7100de0978eb3007a36d401b80490d6500de0978eb3007a36d435480a503863a0c0018df900963964084818320ba1dfc0f884291d72044c1068036825f35cc01e8db5000601542258d1b0aca11d2085c24d1c65012e0258063825e3ae2025c03d1b6a12cc275804b0386018a025c1530b6e1aa401e8db5021613ac02581ad12ca1fbc074c0bd1a51012e354803d1b6a13ac2598f550096018e4b280e88097054c354803d1b6a042c75d84eb0a32022c25981b11d0607dc03184d501d219dc17c80491b4a00c416582b3044a34ec75582af13e2012a031c44b08a2018a0a9c03d1b6a13ac28c8da31e6a018a085c4eb011616d410485a3054a00b400e86170fb6029c12690c8807b000c6fc86a9011a00f474180e50396054c0208ebb0216) (ReplayFast.packedGroup 6 0x1fc04188031c5a1c42152c8d30d3e2522117c8630cb61a7c43742099dbe3a3420f8ed083b73e0c010411d804203945588149016f02dc466869711d102de34c869f12a102ae3178d9c8043039437481c3015602dc059807f0102001437e873d023a3eec0ed82091cde3aa46de82ad045e1ff473482a50a46391c164907500421364733859d0a9a17e42ef928b12ce208c2bd872885931ff403f8081100a376c7338e5d0bf224f4470832713110a9620c820e845f19fc1ba420f80f6037c1bc807f01021ff472f80f701f20e2c1c4882e8413076c08e8fbb01ca1bf4374807f010208241078d251cc20b2411782a48593020403f8e610ffa19ec6ed8e471cba107c465869912890a96002852300fe02043fe807b054a17bc80180971c8e037c18a8e5d083e2514162c68d12850a96828835b1e8508be1d68e5e841f01fc04081db01ca047410487fd045e008473387311cda083c7dd86fd000a01ec2f885c9054a16fc04b80df0626397436288e90d26268a152c4570dd201fc04086e7054a0e1472f42a5810201fc736835b097a395c37f898f21e218bc731422f823a03940ed82090e62020403f8e6d0d0a01fc0408611131e43c4731862f0c52395c735827f1cbd08267dd873d0dfa1ba41ba867f1a4a083c91b85b10be1076e08e873d0dfa039437481db06ea19fc7548d25065e48da0edc11d041209140ed42078d2a238a0edc07d010239bc6de820708360eb46dd411d8e7a0394374811d03b608bc072873d0dfa01fc04180811cca0dd418c8239010601fc0408e6501ca08bc7b1802b038602ac00487311cfe394473987b31af60f047f8422f81ca047439e86fd000a01fc04180811a4a0a947328e7706ea2884693822f1bb639547288e71083e232c47a8241127d0a96072811d04131cf437481db83b60774392411d8e7a1bf4374808300fa02046df83d506ea04747378d250b66349c60b411d80fa020c0408dbf07aa0b7c88440e58dd2020c03e8081054a0b1416c820905c236fc1ea8e6f1d5236f48d080e5005604747f782c885c33eec10482c5054a1ba417087fd0dfa10b473780e507a10b8610482d9058a38dc754420985b20b14152807f00fa02041708209041e0f546cc8e371a490b8616282d9054a416437e86e907aa44642d986e70be201f404180811b7e037429585270c9637546e6898f216218a46dc8dd304fe371216cc65b058a0a94041807d01020b646df83d507b206ac83542df875a371216cc2c5054a3eec03d84d71a020ae43fe81ab1f450b161fb86e90e7a3eb2152c3f70dd21cf47d682a50e7a001405082c5213a0b7c16c869b12950b6603f808305b2200a16fc69b12910b6616c869b11ed0b6640c87e51a0e1a6c48e42c5854a1cf4002807f010624a44bc89051a0e1f8c84e88171006256a152c07b054a0fdc04d8095056a0b060508970856b437415c835907be105408542b3800a23d2152c73d05490abe34d869512a10a960ee83f720c104a68eb8005044a04a487d4265854a238a094c74307d604a43e6826505571a6414fc69d132d099603f808311a6231c68387e3102e200c6c788dc82530fac09483eb053e173c13282af0556161449042af80fe020c46c88c71a0e09743f18121102e43ac46e8fb521a50aae03f80811bd20904152c699132d04a60948225844a22fa094c29f02520974463869912590a7e43186991119099603f808111a6247c6f4824112b5049e03f807d21a20744093807884bb437c683423580fe020c4018f0712ad08ae8af822993361a544d542258d32241a110c2b92026230a10dc595043508762a8854d0a9e080403a803082831a6c032831e80a70fdc2e4814100a608aa10dc0652521082e00b8a088407400417b4201805e186410041fd811207f2100c2b703fb1a141e5868883f305e41d141f382f2099a0f8c991010a022404382df112a23220f2c40b075243a20efc741067a02b20ebcc530e490756308863b1c2507160f1910b02f1070616084a709363b020d9c05f0522122a0d8c84b041e083431e8435052609e49358b10835b160c4b041a78a6e476a0d2c70507d23cfc2088f150fe208241918734832f001407441938b062f5a0c4c465178a2f3a0c2c3c91456288c33588668307061c0be8cf082d734440bf8e2282bb29c40ab8a7682a73b5c4284145805e23ac7be412f800a0f0a088c11113c9045e3658113a0661c2a088c69513cd041e1628ee2801b00347d040f38dae2caa03ac3f700e903c630c82b48177036c05d40eb8b8e080a074cae115f903961038184801b1ac400640e381120fd2069c6db053d01ae1f8806a817b1d0435140bb81ba2dc205cc12d0a9206844fc8ffb0c7102be61a8cbb092232d2052c9b7027224c2048c6951435023e443869d10c901e623089ce80c7145c0ab404b8df60b62024c7250db20f6a022cf6d028901064db9036807b379428940378d2a2ec201ac6f1105218ca009caf5076d002e2e481b2800f17342e7801080073a0c022800b007a36d40098eb30006136c02a90408007002c0098eb3000e3ae42fc85d9000601840338d291d6a18242558ebd052603547568ebf0d8a261a001c00700163ae42fc80f3006e3adc28781f70106000c6fc818300821dcc3b88fab06f61e147eb81c3038a3964022800b00263acc75c8449009238bc01a86bf1d7d)) (q (ReplayFast.packedGroup 6 0x15a42778220836f03943e880c500420fa403d81cf0016478c008823d1db20d841a090dd036e19443938e32839f012401080c510921fe43e880e5039e08f422780110dca0d043718363072240320e7c7d110260d8436782af026301fc04185a712f103163ef80e5040e03140e7894903b6247c292813112b5076e683822e8263073c1038949018a21243fc8959045e204c3e8807f010604c411e8e4306c1073e10380c510921fe4409879901ca008403f808300fa020440182170452073c002811d024e434415c88ad206602844628dc1052236ea0e7c23d039e00140ed41cf81ca149426587df0fa2209c010835d06c2073c0cb86cd22ea40cc0ce4229810601fc40988030fbe1e64072807d1296001447b8d0721a2247400588a2842f020c03f881310061f7c0728021042e00444a5800b123a341c00288f6842f020c03f88131006085c4bc8131000a0472098c0e5004201241ae81270262019210bc0e50042020c03e84cb0a4a00140ed81cf014211dc8198dd3052237120edc021120a052634a8ae0818b09940ed82650d3a2334062808300fe204c40188dd0fbe1e64072807d1a0e434446381491125081e34d82070d3e238a109c005032d081e10380051209081e4ad808300fe204c40187df0f32039403e835d21a225e40cb800b1161076e34e88d281cb039434789a30d2a0396740899280c701fc04185a71229012601080e50092055c2c1896880930084819804901ca06b492d870b0de2263a024c0e510821f7c0248062839f1f7c3cc807f00fa341c0e741a592323a6c48241979a2a2412093c8130fbe01fc041811d032e341c093419790261f7c48f8d070239018e0108709132e018c4968d07032d049e4018924823b01fc0418126809321043ef80e5004204740ab81a50d1a1d0400283ef00f6264c4828d071252101c1b482b9076a34640ee8048839f434444e41a58042055c34c88e2824f23e44018900823b039434a88410fbe00144828d070a2e24a2072c945024e069442087df01ca2514002811d06960b120d2c02120661c2c379893881cb0acc4a280e5024f1a6446540e586ba24fc01089110dea067c4a2807f010604e4335870b10821f7c409811d001624ec2d3854b1271031600288be80430aac01088e90556081c010c2290042020c07280050e7a031409381cf115a22bc44b88ab1e0e205440c8f6b0fca341c44e83e9034a2c5c44d88a31d361a4411e82511169073e1148127018a1cf400280e50456073c0ed8977127643043cb8fe31a0e24941f48b1712961a5c4bf41db84560314114807f00fa076c49e89390bb6152c48782131c3e21b20edc0c5045201fc041807d03b6259c2a589030422387c44141db80fe020c86082170f2e1e747b787f7201e16920e7c07f010601f448088f5147223fc10b854b1205049e062800501ca0084115807f010601f4093890111ea225c51c822f0a92085c4814127839e031411480e504560a940938235025a076c12e8924854b073c06280e504560a9411ac959251624d411a881121810a9603f807d21a2076c3cd89151ed647a20edc07f010601f470341cf818a08a439e80e50dd20084115807f0106228445688a51006205440c8f6b0f3e1f94683889d21b2175c093889b1d3608f415888b50d1a22e2093c73d03490316114873d000a0394374802100fe020c09385cb21b225b42ec81cf103216944808925018a09720e7c005024e08a439e86e90b9643640728021045601fc03e879f0fca04740ed8d0713ee225c47781cf216a084403c41db80fe01f444e80c503a1049e03f8083024e1e6c3cb8f6b1ede3f8c0ed88030b4e152c4ab41db845200140728021115a24044ac8d07025a24947bc83e9122a0eb43a44127800a049c010822b00fe01f445088f521a224d2093c005004201fc03e81db054a073c093821110e90a96452885d0af622aa0edc7610451031609080c4823b23d4683891a81cb039408e8229000a363c39e88f114720fa48f182a5045d039608e8229045601fc03e81db055a1cf4072891b07d2478c49a90d1025a262a072c1db01ca08a439e82ad023a1ba403f80832182085c3cd879d1ed61fdc7bc91e9084604841fd8e6f21d6247c86c85ad0b563942072cd8f055a076c03f807d05921f543ce90d101ca4a2a164cd8f1ef247a41dc928a855b047411486e91b1e1cf41648a41122e0fa415690d8859308a439e811d0dd20b242e290d9124224341d7858102210b2608e82c9123e15d449042c984521cf437483e921b2171c15681298252244a0edc11d0452008444e873d07d2478c0ed42ad9e7e16b43f841db8042363c45788a50b1a217470f8228823b008408e8d8f115e076c45285751155076e010811d000a0ab444b411d823a076c0028d8f14720ab61dc825c83b7047403f807d000a363c51c8e852515047608e807f00fa430485f87971fc6341c0ed42a5800a15d447f422f800a23e20edc229000a1cf447788ff075e160403c411d804208ac03f807d1142001408e41298d36246208ec8f51a0e1f8c3ce90d1126a03961dc81d0818b172c8ed87eb19921fbc79386051a5e0f52010c229045604a4010811d1f8a1cf40728977018a25642c683c110f90396010873d000a03940ed8fc50cb60314152873d055a16341e0822e855b245c51c80c525160ab41e08882855b) (ReplayFast.packedGroup 6 0x3ac14e8069877a1d041f78fc2804b03940db801100a617b46c78005004e005c0128029010a022c061887704aa055429f8475104201a40ab894c836f06dc04380890bc226520dbc053034a03ac0d68197877a17b42f78f2f09961d048808435081a1cc411c40eb9b1e06d40cb40e5835a17241f880530bde17b407580e50e8245ac700824d1e3a1cd2072c05301ca0a720cac3f1015a10e410a8f2e81d7014c3a08005067a02b439885c907e206946c791ef1eca1b543418685048a37247b1819520ed03962e483f10bde17b46c7874101ca132c39286b70e62207c06f80ad012e154a029c1a50e8203ac0db81c9018e06e407581b7038e072414e80c711120fc419980950406014a0e4c1c711121d0478e8f2b0e721b741df824c838f133c2fa8662836f1d0407581a5036e1cdc20781b9053a1d040d280eb036e1cdc20781b9002208f46c788df02ae00146c9870907de478c1a692950b160e0c0c48952836f1d0446f81571b1e06dc1f781c6836f03ac36e81b6838f478c93f40eb834a2ac44b887410b8e3d4427486d70da603ac2dd87371c7a3c7419d910f0c46370a0dbc99f053906963c88d8f07ca1df40cbc1571cf504c609883f282eb340c0e38cd482e336440e38e1682bf2f8c34a8bea8297164c09bca6d0d322b82098cff50495044e089813113a209a40d64131835a044c37886f30d2a09a45f5412f8daa3f82004c0091db504a600487e6824f00248b8411d80121d2a08bc0090f8904566758ccc821f0fdc2e78d8f2266380405586d50e661a14076c5e905b503968668f74818b212c918851d02e102de34a8fc5078202dc5fa8597143102de5ec87610b0a2862059caa70d3a2fea055c0c90196258a041c2d1002102060088b17006d01fe3468bf880fb1a5403dc6991549018e002869515c5012602482d305ae3232024cc71059e31ca01ad03b02a100866c78c04801716445e5400980420024420800b02261bc44c7826901c9002e03180490042002c00488410dea1c2c332898f0cd600d40728db311c5018e34c8049804200244208049131e3a444cb4049806a03946d9829f11d100d601a892d004200d4486800910821bd4385866b125100d601080490016002442086f50e1619743ec91e104ae03943848667070d002e10381288013001405980e500f60d2c0728035047a02cc03d800900421c2403e80110016018c3858db3070d01f615880e480f700243ef802102261bcc47f8d07124100d60048021015600d404181290fa2020c0108e9b00f604e4482407b8166204c03d403580fe0084062808300fa00d4032895a80fb031404187d1004204e40d24035818a020c07280b305721f44024841d00421c2403e8081014200d4261812f1b75018e40980210d921bd4031408381660d2c072407f816e020c03f88131006156405987d101ca049c08e834b1d36245205bc0b7018b002401080ab8156044a05bcd8f01661f44072834b006902ce0028009004202cc05b88e911c619ac38586f311b102de34c89070482265a059c2ab00121f4401088bf022e0d82055c7df0fa201fc04086cb079a0d8447840358042086c0d24009800a00d40048224806b00d400480c5004200144f08a390afe23fa03dc0e500fe020c00588ff229a240201ac0050fbe084c004814900410026004835d0fbe065c00487df1a0e1a544964009801206dc05b4009836e00841ae80c501ca01f40408009006a11ac0ba85030f6e40cc6e0828b1b7500d606287d1001208f41b2812106c21b3c0db8d0b0069002606285d101ca06dc3e8800908d63d2c03d84cb006b204c03f8083006901ee2e887d108d63d2c409807f010608cc0288d0b006b04c434e85a711b90026062815b00f61f440628021039217440db87df1a0e204c3cc882701ca19dc03f808300fa076c36686cf068600d415f8e4d0012005422e903302be02ac000835f0c4a36bc6ca88e312f219fc1ec86990b5236c42028dac8157174403d80e5006a0afc00a8e4d00fe020c08a84ef1bd60d7c72a400980f603940e48035057e00c41a18009016601fc0418121026e043c086836501563f3c77f814b1ca235ec6828e7102f603b20a5c6eb01ca1a048bd8705040d02ae03d80e5057e00c4087892b0dd6012420e80210e1201fc03e83d51b3619fc340812f1b42419c8bd898f071e43c40558d96806b0d0c366807b0296083c10487fd021e00c401a8206841f039403d807f010602047328689021e3742104c0e500f613141038035006204dc08780a31f260f8c064820e840f0824010414b86861b342e8802100f6052c10384ef002a00d4104c0651231081e04180811d420d7c6fd414b80fa02046d5835f000100d6010903301ca01ec015814b0c3209ac1748257131e1a8401a41db836e0314072807b03b63934078802100ca09920edc0c50fa20d8c0e7c12120d1045603d80e5057e00c427781db0dd60124010808307a60f640d78115162e216c0e79033040e1b6c1d0827f1dba3bd420f8e9c840f03941b386e683b7012403f80831ce60f640d7885b0411073e024841d00421c2403d8065025e22c481690c113090726372834106c6048435283111dc106de02480c510921fe43e880e500f60ae40db831b039203941f48b170ba2012415c823d06ca0d84090834121ba431c3a283fb08420c948828d010e02)))) (q (q (q (ReplayFast.packedGroup 6 0x29637e870501122af204bc089000a2be2034c70500d20226006819e800f1bf40038bcb012e022494040978dfa1c0c003886700a6363c5dc8705161a2edc0028adb1796183437c87cf1d45022600286fd00a6363c0038bdb0dde2b6c3828b0d06862ee45e5870310ce18343fd87e1176e1be43e7873f0da6015c59f808314a606844fb87f310be301c54940838b9e3c7a003c0070102014c39f87050272173c3698f1f09b9001e040870500a61cfc369800516122b5c0418953047a13740038f1f0021020e38186fd03110206382807780ca2ec2035c00515c1015e36d86df00ad01a637e8ba880bf18343078c1080af431c39790c880a71bf46ac80530d2a4a0a029c705028249fa012c2bb076500360068741004a17541f8872500a6055c03486eb24fd00963a0800d004a103c20980ac804b015c558800d00be17543a083f10e4a1b4c012840700ee0652012c00d00be17543a083f10e4a1b4c78d805700d2014c012888500d6025c04181de80d71d0412681bb08a9017e14e8057801a0fc40128741000a015c0d6805f23de103420380810da61b6c700872f1e421a0c8b084331eaa1464199802d012a01ac27f8e5a810306b40068741066208640298741001a06b48f78069000a015c02f8407017610340ab802522d602f406f88bb023608f459082990bce21043e88ff50699015e02b800d0e820cdc05640778e6e14ac39a405f801a00943a08081015a0cc419986b506ee1cd4069873880af00343a0808100ee015c0d680cb1e3e093436986d50149015e00680570136028404080770196014c012874103ba0784044824d00be13fc0b791c5023e0296636873281130034160805680bf08040524057801a020403b8407081a0fc401280830112078c02f833723860bdc1018faf00ae02961bb803080bf003404080770196009420380830ba617542068741116e0cdc8808b5923860a241458faf00be093479a85271fd102260068025080e020c02981d9066e17541f88741087e0bdc27f8289038a0e8a041c3f10c0648ea040c3f1010e02148b081e880ef00341f8874106663c7421f809502060a2445d4069801a09cc00685cf096a0fc43a08069018e036c2f58e011e5501a614e800d004a1d0403480770e7217a40ca4077896a10342038f0d04c6181c04b909080d31d041f88077096a3c3430385e90e62077c06f40539f2e003200bc34d1fea04d2006c017001a33b40ab8bb10b1e281a006c00d0e120e1c00b83ef00a61d04002807700d2020435e90450a5614a40ab808309b62c5c19b84ff0b8605441a78e091c1a37dc6fe8e0f181611f407a85f903ee202a041c741002e0fbc03b800d01021af4294806900a6004404182851049020600b8081066e020e034801707de1d0421d87310b2a182494a40818d6a005c04080690e820fbc03b802501120ccc06f843f07fa026414480828113458495740818e82005c1f7840f19ed01de18a852c80d3147c00b80691042055c2c78bb080d3005c38483ef0e82331c29c8b1700d2055c2724017802e055c8178077001a1c241c3801702ae2c84385884102ae1c240028089203e0f943e887411d3608f4040407780ee005c0ab898280ef009400b8157001a1c241c3807700a60ef45d881930b0606c42128b4314aa068473a40898d32057203bc077002f102c00b924280d3102c3a0843a802f01a46769045001a001442c801700223edc0958285091206ca00bcced062a01a442c801711be102c8228705001a014c052802f06a6122404492df104902966768069002e003402987090a2e288405280a90db21b8c822801d091233b418a885908161c143a08fc70d1203047e7804f01fa14043be40c182ee0eec02f40a991be102c822870501123cba052cced062a01a400b88df08161c1400680250e823f1c1638ef704c202261068316802f01a4676840b00a600140138017005202140458ed504aa0044044885909f64ac42394089875207c2034c40b0e0a00343a08069019e03047e3406990864114797840b035206d2006c0690d5e00345584069801a1c0c02987410e6a101c062400d80d2142411d870300a600943a083ef015223cc2f58655212a022406f843f04e2004400680a5098102a684a86af07de01a428487030e82022421d87311e3a18044b8408986660cec0444069804a01a4054818b0e82055c1f78709161e1392054c0a9080e014c062d019156102a63a087030e6a1abc5588fcb1f1501a6029802511be102c3608f5303c9014e1e7870300a601a420586bb11bd01a60ab806900a639ea034c157000a014c012806900220314146828b050e02a42348e97037e10d42078169048e317c4d840c58e820a2c8804069879e14242e6806901862694667916d1ea23772034c3cf0e8202947f6405380d2014c03bc157140d014e1e783bd1d2e01a43818025000a301c284888500ee18fc39087230992100c02980e50022031414384690aaa4bdc5ce818e81cb1c0c052923109f2001422686aa814b142411d87030a6e3c34044c5eb1e5501a61e7925b0359014e002852309b100960728005004a021c0138089002e45ac12a80110bc22ac2012c02501ca014c2f687090e82001407583ef104201a48f180a481d70014072802502421c2407581b521d60292075c053034a0a740cb8ab0804b014c2f681b7004a) (ReplayFast.packedGroup 6 0xbe23683ed1859008e819801f1e8a30c437492b512fa30b461286210cf2304200fc4a7003e3d1438f8023074a4ad427c8f25005a1b5c01d91750052146c7d186d905c613b428382eb00721bac00e86ed02aa11042688627005e324462b8c650c9a042430d8c828077007c7a2871f00460e9495a84f91e4a02343768fb7007500be00f871f00460e9495a8f4519621b543748683196e00bc13d897d196a0ec4648402f803e1c7c01183a5256a134436a86d30ca60a4465040238dd611b401182911942007c011884d0522128c65340238dd611b4053401f80460a4465180230522125c653849100460a44038801f00523ff4058923309b600bc1b98035994213cc620402f82e600d2011c4b1093632ea00fc6d50da61bac37682cb003e3edc1428ecf050e09bc7b084850045007e165801f005e021c04d8f251e8a251c924801d0c4e00ec60c8c21185a30c487784db015209ec1eb8c23186e05146f78c251ae21eba054c4a5186900ee04d8947007200ec053c4b10147129c65a403b9e4a0074080871f0dd21bac14883d7109a10241d280a30c26070c2f98c6b02021b4c38c8223083a426c39a4039807600e463c409b810e00a438f87210e32026c1488ffd0196211204dc097200a008e057809b004630ba04dc48f093a30b204bcc49188a127460c4087852609e414780510da61b5432b86e9070e32a2028c28f04f20a4c01486d50da61c849248653108a18fc42c402f810e00bc1478ca6805f021c00f802f059601446198cb9093a33041488ca6810f007c01782cb010e01448c482cb003e00bc043809b02e61ba4148827b012e19d204dc6e90dd61f1a028c0f90e3e1ba43758f45256a13e4053801d00a2120406e87c71f820cfa043c71f1b4a021c7a292b509f1021e1478ca3051e0a4c24a8ca8805f1c7c3758c47005e310c23683a509fa3114225849708e6013c60c402f8942128c62482931831007e055808d05961c7c37580bb005e02a400f83a508da026c05e8087185902f625484a11865026e375871f011a0b2c05580bb005e02a400f83a508da0a3c04d401f8e3e1bac65c84a1095e32bc00f8c2e8153197436a86d30dd2034c0548caf09520314617402f8176023401780d3197602f422e80d881a70c3c014871f01a50366080830f00521c7c39086e905220cfc33a863f07cd034e1d29233106500be05d808d0e3e1bac0178cc119760e94236849f196900be05d82910526034c61486d50da61c644358f4507ae1a0c7be802f20de1cca069c08d0e3e1bac23683a5194502ee24d80ba817b0c3c014871f0e421c6408080bd05220cfc7fe80cb971a216205ec0a9196902ee24c80ad812a30d41478ca8803f11b400f847f009e105a054c101061e00a436a86d30db21c84375846d08fe139c8d382c30d0602a4058884507ba3caa055c08d0e3e1b5436986e90dd602ac23683a5015a02f432e849d0176031613c80c18cae0e1a05dcc2505a63082055c08d0e3e02ac06083a5015a123c05d40c18dd21bac1f69033017b02f41698c950522323a05ecc7f052231d205dc0ab092202ec1698c950526309205dcc7f05263082056cc7b05a6324a014c6eb0e3e21a401482a6815731e41698c908053034401484810dd61c7c434899101861c84485853d050e0a147574035806a02aa04ac291052630a201acc2918d61c7c39087190dd61bb404a8181040a075c0868034815731ac38f87210e3230a404a81811b1a075a054c0db0196037436a8296814b022c1364095812a317204dcca70133128465040978c4e30a40018c7501de125c8048ca30eb218ec7d88def19550256614817b18d5022e37580168113330461a8eaf20a6128c65a4087895e32ca040cc23185e18bc61b4077994e125c6514017802e2992034c0050291017e1ab8ab280af0ae41f5805f05ea340419c824f00ae058404582b480af0ae41f5805f05ea093c6808339010e015a02fc3eb010a025404d82b500af06bc0d5810a809701f40594017802e27a41fb915b00ae012c0d64057802e27a41fb915b000e022402f86b5001a001c00b89e900ae1cfc2e780891e3e06643848675072e32ec03b846d196a10f424886151869017e39f85cf1e3e1b5439990c90bd6043a02bc089001a0664811404b8696210c6c780ab0ab900de11e8130802f012c0898841000a005c01b814b212e17fc34e8437152d005e39f8d8f000e0014025811310821f440d6834b00ae004411e80170e6e176402f8ff50999017e409870901d21a5c51a8ac3159647545664017835a012c002811310820d2c02b805f002208f43e89155002e425a02fc057002208f40258005022621043e8805f02420d94569405f809606b402b855d00be191406586150321017e0d6804b0aba032c02b80111b1e017c17391d10459017e0d6804b0aba210c32280cb1f4646e202bc73f009606b42e68d3f08be1572029c5090e7e2d844218d8f0a8e3c3404c8f3b0275012e09c8bb0800f001c02580050699001e003804b8102017a003c05f000e15e402580530d3a0d1a029c57901b1012e02f80070af2003402580530e7e1c1436982cb00ae020c09c8a5512aa2c445a1812d06d5017e00385770dfa36a2025c6fd0e0a0224381886700be014c6c78bdb000e1bbc3698069012e02943a88a4d025a012c71a8f4e80972c9c5f4804b17f9)) (q (ReplayFast.packedGroup 6 0xa6249849f194600d465040238002003c36986e9050204ba00fc295001d000600f800f00460074390800105ee0bbc07b871f0e3200cc3028f0f19f5008e144800e8003003c00f803b031a022c37486eb000200a455a8a9908ce008c38f8719189a315c02880390c1500a6007801f0076063438f872100023f3c0f383bd0756022c00e8029189a3144625802d059a107c627910918a900a604586e90dd6008c3454001801e007c01d818d01161c7c39086e90dd607b401e80010052319c61d81cb0c9e010a014c721001e007c01d818d0e3e07b40458029007a1ba437586ed0482008c56d4001803a313462882d7000100f637486eb153215dc551403b8116007c007801d0e3e1c8438c86e90dd61bb41448de5007a0bdc4db803b0082313462882d7052a068c32f403b801e1bac376818d02a100e6375929a803f007c007803b195200fc65380470072328a023c493194d00fe07f86a6807700fc00f800f006a3284250904f194d00d600786eb24f9007e8d6851f001e03fc00e8c970dd214f401d828d003e19d463a8ca30502189c00182fd091a00d201dc00f195200ec650804f24f600fe24c8ca280771294654403981aa127c65040338dd21bac5e140238aee010a009c01717a9003e0198013001e007437480391866308c01d8c2d00460a6c61086750c4e0bf460c92b5092630ba01dc00f0072127c6194039801e222c00784ad0072126c65c40398dd611b40078013190e00cc38f8449256a3b3c9528c4718fa189c17e4033801e007464e84ad184d00a637486eb251a2f2a009c00f00521ba40098033070e3302019c27f194d004e00982cb0dd20292009c03904fe00cc00e800f002600a4390803f07523c24177803b09463abc88e8cb4807f00e413f8033003a004c01486e9007e3c2484783ab071a011c045818500b61b1c0248b8118ee107c633405b803a316c0bd8c6880931ba4363861f1825011e00e800f00c2327c6568c6103fe04a40448cc4807f00e413f8033003a003c0098ce100521c84177803b193e31fc64a8eaf011243c4662912f197d00ee374808b157100e600e8033005200e4150402d8dd21bb40168b7c8067004c13a81228027004c1388c28802700a401f8c3501161ba400e8c27001e30cc3638c13134e1bb400980f50e420a846108033222a090417b82ef197a3c24618908f071a14146158c1b05fe07fc08b4029807600a40078047009219043268cc1198a016c63f82711951016e36283010dd6128c65a846d256a136c5218c488093003c02380291d5e09fc03b40478052021a01dc029001e007464f8c9d184e190424b8c9a805300740148c27001e12bc64e4029801e00a401d86c30d8e330c326800f093a32e201dc029001e1bac05e849d095e32e46598fd50c9a11b495a805b1986136c6238c7d0602290a014c00f18661b1c007871f0e321ba4375860b1ab1003e007865d0046007436a86e9070e0a6c02381730092136c252806d09ce13cc01486830c9a025c01d836c80db12c46164049801e1974011801d0dd20a6c1c386d50dd611b4037851b0c9a14f407d80291e8a1a0a014c01d0e420bdc37490330a8600a2023c00f0dd20e7c2cd800f0b2249e2014c029034500ee00e849d06e6326c16b8c7a806730843108c2c805300740248c3f18760b3461e400f8052008c00e871f0e321ba401d86750c4e00cc6138c21008e30b42468c2f0a3618ec3208c3718464a7c03882fd0f5e3064403808501f6292c29e8c3109b6003c61283190b421812023cc21003a309c38f87210dd611b427984db10d20bdc60c8051012614d429b8767250a1ec406f929f063a308a019c0230066146c02384a700da31e2023c0230066146c03686e9004600ec33a86270066190425386eb008e320c94f8fb10eb2184c92e40338066020201dcc3518fe00ec0194087986a00fe13f8c28805300a40118081004600743758033184e30ac61782ff00ce1234616846d09ce13cc26d8c311832143401f80e705ae3e740fa8c1e8067007439086e90dd6129c24d8caf193611b427984db05ee311416b837302e600ca040cc21093631ea023c01d184e129c64c40298052011c36987190c761cd2038c7210a8214e444f80518dd6299456a4047986a00ee28d806d014d00a601c8c350052028a01cc6e90ce900b61208ac880531ba479886750071008e014802300b649ec016802300520a2c02d927b007332ec24d8c34805f3214644402d8cba1ba41c386d50da6401a014c023051600a40538c3480531294011828b014e30b2011c023194230a437589d32539008e2538c28803f1ba405a401d803e007401c803b004614a403684a518590076011803b1ebe110400e802d0a5201b489f86271e8a00bc18a80290e3e1b4c36c87210e321bac3768285051e4b7c038805110b218548ba83a502aa0b8c2768d8f027e32840018c8f18ea318c0eb80471a8101c61478ca7004600ec147852900da026401c403b805e00e432e86d50da61ba4060402f803e00ba01cc01f0159008e00f8023005f09e413b8c288047008c3748387005e0a3c1498ca8805f00bc00f903318520a4461a402f8046007c38f86e910ce00bc26880808047007c04a86d50da6194c0118ec6805f007c37486eb005d008e36a8f450d06007c38f86e90dd609e41378c37186a30848198023074a) (ReplayFast.packedGroup 6 0x3f1414886fd0e860eb40228001009201544e34053809e1c3c02f870f00b600048af80610a6e14542e687610dfa1d0c70e80450092014c02ac04f00da05ac246805480db060c0be81870c59014e00090308093013c0a980270dfa0124029406180020a7202cc0590d361614545405f8f2a016e33989da80a7014c02d805f059a126c753405f89363b2a02dc4a700a7016c02982cd091a34d202dcd1d059a34ca028c15300a2016c68e82d719a5016e02982d7091a3352029c48d1a3d0146253849b1d4e0b5c6e5404f8e1e0a547e240018002009e7e2828b0e1d00060008fc505221c3a000c6fd004e0bc41b88001009325b46c785eb01d900063a180011f8a1c3c14a8761075a0124339802706e225b483987950a6e09fc0e0922d0dfa457c07080c701920b2c6c7801b0e8617cc02783e9027e106c31581fb00a2044402d805f02a50146674811500a60144030806d02be11e4093406d80c211f4943406180aa05d40bd817080ab01542994053844e0c2492c8053065a045c3e487b1253e046423d81710a65013e01383711c81009e04e804f0e4617342e785cb05de2594013806d00c203ec3049073029d01b691985eb0c11018603085e91d52147c304406181be3b1483840278a1211b46f085090e1e363c37e87950c76075431b86411a4a03cc1c98026809f02746c786fd0e8625b42f585e900c2032416d804f1c2a018c3878fc50dfa19cc14a853d072e1e52031cfc5075a0f04024404f8ec2013a030c0df01f6487a027c96d0bd217ac6c786fd000a1d0c6f2860b0fde47cc07d82db0a7a027c0a68fc5009e0eb40b7404f82f2013c4b7405f83ea0caa02dc53314a20df40d089ae80b3161454e40538b0a295a028c585148a1a6c52a40498e86457c7e2800524be1c3c14a827f05160a4437e8d8f00a2014c2e684f30a6e14d430280330bd648b416d82f100b60fe402481f2809f17343438689049a1b8466488688093001402c804f057a012202dcfc500a2014c279870f05220a2c2e68d8f0dfa14dc29a87430c0a17ac16d82f11e4e497c88e81c315621c3c7e2829105160bc42e687430c0a48b42f5829524be17cc3438731049a023c278805b11b611f447340539f8a0014387829500a6475c14e405b8f260454278821f1c4a01560bf8d1280a7489c0b6810703f101463a18fed00e6487a027c20b020e3c347f6404b9b1e006a000c00101050126000852e808f00041184043800207aa020c0011bad00fe0009132807b00043d5403b8002362a01cc0010ea100d6000844280670004826402f80023c82016c00121b100a60008f50804f00043734025952630142c08be8803f16641334003802e000c10d8139001a067c012813d003d00960008003043604e439f808300ca1a7434d89b90b0e2a2a00fc5cf21aa130c78089cb22b6239437087b700aa40140f38689213e182415f85b28007000c2c18b108007281c000800d002e000c39f8083098e260a00dc0251c3e006c49b801f003700a4059800500522b945608bfb003600b4089834b10822d243e8834506c208f4013869b172900b6560802917f6019412d40298d2a00a2015c26913b900a6014800500362b8c0158b4700fa009c12c402b8036015c03d4029958219c411e80631582254c34a8b19022621043e88ff5168e0d2c03d40279ade190a011c3ab0b9a210c39f81a7139a25b41a985e90732037a00dc01b158200943b08022804b0094129401b802e0014011801b0272044c8198841004e004411e90af0fa2209c32c836102421b340ce87ea804f006c34a8027005226044e64029804a2862013c027003604e434e8025005226fc11b8a168053008c00d868f00122ffa00dc04b0036009450a897b004600a4089884710562f5c0048bfb17f2014c3188bf680532e4c34b825a804b166c56080b70b0a2f5a00dc01b000604e458c4023804a008c2be8bd88047009434a859500462ff2012c2e517e9008e2cb8e1f1429007e34a807e803b0004356401ba2be0034560400380360de409c800313f9006e1bc813900062db400d857f16e9006e1bc800302722db42bc87f31282067c2c3800913dd003e30c802b057e0d5c02f81591d0d00264e686190056006c2e6873f1e1e069c0dd824d004a037a001c379000a000c09c858315bd000e37a83790272067c00180090cd21c2c42087df12a63cdc11e858317ce29545078b4305624082004c011047a0014001866912a60d32001c0030cba0de40cf90231a463d14930400386f204e40cf86f50e1621043ef800312a63cdc11e8011001229745078b51056220f2004c379033e254c11e80111e6e048437a81390e16210440987df002e49a47b48d23054612cc7858009168e275c5a181991e0e2902004c6af1166109a001c379000a04e45768381033e066409b40018002003c37486eb0006002400e804f08da11cc7ea88eb1d8e09f40d6802f10cd00760018001001e1b5436986e90012007c00e8386803f000c007929700021b543698cb5091a32ec924801d84fa194a004c01f0007000c6518499004632a2001c00f0052329c07f801d192e000465586d30dd21bac01a851b19421294654828d050231d400192491e8a120416e8bc30c4e329422081ad0e0e4a7c28883ed0cf21ebc26d8c8f100e12e42ce801d192e1c7c369871918d6181400481ef05b5))) (q (q (ReplayFast.packedGroup 5 0x87200ac69b0d2a005c00e80150b961cfc016801b0031005600d80151666086c00a801d069625c200dc06b0036005409c80111f1a044a00dc01d002a0fdc01f82ec80332ccc00ac1ad002a00741278065046e40cc089884100d208f46b3846708ba196409087d11fea006434a8b3d125e178a00cc0650696007200ac065003a0d2c0348025002e019400e811310821f7c3e890330e1208dc00c83ab00ba006c00a812102660d8c1a08a0500623744726803d0505005602e83ab02e608dc2e8855906f21a9401080311c9a005408281650086117433a84d11ace3ba471c8243047e3a3c2ab806709b6220441a8dc70f0613bc08e84471dd500862e892a910fe1b84664401b9eae048401092a910ee1b8400d40218d4a00c477b8e4d02ca0d540cd87050736479a00dc6a50ba20c44664887f00623bdc1aa816703790066034835d004a005c81987090032030c06680cf01a222cc43b85450416249c33a801b009a00840884019805601a400b8065006a006400e82370ba2044c42087d11eae04847de402180ca044c42087d100d23d5c7fa8025107e011434a861d0042295a022c1250d2a18740108a10806b01a41ae8017004a0cd4032801d046e044c42087d1006211ac0158f5702424912015c59b0221009600b801d07ee385448582b7028d0076006869d003a2aea010c6f308b5007601280170be60084263801d005600d402281110b0a29ea022cd8f00360d1434a840106de035a01ac005002e17cc01084c700f2161453540258d2a0d22010c01d0c8e00141fc8039000a1a6c09c8011047a044c42087d1003a1a749098712803b007434a869d04ce161c550401d803a050c01081391576009400880339daa03c44e640258d3a008409c8cf50d2a008409c83ab000a3edc8198709090a100433a8f91154100864ef84c7043604f455883eb21aa3ea42a78f1501c611ac14e401d8ab2005a005c01d004a00740028af300160114019401d861600cc39f801d005e19b200ec0331b1e006c39f8a63006a008400e8b56806b00cc4ce800916fd007600e826c806730142be8be8804300145798bcb000e02e2005ca2914c6049400585cb004201245ab803516fa084401981d3156900ce1f480328093006c2e581251eae06848e787cf0faa08447f1879d16fa43140e882d500522ad2010c5f30041002e0058a28808b1cfc336802f097d009e1f480388003018c3b0804f004e1c3c7e2800100a60a4402d8795008a147c02a805101f602fc0244055954216144e34045809e1c3c3b0805300b61e547e28291004e0004754804501f614dc0288059138d0116027870f0ec2014c02d87950bfa) (ReplayFast.packedGroup 4 0xc005403380062a4a018c003061500ae001826c804b000c52640238006097a010c0031e81007e00189ac803b000c5f8401b80062e0200cc00314cd005e0018c08802b000c5ad401180062bea006cb7f0007003400d8017002a00440018019156200cc4c14019803600140a580030032003400d801d0042192400f83ab06a21d24208870502ce1c747ac87368043005c0088003001a0d4401086dd0dc23b542088843004600ec8e34021802e08f40088003022621043e881cf06c9007600b8003000a006c38290248023006c14e400d800600340088019003600141fc80390055004608988410fa2006c00c80108037008400e801b12e10076001811310821f4400c8021000a00741a64021872a00841248017002a160c4b589cc804300544c18021002e056c00180150b0606b4503896b046e40b2010c017002a01744c14019803200ac0128ab100421c1400140218032000c01086e1255200ac01885370ab900c600c8039002e174c38e860a8057005450340218032005c001804700420fdc4548146804b0fdc01c4021802e000c02380190552051a00cc01700061c144b8811310821f44002829d07ee00644548de7244e01d40208341069a0d8c09084708023001401b8010803b00445f680151475006e1a58002803315342a786e103fa)) (q (ReplayFast.packedGroup 3 0x1c018802b000600bc05083f70e7e342409e837e8007000c01d800f0006001401a800b0d2a00440068019003e00c4002800700960024011400b80161a5400d400f801e0052008c57d002d003e007800300761614019400f801a00c40158027000e174443f83e9005a00446d9803705620ae40078221002624ac26288790f9613bc0b18fa305e5004e37287450e020f82005c00700621744014802a800f00c4005800500061a740038035002600ac01080170aea0072010c0390e7e012c01280b90041008e01980230399004601580030d1e015c008403b8d2a007200ac00b002900de30b839c806b03a4005c6950007) (q (ReplayFast.packedGroup 1 0xc0008007001230742be80908013165c2c29288800f00040028003000e28442cb8bde800f16142be8a1e80070f0400140059f8a000a000c0010007) (ReplayFast.packedGroup 0 0xa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28316 : (runProg 6 (evenMask 217) (s28316,get4 s28316 0) p28316).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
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
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4553 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4661 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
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
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h36 h44 h46 h54 h64 h80 h84 h107 h108 h114 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u100 := (R u36 Z1818 36)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s28316 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3647,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u7 Z723 7),(R Z4862 u114 114),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1577 u63 63),(R Z5835 u120 120),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R Z2501 u108 108),Z7145,(R Z2501 u108 108),(R Z2501 u108 108)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4022,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1006 84),Z5233,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R (R Z1813 u100 100) u107 107),(R Z6410 u28 28),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨Z2764,(R Z7404 u80 80),Z2764,Z2764⟩⟩,⟨⟨(R u71 Z370 71),Z4283,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u7 Z1139 7),(R Z5458 u114 114),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z1976 u118 118),Z6771,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u121 Z3048 121),Z7824,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z557,(R Z4640 u120 120),Z557,Z557⟩,⟨(R Z1363 u28 28),(R Z5650 u120 120),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u44 Z2249 44),Z6896,(R u44 Z2249 44),(R u44 Z2249 44)⟩,Z3422⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3756,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z783,Z4887,Z783,Z783⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5974,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2576,(R Z7193 u80 80),Z2576,Z2576⟩⟩,⟨⟨Z293,Z4071,Z293,Z293⟩,⟨(R u84 Z1022 84),(R (R Z5282 u107 107) u120 120),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u36 Z1830 36),(R Z6538 u28 28),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨Z2825,Z7506,Z2825,Z2825⟩⟩,⟨⟨Z440,(R Z4387 u107 107),Z440,Z440⟩,⟨(R u71 Z1175 71),(R Z5494 u114 114),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2016 71),Z6800,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u126 Z3206 126)⟩,⟨⟨Z609,(R Z4700 u120 120),Z609,Z609⟩,⟨Z1393,(R Z5741 u114 114),Z1393,Z1393⟩,⟨(R (R Z2316 u46 46) u61 61),Z6931,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3469⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3859,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z882,(R Z4985 u114 114),Z882,Z882⟩,⟨Z1659,(R Z6062 u28 28),Z1659,Z1659⟩,⟨Z2649,Z7275,Z2649,Z2649⟩⟩,⟨⟨(R u7 Z317 7),Z4192,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1070,(R Z5324 u120 120),Z1070,Z1070⟩,⟨Z1898,Z6682,Z1898,Z1898⟩,⟨Z2884,Z7605,Z2884,Z2884⟩⟩,⟨⟨Z481,(R Z4448 u114 114),Z481,Z481⟩,⟨Z1235,(R Z5552 u107 107),Z1235,Z1235⟩,⟨(R (R Z2081 u100 100) u120 120),Z6837,(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,(R u127 (R u126 Z3294 126) 127)⟩,⟨⟨Z651,Z4777,Z651,Z651⟩,⟨(R u84 Z1440 84),(R Z5771 u120 120),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R Z2347 u125 125),Z6980,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3524⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3982,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z945 84),(R (R Z5044 u114 114) u120 120),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u36 Z1715 36),Z6226,(R u36 Z1715 36),(R u36 Z1715 36)⟩,⟨Z2668,Z7334,Z2668,Z2668⟩⟩,⟨⟨Z334,Z4227,Z334,Z334⟩,⟨Z1104,(R (R Z5387 u107 107) u120 120),Z1104,Z1104⟩,⟨Z1931,Z6741,Z1931,Z1931⟩,⟨(R u121 Z2961 121),(R Z7739 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z519,Z4582,Z519,Z519⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5608 u107 107),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2180,Z6872,Z2180,Z2180⟩,Z3357⟩,⟨⟨Z696,(R Z4817 u107 107),Z696,Z696⟩,⟨(R Z1498 u125 125),(R Z5800 u107 107),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R Z2426 u63 63),Z7054,(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3670,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u71 Z746 71),Z4866,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1585,(R Z5850 u120 120),Z1585,Z1585⟩,⟨(R (R Z2505 u80 80) u108 108),Z7156,(R (R Z2505 u80 80) u108 108),(R (R Z2505 u80 80) u108 108)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4036,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z1010 84),Z5258,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R Z1817 u107 107),Z6442,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z7437 u80 80),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4304 u120 120),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1146 7),(R Z5467 u114 114),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1986 7),(R Z6779 u80 80),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3071⟩,⟨⟨Z574,(R Z4663 u120 120),Z574,Z574⟩,⟨Z1372,(R Z5714 u120 120),Z1372,Z1372⟩,⟨(R u44 (R u36 Z2253 36) 44),Z6901,(R u44 (R u36 Z2253 36) 44),(R u44 (R u36 Z2253 36) 44)⟩,Z3428⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3784,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u1 Z817 1),(R Z4892 u114 114),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1633,(R Z5990 u28 28),Z1633,Z1633⟩,⟨Z2619,Z7203,Z2619,Z2619⟩⟩,⟨⟨Z298,(R Z4086 u107 107),Z298,Z298⟩,⟨Z1032,(R Z5292 u114 114),Z1032,Z1032⟩,⟨(R u36 Z1834 36),(R Z6562 u28 28),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R Z2849 u63 63),Z7547,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨Z456,(R Z4399 u114 114),Z456,Z456⟩,⟨Z1202,(R Z5500 u120 120),Z1202,Z1202⟩,⟨(R u71 Z2022 71),(R Z6808 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u127 Z3245 127)⟩,⟨⟨Z625,(R Z4722 u120 120),Z625,Z625⟩,⟨(R u84 Z1425 84),Z5748,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R Z2321 u61 61),(R Z6939 u80 80),(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3475⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3864,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z891 84),(R Z5009 u120 120),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u65 Z1689 65),Z6094,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2656,(R Z7296 u80 80),Z2656,Z2656⟩⟩,⟨⟨(R u71 Z321 71),Z4200,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1075,Z5350,Z1075,Z1075⟩,⟨Z1903,Z6714,Z1903,Z1903⟩,⟨(R u57 Z2940 57),(R Z7650 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z485,Z4515,Z485,Z485⟩,⟨(R u121 Z1265 121),(R Z5563 u120 120),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u57 Z2089 57),(R Z6845 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3317⟩,⟨⟨Z657,Z4782,Z657,Z657⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5776 u114 114) u120 120),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u126 Z2384 126),Z7002,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3547⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3996,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z952 84),Z5197,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1743,(R Z6306 u80 80),Z1743,Z1743⟩,⟨(R u36 Z2674 36),Z7340,(R u36 Z2674 36),(R u36 Z2674 36)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4243 u120 120),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1110,(R Z5400 u120 120),Z1110,Z1110⟩,⟨Z1952,Z6750,Z1952,Z1952⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7752 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z540,(R (R Z4599 u107 107) u114 114),Z540,Z540⟩,⟨Z1322,Z5615,Z1322,Z1322⟩,⟨Z2187,Z6884,Z2187,Z2187⟩,Z3376⟩,⟨⟨(R Z702 u80 80),Z4828,(R Z702 u80 80),(R Z702 u80 80)⟩,⟨(R u126 Z1535 126),(R (R Z5805 u107 107) u114 114),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u127 Z2435 127),Z7061,(R u127 Z2435 127),(R u127 Z2435 127)⟩,Z3609⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3733,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z770,(R (R Z4873 u107 107) u120 120),Z770,Z770⟩,⟨(R u127 Z1592 127),(R Z5858 u114 114),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R u121 Z2544 121),(R Z7173 u80 80),(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨Z269,Z4044,Z269,Z269⟩,⟨(R u84 Z1014 84),Z5266,(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R u36 Z1822 36),Z6462,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u62 (R u54 Z2780 54) 62),(R Z7454 u80 80),(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩⟩,⟨⟨(R u65 Z421 65),Z4319,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1161 71),(R (R Z5475 u107 107) u114 114),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1993 7),(R Z6785 u80 80),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3119⟩,⟨⟨(R (R Z594 u80 80) u108 108),(R Z4676 u114 114),(R (R Z594 u80 80) u108 108),(R (R Z594 u80 80) u108 108)⟩,⟨Z1377,(R (R Z5722 u107 107) u120 120),Z1377,Z1377⟩,⟨(R u44 (R u36 Z2257 36) 44),Z6910,(R u44 (R u36 Z2257 36) 44),(R u44 (R u36 Z2257 36) 44)⟩,Z3446⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3825,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u65 Z845 65),Z4933,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1643,Z6006,Z1643,Z1643⟩,⟨Z2634,Z7220,Z2634,Z2634⟩⟩,⟨⟨(R u7 Z306 7),(R Z4099 u114 114),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1049,(R Z5299 u114 114),Z1049,Z1049⟩,⟨(R u44 (R u36 Z1838 36) 44),Z6606,(R u44 (R u36 Z1838 36) 44),(R u44 (R u36 Z1838 36) 44)⟩,⟨Z2863,(R Z7588 u28 28),Z2863,Z2863⟩⟩,⟨⟨Z469,Z4416,Z469,Z469⟩,⟨(R u84 Z1209 84),(R Z5536 u114 114),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u36 Z2042 36),Z6818,(R u36 Z2042 36),(R u36 Z2042 36)⟩,(R u127 Z3257 127)⟩,⟨⟨Z632,(R Z4745 u114 114),Z632,Z632⟩,⟨(R u84 Z1431 84),(R (R Z5755 u107 107) u114 114),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2332,Z6958,Z2332,Z2332⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3881,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z904 84),(R Z5018 u120 120),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u65 Z1698 65),Z6126,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2660,(R Z7301 u80 80),Z2660,Z2660⟩⟩,⟨⟨(R u71 Z326 71),Z4213,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u54 Z1080 54),(R Z5370 u120 120),(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨Z1914,Z6720,Z1914,Z1914⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7691 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z489,(R Z4543 u120 120),Z489,Z489⟩,⟨(R u121 Z1274 121),(R Z5572 u114 114),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2119 121),Z6854,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3328⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4796 u120 120),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1476,(R Z5783 u120 120),Z1476,Z1476⟩,⟨(R u126 Z2391 126),Z7019,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3564⟩⟩,⟨⟨⟨Z141,Z4008,Z141,Z141⟩,⟨(R u84 Z998 84),(R Z5216 u114 114),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R (R Z1761 u100 100) u114 114),Z6354,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨(R u36 Z2683 36),Z7347,(R u36 Z2683 36),(R u36 Z2683 36)⟩⟩,⟨⟨(R u7 Z342 7),Z4259,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1125 u118 118),(R (R Z5405 u114 114) u120 120),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z1961,Z6756,Z1961,Z1961⟩,⟨(R u57 Z3020 57),Z7777,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z545 u107 107),(R (R Z4612 u107 107) u120 120),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1337,(R Z5623 u107 107),Z1337,Z1337⟩,⟨(R u44 Z2198 44),Z6888,(R u44 Z2198 44),(R u44 Z2198 44)⟩,Z3384⟩,⟨⟨(R u7 Z707 7),Z4836,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u126 Z1542 126),(R (R Z5814 u107 107) u120 120),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2449 u107 107),(R (R Z7072 u28 28) u80 80),(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3741,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z777,(R Z4880 u120 120),Z777,Z777⟩,⟨(R u127 Z1598 127),Z5954,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R u121 Z2551 121),Z7182,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨Z289,Z4060,Z289,Z289⟩,⟨(R u84 Z1018 84),Z5275,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u44 (R u36 Z1826 36) 44),Z6502,(R u44 (R u36 Z1826 36) 44),(R u44 (R u36 Z1826 36) 44)⟩,⟨(R u62 (R u54 Z2787 54) 62),(R Z7469 u80 80),(R u62 (R u54 Z2787 54) 62),(R u62 (R u54 Z2787 54) 62)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4347 u114 114),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1169 71),(R Z5482 u114 114),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2007 71),Z6794,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u126 Z3200 126)⟩,⟨⟨(R (R Z598 u80 80) u108 108),(R (R Z4684 u114 114) u120 120),(R (R Z598 u80 80) u108 108),(R (R Z598 u80 80) u108 108)⟩,⟨Z1389,(R Z5735 u120 120),Z1389,Z1389⟩,⟨(R u44 Z2261 44),Z6920,(R u44 Z2261 44),(R u44 Z2261 44)⟩,Z3452⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3837,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z856 65),(R Z4949 u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1655 u80 80),Z6030,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2644,(R Z7255 u28 28),Z2644,Z2644⟩⟩,⟨⟨(R u7 Z312 7),(R Z4111 u120 120),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1058,Z5305,Z1058,Z1058⟩,⟨Z1893,Z6634,Z1893,Z1893⟩,⟨(R u127 Z2868 127),(R Z7592 u28 28),(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨Z476,(R Z4435 u107 107),Z476,Z476⟩,⟨(R u84 Z1220 84),Z5544,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R (R Z2077 u100 100) u120 120),Z6831,(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,(R u127 (R Z3261 u125 125) 127)⟩,⟨⟨Z646,Z4773,Z646,Z646⟩,⟨(R u84 Z1435 84),Z5766,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R Z2342 u125 125),Z6965,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3939 u107 107),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z938 u20 20),(R Z5036 u114 114),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u65 Z1704 65),Z6162,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2664,(R Z7322 u28 28),Z2664,Z2664⟩⟩,⟨⟨(R u71 Z330 71),(R Z4219 u107 107),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u54 Z1089 54),(R Z5379 u120 120),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨Z1923,Z6729,Z1923,Z1923⟩,⟨(R u121 Z2953 121),Z7713,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z503,Z4559,Z503,Z503⟩,⟨(R u121 Z1280 121),(R Z5581 u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2136,Z6861,Z2136,Z2136⟩,Z3351⟩,⟨⟨Z685,Z4806,Z685,Z685⟩,⟨Z1487,(R (R Z5793 u107 107) u120 120),Z1487,Z1487⟩,⟨Z2401,(R Z7038 u80 80),Z2401,Z2401⟩,Z3574⟩⟩,⟨⟨⟨(R Z189 u100 100),(R Z4014 u107 107),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u84 Z1002 84),Z5224,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u36 Z1770 36),Z6370,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨Z2735,Z7370,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z363 71),Z4275,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1129,(R Z5412 u120 120),Z1129,Z1129⟩,⟨(R Z1971 u118 118),Z6762,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u57 Z3033 57),Z7800,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u44 Z550 44),(R Z4627 u114 114),(R u44 Z550 44),(R u44 Z550 44)⟩,⟨Z1341,(R Z5639 u114 114),Z1341,Z1341⟩,⟨(R u44 Z2245 44),Z6892,(R u44 Z2245 44),(R u44 Z2245 44)⟩,Z3390⟩,⟨⟨(R u7 Z716 7),(R Z4856 u120 120),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1547,(R Z5824 u114 114),Z1547,Z1547⟩,⟨Z2463,(R Z7097 u28 28),Z2463,Z2463⟩,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3649,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u7 Z725 7),Z4863,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1578 u63 63),(R (R Z5840 u114 114) u120 120),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R (R Z2502 u80 80) u108 108),Z7146,(R (R Z2502 u80 80) u108 108),(R (R Z2502 u80 80) u108 108)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4023,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1007 84),(R Z5241 u114 114),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R Z1814 u100 100),Z6418,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R Z2766 u118 118) u125 125),(R (R Z7413 u28 28) u80 80),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R Z386 u80 80),Z4284,(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R u7 Z1141 7),(R Z5461 u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1977,Z6772,Z1977,Z1977⟩,⟨(R u127 (R u121 Z3055 121) 127),Z7825,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R u44 Z559 44),Z4644,(R u44 Z559 44),(R u44 Z559 44)⟩,⟨(R Z1364 u28 28),(R Z5708 u107 107),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u44 (R u36 Z2250 36) 44),Z6898,(R u44 (R u36 Z2250 36) 44),(R u44 (R u36 Z2250 36) 44)⟩,Z3424⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3757,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z784,(R Z4889 u114 114),Z784,Z784⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5978,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u54 Z2579 54),(R Z7194 u80 80),(R u54 Z2579 54),(R u54 Z2579 54)⟩⟩,⟨⟨Z294,Z4079,Z294,Z294⟩,⟨Z1023,(R Z5283 u107 107),Z1023,Z1023⟩,⟨(R u36 Z1831 36),(R Z6542 u28 28),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2826,Z7515,Z2826,Z2826⟩⟩,⟨⟨Z446,(R Z4388 u107 107),Z446,Z446⟩,⟨Z1177,(R Z5495 u114 114),Z1177,Z1177⟩,⟨(R u71 Z2018 71),Z6804,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u126 Z3209 126)⟩,⟨⟨Z615,(R Z4711 u120 120),Z615,Z615⟩,⟨Z1421,(R Z5744 u120 120),Z1421,Z1421⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6934 u80 80),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3470⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3860,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z884,(R Z4988 u120 120),Z884,Z884⟩,⟨(R u1 Z1663 1),Z6070,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2651,Z7276,Z2651,Z2651⟩⟩,⟨⟨(R u71 Z318 71),Z4194,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1072,Z5329,Z1072,Z1072⟩,⟨Z1899,Z6686,Z1899,Z1899⟩,⟨Z2885,Z7613,Z2885,Z2885⟩⟩,⟨⟨Z482,Z4455,Z482,Z482⟩,⟨(R u57 Z1239 57),(R (R Z5553 u107 107) u114 114),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2082 u100 100) u120 120),(R Z6840 u28 28),(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,(R u126 Z3302 126)⟩,⟨⟨Z652,(R Z4778 u114 114),Z652,Z652⟩,⟨Z1443,Z5772,Z1443,Z1443⟩,⟨(R u126 Z2377 126),Z6985,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3525⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3983,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z947 84),(R Z5045 u114 114),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u36 Z1723 36),(R Z6254 u28 28),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u36 Z2669 36),Z7336,(R u36 Z2669 36),(R u36 Z2669 36)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4231 u114 114),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1105,(R Z5391 u114 114),Z1105,Z1105⟩,⟨(R u54 Z1934 54),Z6743,(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u121 Z2962 121),(R Z7741 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z520,Z4584,Z520,Z520⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5610,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R Z2183 u108 108),Z6875,(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3372⟩,⟨⟨(R Z699 u80 80),Z4819,(R Z699 u80 80),(R Z699 u80 80)⟩,⟨(R Z1499 u125 125),(R (R Z5802 u107 107) u114 114),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2427 u63 63),Z7056,(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3689,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u71 Z748 71),(R Z4869 u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u127 Z1586 127),(R (R Z5854 u114 114) u120 120),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R (R Z2506 u80 80) u108 108),Z7158,(R (R Z2506 u80 80) u108 108),(R (R Z2506 u80 80) u108 108)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4038 u120 120),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z1011 84),(R Z5259 u107 107),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R u36 Z1819 36),Z6446,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R Z2771 u125 125),(R (R Z7446 u28 28) u80 80),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u1 Z398 1),Z4308,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1148 7),(R Z5470 u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1987 7),(R Z6782 u80 80),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,⟨⟨Z580,Z4666,Z580,Z580⟩,⟨Z1373,Z5715,Z1373,Z1373⟩,⟨(R u44 Z2254 44),Z6903,(R u44 Z2254 44),(R u44 Z2254 44)⟩,Z3441⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3789,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u1 Z823 1),(R Z4895 u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1634,Z5994,Z1634,Z1634⟩,⟨Z2620,Z7204,Z2620,Z2620⟩⟩,⟨⟨(R u7 Z302 7),(R Z4087 u107 107),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1038,(R Z5295 u120 120),Z1038,Z1038⟩,⟨(R u44 (R u36 Z1835 36) 44),(R Z6566 u28 28),(R u44 (R u36 Z1835 36) 44),(R u44 (R u36 Z1835 36) 44)⟩,⟨(R Z2850 u63 63),(R Z7568 u28 28),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨Z457,(R Z4400 u114 114),Z457,Z457⟩,⟨(R Z1203 u20 20),(R Z5503 u120 120),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u71 Z2023 71),Z6810,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u127 Z3246 127)⟩,⟨⟨Z628,(R Z4723 u120 120),Z628,Z628⟩,⟨(R u84 Z1428 84),(R Z5750 u120 120),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2323,Z6947,Z2323,Z2323⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3866,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z892 84),(R Z5012 u107 107),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u65 Z1692 65),(R Z6110 u80 80),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2657,(R (R Z7297 u28 28) u80 80),Z2657,Z2657⟩⟩,⟨⟨(R u71 Z322 71),Z4203,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1076,(R Z5364 u107 107),Z1076,Z1076⟩,⟨Z1905,(R Z6716 u80 80),Z1905,Z1905⟩,⟨(R u57 Z2941 57),Z7660,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z486,Z4523,Z486,Z486⟩,⟨(R u121 Z1268 121),(R Z5566 u114 114),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u57 Z2095 57),(R Z6846 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3319⟩,⟨⟨Z663,Z4789,Z663,Z663⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5777 u114 114),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u126 Z2386 126),Z7009,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3548⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3998,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z958,(R Z5199 u107 107),Z958,Z958⟩,⟨Z1756,(R (R Z6310 u28 28) u80 80),Z1756,Z1756⟩,⟨Z2677,Z7341,Z2677,Z2677⟩⟩,⟨⟨(R u7 Z339 7),Z4246,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1114,Z5401,Z1114,Z1114⟩,⟨Z1954,Z6753,Z1954,Z1954⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7757 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R Z541 u107 107),(R (R Z4600 u107 107) u114 114),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨Z1326,(R Z5618 u107 107),Z1326,Z1326⟩,⟨(R Z2188 u108 108),Z6885,(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3378⟩,⟨⟨Z703,(R Z4829 u107 107),Z703,Z703⟩,⟨(R u126 Z1536 126),(R (R Z5808 u107 107) u120 120),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u127 Z2437 127),Z7062,(R u127 Z2437 127),(R u127 Z2437 127)⟩,Z3611⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3735,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z771,(R Z4874 u107 107),Z771,Z771⟩,⟨(R u127 Z1594 127),(R (R Z5860 u114 114) u120 120),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u121 Z2547 121),Z7176,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z270,Z4055,Z270,Z270⟩,⟨(R u84 Z1015 84),(R Z5268 u107 107),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R u44 (R u36 Z1823 36) 44),Z6466,(R u44 (R u36 Z1823 36) 44),(R u44 (R u36 Z1823 36) 44)⟩,⟨(R u62 (R u54 Z2781 54) 62),(R Z7461 u80 80),(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩⟩,⟨⟨(R u65 Z422 65),Z4327,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1163 71),(R Z5476 u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1995 7),(R Z6786 u80 80),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R Z3120 u108 108)⟩,⟨⟨(R (R Z595 u80 80) u108 108),(R Z4679 u114 114),(R (R Z595 u80 80) u108 108),(R (R Z595 u80 80) u108 108)⟩,⟨Z1379,(R Z5726 u114 114),Z1379,Z1379⟩,⟨(R u44 Z2258 44),(R Z6917 u80 80),(R u44 Z2258 44),(R u44 Z2258 44)⟩,Z3447⟩⟩,⟨⟨⟨Z35,Z3830,Z35,Z35⟩,⟨(R u65 Z847 65),(R Z4934 u120 120),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1650,Z6010,Z1650,Z1650⟩,⟨Z2635,Z7227,Z2635,Z2635⟩⟩,⟨⟨(R u7 Z308 7),(R Z4100 u114 114),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1053,(R (R Z5300 u114 114) u120 120),Z1053,Z1053⟩,⟨Z1871,Z6610,Z1871,Z1871⟩,⟨Z2864,(R Z7589 u28 28),Z2864,Z2864⟩⟩,⟨⟨Z470,Z4429,Z470,Z470⟩,⟨Z1210,(R Z5539 u120 120),Z1210,Z1210⟩,⟨Z2054,Z6821,Z2054,Z2054⟩,(R u127 (R Z3258 u125 125) 127)⟩,⟨⟨Z635,Z4747,Z635,Z635⟩,⟨Z1432,(R Z5757 u107 107),Z1432,Z1432⟩,⟨Z2334,Z6959,Z2334,Z2334⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3898,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z907,Z5019,Z907,Z907⟩,⟨(R u65 Z1700 65),(R Z6130 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2661,Z7313,Z2661,Z2661⟩⟩,⟨⟨(R u71 Z327 71),Z4215,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1082,(R Z5373 u107 107),Z1082,Z1082⟩,⟨Z1919,Z6723,Z1919,Z1919⟩,⟨(R u121 Z2949 121),(R Z7695 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z490,(R Z4553 u107 107),Z490,Z490⟩,⟨(R u121 Z1276 121),(R Z5573 u114 114),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2126 121),Z6856,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3333⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4797,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1481,Z5784,Z1481,Z1481⟩,⟨(R u126 Z2393 126),Z7025,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3566⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4010,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z999 84),Z5218,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R (R Z1762 u100 100) u114 114),Z6358,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R u84 Z2701 84),(R Z7356 u28 28),(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨(R u7 Z343 7),Z4260,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1126 u118 118),(R Z5406 u114 114),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z1963,Z6757,Z1963,Z1963⟩,⟨(R u57 Z3021 57),Z7780,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z546,(R Z4614 u107 107),Z546,Z546⟩,⟨Z1338,(R Z5629 u120 120),Z1338,Z1338⟩,⟨Z2207,Z6889,Z2207,Z2207⟩,Z3385⟩,⟨⟨(R u7 Z710 7),Z4849,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u126 Z1544 126),(R Z5817 u114 114),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2454,(R Z7073 u80 80),Z2454,Z2454⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3750,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z779,(R Z4883 u114 114),Z779,Z779⟩,⟨Z1600,Z5962,Z1600,Z1600⟩,⟨(R Z2556 u114 114),(R Z7188 u80 80),(R Z2556 u114 114),(R Z2556 u114 114)⟩⟩,⟨⟨Z290,Z4063,Z290,Z290⟩,⟨(R u84 Z1019 84),(R Z5278 u107 107),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u44 (R u36 Z1827 36) 44),Z6506,(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,⟨(R u62 (R u54 Z2789 54) 62),(R Z7472 u80 80),(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨(R u65 Z430 65),Z4371,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1171 71),(R Z5485 u120 120),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2010 71),Z6795,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u126 Z3202 126)⟩,⟨⟨Z599,(R Z4687 u114 114),Z599,Z599⟩,⟨Z1390,(R Z5738 u114 114),Z1390,Z1390⟩,⟨(R u44 (R u36 Z2262 36) 44),(R Z6922 u28 28),(R u44 (R u36 Z2262 36) 44),(R u44 (R u36 Z2262 36) 44)⟩,Z3454⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3841,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z859,Z4950,Z859,Z859⟩,⟨(R Z1656 u80 80),Z6046,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2645,Z7265,Z2645,Z2645⟩⟩,⟨⟨(R u7 Z314 7),Z4116,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1062,(R Z5307 u120 120),Z1062,Z1062⟩,⟨Z1894,Z6646,Z1894,Z1894⟩,⟨(R u127 Z2869 127),(R Z7594 u28 28),(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨Z478,Z4439,Z478,Z478⟩,⟨Z1222,(R Z5545 u114 114),Z1222,Z1222⟩,⟨(R Z2078 u100 100),Z6832,(R Z2078 u100 100),(R Z2078 u100 100)⟩,(R u127 (R Z3263 u125 125) 127)⟩,⟨⟨Z647,Z4774,Z647,Z647⟩,⟨Z1436,(R Z5768 u114 114),Z1436,Z1436⟩,⟨(R Z2344 u125 125),(R Z6972 u28 28),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3974,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z940 u20 20),Z5038,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1706,Z6190,Z1706,Z1706⟩,⟨Z2665,Z7325,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z331 71),(R Z4220 u107 107),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u54 Z1092 54),Z5380,(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨Z1924,Z6731,Z1924,Z1924⟩,⟨(R u121 Z2955 121),Z7716,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z514,(R Z4567 u114 114),Z514,Z514⟩,⟨Z1282,(R Z5584 u120 120),Z1282,Z1282⟩,⟨(R u44 Z2151 44),Z6864,(R u44 Z2151 44),(R u44 Z2151 44)⟩,Z3352⟩,⟨⟨Z686,(R Z4807 u114 114),Z686,Z686⟩,⟨(R Z1495 u125 125),(R Z5794 u107 107),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2402,(R Z7043 u28 28),Z2402,Z2402⟩,Z3579⟩⟩,⟨⟨⟨Z194,(R Z4016 u107 107),Z194,Z194⟩,⟨(R u84 Z1003 84),(R Z5226 u107 107),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R u36 Z1771 36),Z6374,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨Z2757,Z7377,Z2757,Z2757⟩⟩,⟨⟨(R u71 Z364 71),Z4276,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1132 7),Z5413,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z1973 u118 118),(R Z6764 u80 80),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u57 Z3034 57),Z7801,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z551,(R Z4628 u114 114),Z551,Z551⟩,⟨Z1355,(R (R Z5640 u114 114) u120 120),Z1355,Z1355⟩,⟨(R u44 Z2246 44),Z6893,(R u44 Z2246 44),(R u44 Z2246 44)⟩,Z3412⟩,⟨⟨(R u7 Z719 7),Z4857,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1553,(R (R Z5825 u114 114) u120 120),Z1553,Z1553⟩,⟨(R u44 Z2472 44),Z7112,(R u44 Z2472 44),(R u44 Z2472 44)⟩,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3651,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u71 Z742 71),Z4864,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1579 u63 63),(R Z5841 u114 114),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R (R Z2503 u80 80) u108 108),Z7147,(R (R Z2503 u80 80) u108 108),(R (R Z2503 u80 80) u108 108)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4024,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z1008 84),(R Z5244 u120 120),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R (R Z1815 u100 100) u107 107),Z6422,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z7416 u80 80),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨Z387,(R Z4291 u114 114),Z387,Z387⟩,⟨(R u7 Z1143 7),(R Z5464 u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1981 7),Z6773,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u127 (R u121 Z3057 121) 127),Z7832,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R u44 Z561 44),(R Z4651 u114 114),(R u44 Z561 44),(R u44 Z561 44)⟩,⟨Z1368,Z5710,Z1368,Z1368⟩,⟨(R u44 (R u36 Z2251 36) 44),Z6899,(R u44 (R u36 Z2251 36) 44),(R u44 (R u36 Z2251 36) 44)⟩,Z3425⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3763,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z811,(R Z4890 u114 114),Z811,Z811⟩,⟨(R (R Z1630 u30 30) u64 64),Z5982,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R Z2584 u58 58),(R Z7195 u80 80),(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨Z295,Z4083,Z295,Z295⟩,⟨Z1025,(R Z5286 u114 114),Z1025,Z1025⟩,⟨(R u44 (R u36 Z1832 36) 44),(R Z6546 u28 28),(R u44 (R u36 Z1832 36) 44),(R u44 (R u36 Z1832 36) 44)⟩,⟨(R Z2847 u63 63),(R Z7529 u28 28),(R Z2847 u63 63),(R Z2847 u63 63)⟩⟩,⟨⟨Z452,Z4391,Z452,Z452⟩,⟨Z1182,(R (R Z5496 u114 114) u120 120),Z1182,Z1182⟩,⟨(R u71 Z2019 71),Z6806,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩,⟨⟨Z620,(R Z4712 u120 120),Z620,Z620⟩,⟨(R u84 Z1422 84),Z5745,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R Z2319 u46 46) u61 61),(R (R Z6936 u28 28) u80 80),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3471⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3861,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z885 u20 20),(R Z5003 u107 107),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u1 Z1666 1),Z6074,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2652,(R Z7293 u80 80),Z2652,Z2652⟩⟩,⟨⟨(R u71 Z319 71),Z4196,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1073,(R Z5337 u120 120),Z1073,Z1073⟩,⟨Z1900,Z6710,Z1900,Z1900⟩,⟨Z2888,Z7616,Z2888,Z2888⟩⟩,⟨⟨Z483,(R Z4459 u120 120),Z483,Z483⟩,⟨(R u57 Z1242 57),(R (R Z5556 u107 107) u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2083,(R Z6841 u28 28),Z2083,Z2083⟩,(R u126 Z3303 126)⟩,⟨⟨Z653,Z4780,Z653,Z653⟩,⟨Z1447,(R Z5774 u114 114),Z1447,Z1447⟩,⟨(R u126 Z2380 126),(R Z6995 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3545⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3984,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z948 84),(R Z5051 u120 120),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u36 Z1724 36),Z6262,(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨Z2671,Z7337,Z2671,Z2671⟩⟩,⟨⟨(R u7 Z336 7),(R Z4232 u114 114),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1107,(R Z5394 u120 120),Z1107,Z1107⟩,⟨Z1937,Z6746,Z1937,Z1937⟩,⟨(R u121 Z2963 121),(R Z7743 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z522,(R Z4594 u107 107),Z522,Z522⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5611 u114 114),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R Z2185 u108 108),Z6876,(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3373⟩,⟨⟨(R Z700 u80 80),(R Z4820 u114 114),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨(R u126 Z1530 126),(R (R Z5803 u107 107) u114 114),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2429,Z7057,Z2429,Z2429⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3696,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u71 Z749 71),(R (R Z4870 u107 107) u114 114),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u127 Z1588 127),(R Z5855 u114 114),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R u57 Z2509 57),Z7165,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z247,(R Z4039 u120 120),Z247,Z247⟩,⟨(R u84 Z1012 84),(R Z5262 u114 114),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u44 (R u36 Z1820 36) 44),Z6450,(R u44 (R u36 Z1820 36) 44),(R u44 (R u36 Z1820 36) 44)⟩,⟨(R u62 (R u54 Z2774 54) 62),(R (R Z7447 u28 28) u80 80),(R u62 (R u54 Z2774 54) 62),(R u62 (R u54 Z2774 54) 62)⟩⟩,⟨⟨(R u65 Z415 65),Z4315,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u7 Z1149 7),Z5471,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1990 7),(R (R Z6783 u28 28) u80 80),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3115⟩,⟨⟨Z586,Z4668,Z586,Z586⟩,⟨Z1375,(R Z5718 u107 107),Z1375,Z1375⟩,⟨(R u44 Z2255 44),Z6905,(R u44 Z2255 44),(R u44 Z2255 44)⟩,Z3443⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3823,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z840 65),(R Z4898 u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1637,Z5998,Z1637,Z1637⟩,⟨Z2623,Z7208,Z2623,Z2623⟩⟩,⟨⟨(R u7 Z304 7),Z4091,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1044,Z5296,Z1044,Z1044⟩,⟨(R u44 (R u36 Z1836 36) 44),Z6594,(R u44 (R u36 Z1836 36) 44),(R u44 (R u36 Z1836 36) 44)⟩,⟨(R Z2851 u63 63),(R Z7578 u28 28),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z459,(R Z4411 u120 120),Z459,Z459⟩,⟨(R Z1205 u20 20),(R Z5506 u120 120),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2030,Z6811,Z2030,Z2030⟩,(R u127 Z3254 127)⟩,⟨⟨Z629,(R Z4724 u120 120),Z629,Z629⟩,⟨(R u84 Z1429 84),(R Z5753 u107 107),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2325,Z6950,Z2325,Z2325⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3868,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z901 84),(R Z5015 u114 114),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u65 Z1694 65),Z6114,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2658,(R Z7298 u80 80),Z2658,Z2658⟩⟩,⟨⟨(R u71 Z324 71),Z4211,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1077,Z5365,Z1077,Z1077⟩,⟨Z1909,Z6717,Z1909,Z1909⟩,⟨(R u57 Z2946 57),Z7668,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z487,(R Z4532 u114 114),Z487,Z487⟩,⟨(R u121 Z1270 121),Z5568,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2115 121),Z6848,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3323⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4790 u107 107),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5780 u120 120),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u126 Z2388 126),Z7016,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3550⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3999,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z969,(R Z5202 u114 114),Z969,Z969⟩,⟨(R (R Z1759 u100 100) u114 114),(R Z6322 u80 80),(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨(R u36 Z2678 36),Z7342,(R u36 Z2678 36),(R u36 Z2678 36)⟩⟩,⟨⟨(R u7 Z340 7),Z4248,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1119,(R Z5403 u114 114),Z1119,Z1119⟩,⟨Z1955,(R Z6754 u28 28),Z1955,Z1955⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7761 u28 28),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R Z543 u107 107),(R Z4608 u107 107),(R Z543 u107 107),(R Z543 u107 107)⟩,⟨Z1328,(R (R Z5619 u107 107) u114 114),Z1328,Z1328⟩,⟨(R u44 Z2194 44),(R Z6886 u80 80),(R u44 Z2194 44),(R u44 Z2194 44)⟩,Z3380⟩,⟨⟨(R Z704 u80 80),Z4831,(R Z704 u80 80),(R Z704 u80 80)⟩,⟨(R u126 Z1539 126),(R (R Z5811 u107 107) u120 120),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u127 Z2441 127),(R Z7068 u80 80),(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3612⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3737,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z773,(R Z4877 u114 114),Z773,Z773⟩,⟨(R u127 Z1595 127),(R Z5866 u120 120),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u121 Z2548 121),Z7179,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z287,Z4056,Z287,Z287⟩,⟨(R u84 Z1016 84),(R Z5271 u114 114),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u36 Z1824 36),Z6486,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u62 (R u54 Z2783 54) 62),(R Z7463 u80 80),(R u62 (R u54 Z2783 54) 62),(R u62 (R u54 Z2783 54) 62)⟩⟩,⟨⟨(R u65 Z424 65),Z4339,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1165 71),(R (R Z5478 u107 107) u120 120),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1996 7),(R Z6788 u80 80),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R Z3121 u108 108)⟩,⟨⟨(R Z596 u108 108),(R Z4680 u114 114),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1385,(R Z5729 u120 120),Z1385,Z1385⟩,⟨(R u44 (R u36 Z2259 36) 44),Z6918,(R u44 (R u36 Z2259 36) 44),(R u44 (R u36 Z2259 36) 44)⟩,Z3449⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3833,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z849 65),Z4941,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1653 u80 80),Z6022,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2640,Z7241,Z2640,Z2640⟩⟩,⟨⟨(R u7 Z309 7),Z4107,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1054,(R Z5301 u114 114),Z1054,Z1054⟩,⟨Z1873,Z6622,Z1873,Z1873⟩,⟨(R u127 Z2865 127),(R Z7590 u28 28),(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨Z472,Z4431,Z472,Z472⟩,⟨(R u84 Z1213 84),Z5540,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2058,Z6822,Z2058,Z2058⟩,(R u127 (R Z3259 u125 125) 127)⟩,⟨⟨Z637,(R Z4748 u120 120),Z637,Z637⟩,⟨Z1433,(R (R Z5758 u107 107) u120 120),Z1433,Z1433⟩,⟨Z2336,(R Z6961 u28 28),Z2336,Z2336⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3907,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z915 u114 114),(R (R Z5023 u107 107) u114 114),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R u65 Z1701 65),Z6134,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2662,Z7314,Z2662,Z2662⟩⟩,⟨⟨(R u71 Z328 71),Z4216,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u54 Z1086 54),Z5375,(R u54 Z1086 54),(R u54 Z1086 54)⟩,⟨Z1920,Z6724,Z1920,Z1920⟩,⟨(R u121 Z2951 121),Z7698,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z491,(R Z4554 u107 107),Z491,Z491⟩,⟨(R u121 Z1277 121),(R (R Z5574 u114 114) u120 120),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2128 121),Z6858,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3339⟩,⟨⟨Z683,Z4803,Z683,Z683⟩,⟨Z1484,(R Z5786 u120 120),Z1484,Z1484⟩,⟨(R u126 Z2394 126),Z7026,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3569⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4011,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z1000 84),(R Z5219 u120 120),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R Z1763 u114 114),(R Z6362 u28 28),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R (R (R Z2713 u100 100) u114 114) u120 120),(R Z7360 u28 28),(R (R (R Z2713 u100 100) u114 114) u120 120),(R (R (R Z2713 u100 100) u114 114) u120 120)⟩⟩,⟨⟨(R u7 Z344 7),Z4263,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1127 u118 118),(R Z5409 u120 120),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z1965,Z6759,Z1965,Z1965⟩,⟨(R u57 Z3022 57),Z7785,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z547,(R Z4616 u107 107),Z547,Z547⟩,⟨Z1339,(R Z5632 u114 114),Z1339,Z1339⟩,⟨(R u44 Z2243 44),Z6890,(R u44 Z2243 44),(R u44 Z2243 44)⟩,Z3386⟩,⟨⟨(R u7 Z713 7),Z4852,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u126 Z1545 126),(R Z5820 u120 120),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u44 Z2459 44),(R Z7075 u80 80),(R u44 Z2459 44),(R u44 Z2459 44)⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3752,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z780,Z4884,Z780,Z780⟩,⟨Z1606,Z5966,Z1606,Z1606⟩,⟨(R u54 Z2567 54),(R Z7191 u80 80),(R u54 Z2567 54),(R u54 Z2567 54)⟩⟩,⟨⟨Z291,Z4067,Z291,Z291⟩,⟨(R u84 Z1020 84),(R (R Z5279 u107 107) u114 114),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u36 Z1828 36),Z6514,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u62 (R u54 Z2790 54) 62),(R Z7477 u80 80),(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨(R u65 Z431 65),Z4379,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z1172 71),(R Z5488 u114 114),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2012 71),Z6798,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u126 Z3203 126)⟩,⟨⟨Z602,(R Z4688 u114 114),Z602,Z602⟩,⟨Z1391,(R Z5739 u114 114),Z1391,Z1391⟩,⟨Z2295,Z6925,Z2295,Z2295⟩,Z3456⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3854,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z864,(R Z4963 u120 120),Z864,Z864⟩,⟨(R Z1657 u80 80),Z6054,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2646,Z7272,Z2646,Z2646⟩⟩,⟨⟨(R u7 Z315 7),Z4190,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1064,Z5308,Z1064,Z1064⟩,⟨Z1895,Z6650,Z1895,Z1895⟩,⟨(R Z2874 u120 120),(R Z7595 u28 28),(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨Z479,Z4443,Z479,Z479⟩,⟨(R u84 Z1225 84),(R Z5548 u120 120),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R (R Z2079 u100 100) u120 120),Z6833,(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,(R u127 (R u126 Z3291 126) 127)⟩,⟨⟨Z649,(R Z4775 u107 107),Z649,Z649⟩,⟨(R u84 Z1437 84),Z5769,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R Z2345 u125 125),Z6975,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3521⟩⟩,⟨⟨⟨Z87,Z3975,Z87,Z87⟩,⟨(R Z942 u20 20),(R Z5042 u114 114),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1712,(R Z6194 u28 28),Z1712,Z1712⟩,⟨Z2666,Z7332,Z2666,Z2666⟩⟩,⟨⟨(R u71 Z332 71),Z4223,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u54 Z1095 54),(R Z5383 u107 107),(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨Z1925,(R Z6733 u80 80),Z1925,Z1925⟩,⟨(R u121 Z2956 121),Z7721,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z515,Z4576,Z515,Z515⟩,⟨Z1288,(R Z5602 u114 114),Z1288,Z1288⟩,⟨(R (R Z2161 u46 46) u58 58),Z6866,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3353⟩,⟨⟨Z687,Z4811,Z687,Z687⟩,⟨(R Z1496 u125 125),(R (R Z5796 u107 107) u114 114),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2423,Z7046,Z2423,Z2423⟩,Z3589⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4019,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1004 84),(R Z5229 u114 114),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u36 Z1773 36),Z6382,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2758,Z7378,Z2758,Z2758⟩⟩,⟨⟨(R u71 Z366 71),(R Z4278 u107 107),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1135 7),(R Z5415 u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z1974 u118 118),Z6767,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u127 (R u121 Z3045 121) 127),Z7810,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R u44 Z553 44),Z4636,(R u44 Z553 44),(R u44 Z553 44)⟩,⟨Z1358,(R Z5641 u114 114),Z1358,Z1358⟩,⟨(R u44 (R u36 Z2247 36) 44),Z6894,(R u44 (R u36 Z2247 36) 44),(R u44 (R u36 Z2247 36) 44)⟩,Z3413⟩,⟨⟨(R u7 Z720 7),(R Z4859 u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1554,(R Z5826 u114 114),Z1554,Z1554⟩,⟨Z2482,Z7126,Z2482,Z2482⟩,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3663,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u71 Z745 71),(R Z4865 u120 120),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u127 Z1583 127),(R Z5847 u120 120),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R Z2504 u80 80),Z7153,(R Z2504 u80 80),(R Z2504 u80 80)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4028 u114 114),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z1009 84),Z5245,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R (R Z1816 u100 100) u107 107),Z6430,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z7427 u80 80),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4303 u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1145 7),Z5466,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1984 7),Z6777,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u44 Z564 44),(R Z4661 u120 120),(R u44 Z564 44),(R u44 Z564 44)⟩,⟨Z1370,(R Z5711 u114 114),Z1370,Z1370⟩,⟨(R u44 Z2252 44),Z6900,(R u44 Z2252 44),(R u44 Z2252 44)⟩,Z3427⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3776,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u1 Z814 1),(R (R Z4891 u114 114) u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5986,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2613,(R Z7200 u80 80),Z2613,Z2613⟩⟩,⟨⟨Z296,Z4084,Z296,Z296⟩,⟨Z1028,(R Z5289 u120 120),Z1028,Z1028⟩,⟨(R u44 (R u36 Z1833 36) 44),(R Z6550 u28 28),(R u44 (R u36 Z1833 36) 44),(R u44 (R u36 Z1833 36) 44)⟩,⟨Z2848,Z7539,Z2848,Z2848⟩⟩,⟨⟨Z453,Z4396,Z453,Z453⟩,⟨Z1197,(R Z5497 u114 114),Z1197,Z1197⟩,⟨(R u71 Z2021 71),Z6807,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u127 Z3242 127)⟩,⟨⟨Z621,(R Z4721 u120 120),Z621,Z621⟩,⟨Z1423,(R Z5747 u120 120),Z1423,Z1423⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6937 u80 80),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3472⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3862,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z887 u20 20),(R Z5006 u114 114),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u1 Z1672 1),Z6082,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2655,(R Z7295 u80 80),Z2655,Z2655⟩⟩,⟨⟨(R u71 Z320 71),Z4199,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1074,(R Z5349 u120 120),Z1074,Z1074⟩,⟨Z1902,Z6713,Z1902,Z1902⟩,⟨Z2897,Z7636,Z2897,Z2897⟩⟩,⟨⟨Z484,Z4462,Z484,Z484⟩,⟨(R u57 Z1248 57),(R Z5560 u114 114),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2086 57),(R Z6843 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u126 Z3306 126)⟩,⟨⟨Z654,(R Z4781 u120 120),Z654,Z654⟩,⟨Z1461,(R Z5775 u114 114),Z1461,Z1461⟩,⟨(R u126 Z2382 126),(R Z6999 u28 28),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3546⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3988,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z950 84),(R Z5054 u120 120),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u36 Z1726 36),(R Z6294 u80 80),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u36 Z2672 36),Z7338,(R u36 Z2672 36),(R u36 Z2672 36)⟩⟩,⟨⟨(R u7 Z337 7),Z4236,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1108,(R Z5397 u114 114),Z1108,Z1108⟩,⟨Z1951,(R Z6749 u80 80),Z1951,Z1951⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7749 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z525,(R Z4595 u107 107),Z525,Z525⟩,⟨Z1317,(R Z5614 u120 120),Z1317,Z1317⟩,⟨(R Z2186 u108 108),Z6881,(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3375⟩,⟨⟨(R Z701 u80 80),(R Z4823 u120 120),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨(R u126 Z1533 126),(R (R (R Z5804 u107 107) u114 114) u120 120),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u127 Z2430 127),(R Z7058 u28 28),(R u127 Z2430 127),(R u127 Z2430 127)⟩,Z3606⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3708,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u71 Z751 71),(R Z4872 u107 107),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u127 Z1589 127),(R (R Z5857 u114 114) u120 120),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R u57 Z2518 57),Z7170,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z268,Z4042,Z268,Z268⟩,⟨(R u84 Z1013 84),(R Z5265 u120 120),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u36 Z1821 36),(R Z6454 u28 28),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u62 (R u54 Z2777 54) 62),(R (R Z7451 u28 28) u80 80),(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩⟩,⟨⟨(R u65 Z418 65),Z4316,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1158 71),(R Z5474 u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1992 7),(R Z6784 u80 80),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R Z3118 u108 108)⟩,⟨⟨(R Z593 u80 80),(R Z4675 u114 114),(R Z593 u80 80),(R Z593 u80 80)⟩,⟨Z1376,(R (R Z5719 u107 107) u114 114),Z1376,Z1376⟩,⟨(R u44 (R u36 Z2256 36) 44),Z6906,(R u44 (R u36 Z2256 36) 44),(R u44 (R u36 Z2256 36) 44)⟩,Z3445⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3824,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z843 65),(R Z4901 u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1641,Z6002,Z1641,Z1641⟩,⟨Z2632,(R Z7217 u28 28),Z2632,Z2632⟩⟩,⟨⟨(R u7 Z305 7),Z4095,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1046,(R Z5298 u114 114),Z1046,Z1046⟩,⟨(R u36 Z1837 36),Z6602,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u127 Z2862 127),Z7581,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨Z462,(R Z4412 u120 120),Z462,Z462⟩,⟨(R Z1207 u20 20),(R Z5518 u120 120),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u36 Z2035 36),Z6816,(R u36 Z2035 36),(R u36 Z2035 36)⟩,(R u127 Z3255 127)⟩,⟨⟨Z631,Z4736,Z631,Z631⟩,⟨Z1430,(R Z5754 u107 107),Z1430,Z1430⟩,⟨Z2330,Z6953,Z2330,Z2330⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3875,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z902 84),Z5017,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u65 Z1695 65),Z6122,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2659,(R Z7300 u80 80),Z2659,Z2659⟩⟩,⟨⟨(R u71 Z325 71),Z4212,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1079,(R Z5367 u114 114),Z1079,Z1079⟩,⟨Z1911,Z6719,Z1911,Z1911⟩,⟨(R u57 Z2947 57),Z7671,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z488,Z4540,Z488,Z488⟩,⟨(R u121 Z1271 121),(R Z5569 u120 120),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2117 121),Z6849,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3326⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4793 u114 114),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1475,Z5781,Z1475,Z1475⟩,⟨(R u126 Z2390 126),Z7017,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3563⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4007,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z997 84),(R Z5205 u120 120),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R Z1760 u100 100),(R Z6342 u80 80),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u36 Z2680 36),Z7346,(R u36 Z2680 36),(R u36 Z2680 36)⟩⟩,⟨⟨(R u7 Z341 7),Z4255,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1124 u118 118),(R Z5404 u114 114),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z1957,Z6755,Z1957,Z1957⟩,⟨Z3018,Z7769,Z3018,Z3018⟩⟩,⟨⟨(R Z544 u107 107),(R (R Z4610 u107 107) u120 120),(R Z544 u107 107),(R Z544 u107 107)⟩,⟨Z1336,(R (R Z5622 u107 107) u120 120),Z1336,Z1336⟩,⟨(R u44 Z2196 44),Z6887,(R u44 Z2196 44),(R u44 Z2196 44)⟩,Z3382⟩,⟨⟨Z705,(R Z4832 u114 114),Z705,Z705⟩,⟨(R u126 Z1541 126),(R Z5812 u107 107),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u127 Z2443 127),(R Z7070 u80 80),(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3739,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z774,Z4879,Z774,Z774⟩,⟨(R u127 Z1597 127),(R Z5869 u120 120),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u121 Z2550 121),Z7181,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨Z288,Z4059,Z288,Z288⟩,⟨(R u84 Z1017 84),(R Z5274 u120 120),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u36 Z1825 36),(R Z6494 u28 28),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u62 (R u54 Z2786 54) 62),(R Z7468 u80 80),(R u62 (R u54 Z2786 54) 62),(R u62 (R u54 Z2786 54) 62)⟩⟩,⟨⟨(R u65 Z427 65),Z4343,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1167 71),(R Z5479 u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1997 7),(R Z6791 u80 80),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R Z3123 u108 108)⟩,⟨⟨(R (R Z597 u80 80) u108 108),(R (R Z4683 u114 114) u120 120),(R (R Z597 u80 80) u108 108),(R (R Z597 u80 80) u108 108)⟩,⟨Z1388,(R Z5732 u114 114),Z1388,Z1388⟩,⟨(R u44 (R u36 Z2260 36) 44),Z6919,(R u44 (R u36 Z2260 36) 44),(R u44 (R u36 Z2260 36) 44)⟩,Z3451⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3835,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z854 65),(R Z4946 u114 114),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1654,Z6026,Z1654,Z1654⟩,⟨Z2642,(R Z7250 u28 28),Z2642,Z2642⟩⟩,⟨⟨(R u7 Z310 7),Z4108,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1056,(R Z5304 u120 120),Z1056,Z1056⟩,⟨Z1876,Z6626,Z1876,Z1876⟩,⟨(R u127 Z2866 127),(R Z7591 u28 28),(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨Z473,(R Z4434 u107 107),Z473,Z473⟩,⟨(R u84 Z1219 84),(R Z5542 u107 107),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2071,Z6830,Z2071,Z2071⟩,(R u127 (R Z3260 u125 125) 127)⟩,⟨⟨Z644,Z4749,Z644,Z644⟩,⟨(R u84 Z1434 84),(R Z5759 u107 107),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2339,Z6964,Z2339,Z2339⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3931,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z917,(R (R Z5026 u107 107) u120 120),Z917,Z917⟩,⟨(R u65 Z1703 65),Z6138,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2663,Z7320,Z2663,Z2663⟩⟩,⟨⟨(R u71 Z329 71),(R Z4218 u107 107),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1088,(R Z5376 u114 114),Z1088,Z1088⟩,⟨Z1921,Z6725,Z1921,Z1921⟩,⟨(R u121 Z2952 121),Z7705,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z492,(R Z4555 u107 107),Z492,Z492⟩,⟨(R u121 Z1279 121),(R Z5575 u114 114),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2131 u107 107),Z6860,(R Z2131 u107 107),(R Z2131 u107 107)⟩,Z3341⟩,⟨⟨Z684,(R Z4804 u107 107),Z684,Z684⟩,⟨Z1485,(R (R Z5790 u107 107) u114 114),Z1485,Z1485⟩,⟨Z2396,Z7037,Z2396,Z2396⟩,Z3572⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4012,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u84 Z1001 84),Z5220,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R (R Z1764 u100 100) u114 114),Z6366,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨Z2719,Z7364,Z2719,Z2719⟩⟩,⟨⟨(R u71 Z361 71),Z4271,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1128 u118 118),Z5410,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z1968,Z6761,Z1968,Z1968⟩,⟨(R u57 Z3032 57),Z7798,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z548,Z4623,Z548,Z548⟩,⟨Z1340,(R Z5635 u120 120),Z1340,Z1340⟩,⟨(R u44 (R u36 Z2244 36) 44),(R Z6891 u28 28),(R u44 (R u36 Z2244 36) 44),(R u44 (R u36 Z2244 36) 44)⟩,Z3388⟩,⟨⟨(R u7 Z714 7),(R Z4853 u114 114),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u126 Z1546 126),(R Z5823 u114 114),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u44 Z2461 44),(R Z7080 u80 80),(R u44 Z2461 44),(R u44 Z2461 44)⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3754,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z782,(R Z4886 u120 120),Z782,Z782⟩,⟨Z1614,(R Z5970 u80 80),Z1614,Z1614⟩,⟨(R u54 Z2573 54),(R (R Z7192 u28 28) u80 80),(R u54 Z2573 54),(R u54 Z2573 54)⟩⟩,⟨⟨Z292,Z4068,Z292,Z292⟩,⟨(R u84 Z1021 84),(R Z5281 u107 107),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u44 (R u36 Z1829 36) 44),Z6526,(R u44 (R u36 Z1829 36) 44),(R u44 (R u36 Z1829 36) 44)⟩,⟨(R u62 (R u54 Z2792 54) 62),(R Z7491 u28 28),(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨Z436,Z4383,Z436,Z436⟩,⟨(R u71 Z1174 71),(R Z5491 u120 120),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2013 71),Z6799,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u126 Z3205 126)⟩,⟨⟨Z605,(R Z4699 u120 120),Z605,Z605⟩,⟨Z1392,(R (R Z5740 u114 114) u120 120),Z1392,Z1392⟩,⟨Z2310,Z6926,Z2310,Z2310⟩,Z3458⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3858,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z873,(R Z4976 u120 120),Z873,Z873⟩,⟨(R Z1658 u80 80),Z6058,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2647,Z7273,Z2647,Z2647⟩⟩,⟨⟨(R u7 Z316 7),Z4191,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1067,(R Z5310 u120 120),Z1067,Z1067⟩,⟨Z1897,Z6666,Z1897,Z1897⟩,⟨(R u54 Z2881 54),(R Z7596 u28 28),(R u54 Z2881 54),(R u54 Z2881 54)⟩⟩,⟨⟨Z480,(R Z4447 u114 114),Z480,Z480⟩,⟨(R Z1232 u120 120),Z5549,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R Z2080 u120 120),Z6836,(R Z2080 u120 120),(R Z2080 u120 120)⟩,(R u127 (R u126 Z3293 126) 127)⟩,⟨⟨Z650,Z4776,Z650,Z650⟩,⟨(R u84 Z1438 84),Z5770,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R Z2346 u125 125),Z6976,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3522⟩⟩,⟨⟨⟨Z88,Z3976,Z88,Z88⟩,⟨Z943,(R Z5043 u114 114),Z943,Z943⟩,⟨(R u36 Z1714 36),Z6206,(R u36 Z1714 36),(R u36 Z1714 36)⟩,⟨Z2667,(R Z7333 u28 28),Z2667,Z2667⟩⟩,⟨⟨(R u71 Z333 71),Z4224,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1103,(R (R Z5384 u107 107) u114 114),Z1103,Z1103⟩,⟨Z1928,Z6740,Z1928,Z1928⟩,⟨(R u121 Z2957 121),(R Z7735 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z518,(R Z4577 u120 120),Z518,Z518⟩,⟨Z1296,(R Z5605 u120 120),Z1296,Z1296⟩,⟨Z2171,Z6867,Z2171,Z2171⟩,Z3355⟩,⟨⟨Z695,Z4816,Z695,Z695⟩,⟨(R Z1497 u125 125),(R (R Z5799 u107 107) u120 120),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R Z2425 u63 63),Z7051,(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3591⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4020,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1005 84),(R Z5232 u120 120),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z1791,Z6394,Z1791,Z1791⟩,⟨Z2761,Z7385,Z2761,Z2761⟩⟩,⟨⟨(R u71 Z367 71),(R Z4279 u107 107),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u7 Z1137 7),(R Z5428 u120 120),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z1975 u118 118),Z6768,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u121 Z3046 121),Z7821,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u44 Z555 44),(R Z4639 u120 120),(R u44 Z555 44),(R u44 Z555 44)⟩,⟨Z1361,(R Z5647 u120 120),Z1361,Z1361⟩,⟨(R u44 Z2248 44),Z6895,(R u44 Z2248 44),(R u44 Z2248 44)⟩,Z3415⟩,⟨⟨(R u7 Z722 7),Z4861,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1574,(R Z5832 u120 120),Z1574,Z1574⟩,⟨Z2488,(R Z7135 u28 28),Z2488,Z2488⟩,Z3645⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28316 ok28316)
